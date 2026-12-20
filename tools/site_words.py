#!/usr/bin/env python3
"""Reader for paper/site-words.tex (the one source for all side words on the web site).

Every entry in paper/site-words.tex has the form:
    \\sideword{key}{text}

Placeholders like {scoreboard.within.PDG} or {count} are resolved at build time from the package;
any unknown placeholder raises KeyError and fails the build.
"""
from __future__ import annotations

import html
import re
from functools import lru_cache
from pathlib import Path
from typing import Any, Iterable

ROOT = Path(__file__).resolve().parent.parent
SITE_WORDS_FILE = ROOT / "paper" / "site-words.tex"
_PLACEHOLDER_RE = re.compile(r"\{([^{}]+)\}")


def _extract_balanced(s: str, start: int) -> tuple[str, int]:
    depth = 0
    i = start
    while i < len(s):
        ch = s[i]
        if ch == "\\" and i + 1 < len(s):
            i += 2
            continue
        if ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return s[start + 1:i], i + 1
        i += 1
    raise ValueError(f"Unbalanced braces in site-words entry: {s!r}")


@lru_cache(maxsize=4)
def load_raw(path: str | Path | None = None) -> dict[str, str]:
    """Parse paper/site-words.tex into an ordered dict of key -> template text."""
    fp = Path(path) if path is not None else SITE_WORDS_FILE
    if not fp.is_file():
        raise FileNotFoundError(f"Missing site-words file: {fp}")
    entries: dict[str, str] = {}
    for lineno, line in enumerate(fp.read_text(encoding="utf-8").splitlines(), 1):
        s = line.strip()
        if not s or s.startswith("%"):
            continue
        if not s.startswith(r"\sideword{"):
            raise ValueError(f"{fp}:{lineno}: expected \\sideword{{key}}{{text}}, got {s!r}")
        key_raw, pos = _extract_balanced(s, len(r"\sideword"))
        key = key_raw.strip()
        if not key:
            raise ValueError(f"{fp}:{lineno}: empty sideword key")
        if key in entries:
            raise ValueError(f"{fp}:{lineno}: duplicate sideword key {key!r}")
        while pos < len(s) and s[pos].isspace():
            pos += 1
        if pos >= len(s) or s[pos] != "{":
            raise ValueError(f"{fp}:{lineno}: missing text brace for key {key!r}")
        val_raw, end_pos = _extract_balanced(s, pos)
        if s[end_pos:].strip():
            raise ValueError(f"{fp}:{lineno}: trailing characters after {key!r}")
        val = val_raw.strip()
        if not val:
            raise ValueError(f"{fp}:{lineno}: empty text for key {key!r}")
        entries[key] = val
    return entries


def _lookup(values: dict[str, Any], expr: str, key: str) -> Any:
    if expr in values:
        return values[expr]
    cur: Any = values
    for part in expr.split("."):
        if isinstance(cur, dict) and part in cur:
            cur = cur[part]
        elif hasattr(cur, part):
            cur = getattr(cur, part)
        else:
            raise KeyError(f"Unknown placeholder {{{expr}}} in siteword {key!r}")
    return cur


def render_template(tmpl: str, values: dict[str, Any] | None = None, key: str = "") -> str:
    """Resolve {placeholder} tokens against values; raise KeyError on any unknown placeholder."""
    ctx = values or {}

    def _repl(m: re.Match[str]) -> str:
        expr = m.group(1).strip()
        val = _lookup(ctx, expr, key)
        return str(val)

    return _PLACEHOLDER_RE.sub(_repl, tmpl)


def sw(key: str, values: dict[str, Any] | None = None, **kwargs: Any) -> str:
    """Look up sideword key and fill placeholders from values/kwargs."""
    entries = load_raw()
    if key not in entries:
        raise KeyError(f"Unknown siteword key: {key!r}")
    ctx: dict[str, Any] = {}
    if values:
        ctx.update(values)
    if kwargs:
        ctx.update(kwargs)
    return render_template(entries[key], ctx, key=key)


def sw_html(key: str, values: dict[str, Any] | None = None, **kwargs: Any) -> str:
    """Look up sideword key, fill placeholders, and HTML-escape the result."""
    return html.escape(sw(key, values, **kwargs), quote=True)


def export_words(
    keys: Iterable[str] | None = None,
    prefix: str | None = None,
    values: dict[str, Any] | None = None,
) -> dict[str, str]:
    """Return resolved {key: text} for JS embedding (only keys matching prefix or explicit keys)."""
    entries = load_raw()
    out: dict[str, str] = {}
    if keys is not None:
        target_keys = list(keys)
    elif prefix is not None:
        target_keys = [k for k in entries if k.startswith(prefix)]
    else:
        target_keys = list(entries)
    for k in target_keys:
        out[k] = sw(k, values)
    return out
