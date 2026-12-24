#!/usr/bin/env python3
"""Shared constants, stylesheet, navigation bar, and redirect stub helpers for the generated web site."""
from __future__ import annotations

import html
import json
import os
import re
import subprocess

from site_words import sw, sw_html

SITE_BASE_URL = "https://physics.misera.org"
LEGACY_BASE_URL = "https://modemuser.github.io/physics"
REPO_URL = "https://github.com/modemuser/physics"

_TEX_ACCENTS = {r'\"o': "ö", r'\"{o}': "ö", r'\"a': "ä", r'\"{a}': "ä", r'\"u': "ü", r'\"{u}': "ü",
                r"\'e": "é", r"\'{e}": "é"}
# TeX's text-mode marks as the characters a reader sees (17 Dec: "0.13\%" leaked into the home page). The order
# matters: --- before --, and an escaped character before the tie ~.
_TEX_TEXT = [("---", "—"), ("--", "–"), ("``", "“"), ("''", "”"),
             (r"\%", "%"), (r"\&", "&"), (r"\_", "_"), (r"\$", "$"), (r"\#", "#"), (r"\{", "{"), (r"\}", "}"),
             (r"\,", "\u202f"), (r"\ ", " "), (r"\'", "'"), (r"\.", "."), ("~", "\u00a0")]


def tex_text(s: str) -> str:
    """TeX prose outside math as plain text: the one LaTeX-to-text step of the site (the home page's abstract, the
    sheets' cells, the title). Escaped characters (\\% \\& \\_ \\$ \\#), dashes (-- ---), quotes, the thin
    space \\, and the control space, accents and the tie ~ (a no-break space). Math ($...$) is the caller's: split
    it off first."""
    for k, v in _TEX_ACCENTS.items():
        s = s.replace(k, v)
    for k, v in _TEX_TEXT:
        s = s.replace(k, v)
    return s


def load_work_title(root: str | None = None) -> tuple[str, str]:
    """Read \\worktitle and \\worksubtitle from paper/title.tex (the one source of title and subtitle)."""
    base = root or os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    raw = open(os.path.join(base, "paper", "title.tex"), encoding="utf-8").read()

    def _clean(val: str) -> str:
        return re.sub(r"\s+", " ", tex_text(val)).strip()

    m_t = re.search(r"\\newcommand\{\\worktitle\}\{(.*?)\}\s*$", raw, re.M)
    m_s = re.search(r"\\newcommand\{\\worksubtitle\}\{(.*?)\}\s*$", raw, re.M)
    if not m_t or not m_s:
        raise ValueError("paper/title.tex missing \\worktitle or \\worksubtitle")
    return _clean(m_t.group(1)), _clean(m_s.group(1))


SITE_TITLE, SITE_SUBTITLE = load_work_title()


# ---- tests cited as marks (18 Dec) ----------------------------------------------------------------------------------
# The owner: "all the blue links ... with those long names and underscores ... really distract ... use what we use
# everywhere, the square brackets ... a new category T for test ... Don't really want to give them other IDs than
# their name." A test is cited as [T], styled as the record marks [L CRY-...] are: the link on the T, the test's name
# in readable words on hover. Several tests of one claim share one bracket, [T 1 2 3]; the numbers are only places in
# that bracket. The prose and the body of a page carry marks only; its foot (class page-foot) may keep long names
# (the owner, 18 Dec: "the footer can have long names and lists of stuff and tests and whatnot"). Checked by
# tools/test_test_marks.py on every built page.
_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
TESTS_REL = "src/python/physics/tests"
_TEST_INDEX: dict | None = None


def _test_index() -> dict:
    """The package's test modules and test functions: {'mods': {rel: {fn: line}}, 'fns': {fn: [rel, ...]}}, rel the
    module's path under physics/tests (with .py)."""
    global _TEST_INDEX
    if _TEST_INDEX is None:
        mods: dict[str, dict[str, int]] = {}
        fns: dict[str, list[str]] = {}
        base = os.path.join(_ROOT, TESTS_REL)
        for dp, dns, fs in os.walk(base):
            dns.sort()
            for f in sorted(fs):
                if not f.endswith(".py"):
                    continue
                rel = os.path.relpath(os.path.join(dp, f), base).replace(os.sep, "/")
                defs: dict[str, int] = {}
                with open(os.path.join(dp, f), encoding="utf-8", errors="replace") as fh:
                    for i, line in enumerate(fh, 1):
                        m = re.match(r"(?:async\s+)?def\s+(test_\w+)\s*\(", line)
                        if m and m.group(1) not in defs:
                            defs[m.group(1)] = i
                mods[rel] = defs
                for fn in defs:
                    fns.setdefault(fn, []).append(rel)
        _TEST_INDEX = {"mods": mods, "fns": fns}
    return _TEST_INDEX


def _test_module(text: str) -> str | None:
    """A test module named as a path or dotted ('tests/a/test_b.py', 'physics.tests.a.test_b', 'a.test_b',
    'test_b.py'): its path under physics/tests, matched by its tail (modules moved into sides keep their tail)."""
    t = text.strip().strip("/")
    for pre in (TESTS_REL + "/", "src/python/", "physics/tests/", "tests/", "physics.tests.", "tests."):
        if t.startswith(pre):
            t = t[len(pre):]
    if not t.endswith(".py"):
        t = t.replace(".", "/") + ".py"
    mods = _test_index()["mods"]
    if t in mods:
        return t
    tail = [r for r in mods if r.endswith("/" + t)]
    if len(tail) == 1:
        return tail[0]
    base = [r for r in mods if r.rsplit("/", 1)[-1] == t.rsplit("/", 1)[-1]]
    return base[0] if len(base) == 1 else (tail[0] if tail else None)


def words_of_test(name: str) -> str:
    """A test function's name in readable words: 'test_the_signs_cancel' -> 'the signs cancel'."""
    w = re.sub(r"^test_", "", name).replace("_", " ").strip()
    return re.sub(r"\s+", " ", w) or name


def cite_test(spec) -> dict:
    """One test cited: its address on GitHub and its name in readable words. spec is a dict with url and title, or a
    string: 'a/test_b.py::test_c', 'physics.tests.a.test_b::test_c', 'a.test_b: test_c', 'src/python/physics/
    tests/a/test_b.py', 'tests/a/test_b.py', 'a.test_b' (a module) or 'test_c' (a function found by its name)."""
    if isinstance(spec, dict):
        return {"url": spec["url"], "title": spec.get("title") or words_of_test(spec.get("name", "test"))}
    s = re.sub(r"\s+", "", str(spec))
    mod_txt, fn = (re.split(r"::|:", s, maxsplit=1) + [""])[:2]
    if not fn and re.fullmatch(r"test_\w+", mod_txt) and not mod_txt.endswith(".py"):
        idx = _test_index()
        if mod_txt in idx["fns"]:
            mod_txt, fn = "", mod_txt
    if not fn and "." in mod_txt and not mod_txt.endswith(".py"):
        head, _, last = mod_txt.rpartition(".")
        if last.startswith("test_") and re.search(r"(?:^|[./])test_\w+$", head):
            mod_txt, fn = head, last                      # a.test_b.test_c: module a.test_b, function test_c
    idx = _test_index()
    rel = _test_module(mod_txt) if mod_txt else None
    if fn and (rel is None or fn not in idx["mods"].get(rel, {})):
        cands = idx["fns"].get(fn, [])
        if rel is None and cands:
            rel = cands[0]
    short = rel[:-3] if rel else re.sub(r"^(?:src/python/)?(?:physics[./])?(?:tests[./])?", "",
                                        mod_txt.removesuffix(".py")).replace(".", "/")
    blob = f"{REPO_URL}/blob/main/{TESTS_REL}"
    if rel and fn and fn in idx["mods"].get(rel, {}):
        url = f"{blob}/{rel}#L{idx['mods'][rel][fn]}"
    elif rel:
        url = f"{blob}/{rel}"
    else:
        url = f"{REPO_URL}/tree/main/{TESTS_REL}"
    if fn:
        title = words_of_test(fn) + (f" ({short})" if short else "")
    else:
        title = sw("tm.module", mod=short) if short else sw("tm.package")
    return {"url": url, "title": title}


def mark_tests(refs) -> str:
    """Tests cited as one mark: [T] for one test (the link on the T), [T 1 2 3] for several (each place a link); the
    test's name in readable words on hover and as the link's accessible name. Empty for no tests."""
    return _bracket("T", [cite_test(r) for r in refs], "tm.aria")


# The source, the same way (the coordinator, 18 Dec, after the owner's "all the blue links in the rules"): a module or
# function of the package is cited as [S], the link on the S, its hover title "module · function"
# (modem/screen/feynman · tick_signs); several in one bracket, [S 1 2 3]. The foot keeps long paths.
SRC_REL = "src/python/physics"


def cite_source(spec) -> dict:
    """One place of the package's source: its address on GitHub (at the line defining the function) and its title
    'module · function'. spec is a dict with url and title, or 'a/b.py::fn', 'src/python/physics/a/b.py::fn' or a
    module path alone."""
    if isinstance(spec, dict):
        return {"url": spec["url"], "title": spec["title"]}
    mod, _, fn = str(spec).partition("::")
    rel = re.sub(r"^(?:src/python/)?(?:physics/)?", "", mod.strip().lstrip("/"))
    path = os.path.join(_ROOT, SRC_REL, rel)
    url = f"{REPO_URL}/blob/main/{SRC_REL}/{rel}"
    if fn and os.path.isfile(path):
        with open(path, encoding="utf-8", errors="replace") as fh:
            for i, line in enumerate(fh, 1):
                if re.match(rf"\s*(?:async\s+)?(?:def|class)\s+{re.escape(fn)}\b|{re.escape(fn)}\s*[:=]", line):
                    url += f"#L{i}"
                    break
    short = re.sub(r"(?:/__init__)?\.py$", "", rel)
    return {"url": url, "title": f"{short} · {fn}" if fn else short}


def _bracket(letter: str, rs: list[dict], aria_key: str) -> str:
    def a(r: dict, text: str) -> str:
        t = html.escape(r["title"], quote=True)
        aria = html.escape(sw(aria_key, title=r["title"]), quote=True)
        return f"<a href='{html.escape(r['url'], quote=True)}' title='{t}' aria-label='{aria}'>{text}</a>"

    if not rs:
        return ""
    if len(rs) == 1:
        return f"<span class='wbmk wbmk-{letter}'>[{a(rs[0], letter)}]</span>"
    return f"<span class='wbmk wbmk-{letter}'>[{letter} " + " ".join(a(r, str(k)) for k, r in enumerate(rs, 1)) + "]</span>"


def mark_sources(refs) -> str:
    """Places of the source cited as one mark: [S] for one (the link on the S), [S 1 2 3] for several; 'module ·
    function' on hover and as the link's accessible name. Empty for none."""
    return _bracket("S", [cite_source(r) for r in refs], "sm.aria")


_TEST_CODE = r"(?:(?:physics\.)?(?:tests\.)?(?:[a-z0-9_]+\.)*test_\w+(?:\.py)?(?:(?:::|\.)test_\w+)?" \
             r"|(?:(?:src/python/)?physics/)?tests/(?:[\w]+/)*test_\w+\.py(?:::test_\w+)?)"
_TEST_CODE_RE = re.compile(rf"<code>({_TEST_CODE})</code>(?::\s*<code>(test_\w+)</code>)?")
_TEST_LINK_RE = re.compile(r"""<a\b[^>]*\bhref=(["'])([^"']*/src/python/physics/tests(?:/[^"']*)?)\1[^>]*>(.*?)</a>""",
                           re.S)
_MARKER = "\x00T{}\x00"


_TEST_BARE_RE = re.compile(
    r"(?<![\w/.\-])((?:[a-z0-9_]+[./])*test_\w+(?:\.py)?)"
    r"(?:(?:::|:\s*|(?<=\.py)\s+)(test_\w+))?(?![\w/])")


def marks_for_tests(text: str, bare: bool = False) -> str:
    """Tests named in rendered HTML (the papers' pages, a record's statement) as [T] marks: a link to a test, or a
    test's name or path in <code> (a name broken over several <code> spans is joined first; 'module: function' is one
    test). Neighbours separated only by commas, 'and' or spaces share one bracket; '(test X)' becomes the mark alone.
    A shell command in <code> (python -m ...) is code to type and stays. bare: also names in plain text (a record's
    statement, written as words)."""
    # a name broken over code spans (pandoc splits \\texttt at each \\allowbreak): joined where it names a test only,
    # so other long code keeps its places to break
    text = re.sub(r"(?:<code>[^<]*</code>){2,}",
                  lambda m: m.group(0).replace("</code><code>", "") if "test_" in m.group(0) else m.group(0), text)
    found: list[dict] = []

    def keep(ref: dict) -> str:
        found.append(ref)
        return _MARKER.format(len(found) - 1)

    def from_link(m: re.Match) -> str:
        url, inner = html.unescape(m.group(2)), m.group(3)
        plain = re.sub(r"<[^>]+>", "", html.unescape(inner))
        names = re.findall(r"test_\w+", plain)
        mod = re.search(rf"{TESTS_REL}/([\w/]+\.py)", url)
        fn = "" if plain.strip().endswith(".py") or not names else names[-1]
        short = mod.group(1)[:-3] if mod else ""
        if fn and mod and "#L" not in url and fn in _test_index()["mods"].get(mod.group(1), {}):
            url += f"#L{_test_index()['mods'][mod.group(1)][fn]}"
        title = (words_of_test(fn) + (f" ({short})" if short else "")) if fn else (
            sw("tm.module", mod=short) if short else sw("tm.package"))
        return keep({"url": url, "title": title})

    text = _TEST_LINK_RE.sub(from_link, text)

    def from_code(m: re.Match) -> str:
        spec = m.group(1) + (f"::{m.group(2)}" if m.group(2) else "")
        return keep(cite_test(spec))

    text = _TEST_CODE_RE.sub(from_code, text)
    if bare:   # names in the text itself, outside tags and code
        parts = re.split(r"(<code\b.*?</code>|<[^>]+>)", text, flags=re.S)
        for i in range(0, len(parts), 2):
            parts[i] = _TEST_BARE_RE.sub(from_code, parts[i])
        text = "".join(parts)
    if not found:
        return text
    one = r"\x00T\d+\x00"
    run_re = re.compile(rf"{one}(?:(?:\s*,\s*|\s*;\s*|\s+and\s+|\s+|,?\s*and\s+){one})*")

    def bracket(m: re.Match) -> str:
        ids = [int(k) for k in re.findall(r"\x00T(\d+)\x00", m.group(0))]
        return mark_tests([found[k] for k in ids])

    text = run_re.sub(bracket, text)
    # '(test [T])', '(tests: [T 1 2])' and '(the test [T])': the mark alone
    text = re.sub(r"\((?:(?:the\s+)?tests?:?\s*)?(<span class='wbmk wbmk-T'>(?:(?!</span>).)*</span>)\s*\)", r"\1", text)
    return text


# Once MathJax has set the page: an inline formula wider than the block it stands in is marked mjx-wide (site.css
# makes it a box that scrolls); every other inline formula stays on the baseline. Measured again when the window resizes.
MATHJAX_WIDE_JS = (
    "<script>addEventListener('load',function(){"
    "var B='p,li,td,th,dd,dt,div,figcaption,blockquote,section,h1,h2,h3,h4';"
    "var go=function(){document.querySelectorAll('mjx-container:not([display=\"true\"])').forEach(function(c){"
    "c.classList.remove('mjx-wide');var p=c.closest(B);"
    "if(p&&c.getBoundingClientRect().width>p.clientWidth){c.classList.add('mjx-wide');}});};"
    "var wait=function(){var m=window.MathJax;"
    "if(m&&m.startup&&m.startup.promise){m.startup.promise.then(go);}else{setTimeout(wait,200);}};"
    "wait();addEventListener('resize',go);});</script>\n"
)
MATHJAX_HEAD = (
    "<script>window.MathJax = { tex: { inlineMath: [['$', '$'], ['\\\\(', '\\\\)']] } };</script>\n"
    "<script id='MathJax-script' async src='https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js'></script>\n"
) + MATHJAX_WIDE_JS
ANALYTICS_HOST = "physics.misera.org"
ANALYTICS_BEACON_TOKEN = "dafdeb4866864bf490d131c04b0de113"
ANALYTICS_HEAD = (
    "<!-- Cloudflare Web Analytics --><script>"
    f"if (location.hostname === '{ANALYTICS_HOST}') {{ "
    "var s = document.createElement('script'); s.defer = true; "
    "s.src = 'https://static.cloudflareinsights.com/beacon.min.js'; "
    f"s.setAttribute('data-cf-beacon', '{{\"token\": \"{ANALYTICS_BEACON_TOKEN}\"}}'); "
    "document.head.appendChild(s); }"
    "</script><!-- End Cloudflare Web Analytics -->"
)

SITE_CSS_BODY = """\
@font-face {
  font-family: 'Latin Modern Roman';
  src: url('__FONT_PREFIX__lmroman10-regular.woff2') format('woff2');
  font-weight: 400;
  font-style: normal;
  font-display: swap;
}
@font-face {
  font-family: 'Latin Modern Roman';
  src: url('__FONT_PREFIX__lmroman10-italic.woff2') format('woff2');
  font-weight: 400;
  font-style: italic;
  font-display: swap;
}
@font-face {
  font-family: 'Latin Modern Roman';
  src: url('__FONT_PREFIX__lmroman10-bold.woff2') format('woff2');
  font-weight: 700;
  font-style: normal;
  font-display: swap;
}
@font-face {
  font-family: 'Latin Modern Roman';
  src: url('__FONT_PREFIX__lmroman10-bolditalic.woff2') format('woff2');
  font-weight: 700;
  font-style: italic;
  font-display: swap;
}
@font-face {
  font-family: 'Latin Modern Roman Caps';
  src: url('__FONT_PREFIX__lmromancaps10-regular.woff2') format('woff2');
  font-weight: 400;
  font-style: normal;
  font-display: swap;
}
@font-face {
  font-family: 'Latin Modern Mono';
  src: url('__FONT_PREFIX__lmmono10-regular.woff2') format('woff2');
  font-weight: 400;
  font-style: normal;
  font-display: swap;
}

/* Theme B ("journal"): Latin Modern prose & headings, quiet sans UI, light and dark */
:root,
:root[data-theme="light"] {
  --bg: #fdfcfa;
  --fg: #18181b;
  --muted: #5c5e66;
  --line: #e4e2dc;
  --rule-heavy: #2c2d33;
  --rule-mid: #71737c;
  --panel: #f7f5f0;
  --lean: #166534;
  --test: #166534;
  --source: #0f6466;
  --acc: #1e4b82;
  --link: #1e4b82;
  --warn: #9a3412;
  --warnbg: transparent;
  --ok: #166534;
  --okbg: transparent;
  --comp: #1e4b82;
  --compbg: transparent;
  --put: #6b21a8;
  --putbg: transparent;
  --code: #f3f1eb;
  --statbg: transparent;
  --blank: #9a3412;
  --surface-hover: rgba(30, 75, 130, 0.045);
  --font-body: 'Latin Modern Roman', Georgia, "Times New Roman", serif;
  --font-head: 'Latin Modern Roman', Georgia, "Times New Roman", serif;
  --font-ui: ui-sans-serif, -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  --font-caps: ui-sans-serif, -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  --font-mono: 'Latin Modern Mono', ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
  --sn-bg: #fdfcfa;
  --sn-fg: #18181b;
  --sn-muted: #5c5e66;
  --sn-line: #e4e2dc;
  --sn-panel: #f7f5f0;
  --sn-acc: #1e4b82;
  --sn-link: #1e4b82;
  --sb-within: #166534;
  --sb-close: #2563eb;   /* light theme: a brighter blue than the links', so it stands apart from the dark green (the owner, 20 Dec) */
  --sb-missed: #b91c1c;
  --sb-compared: #2563eb;
  --sb-input: #6b21a8;
  --sb-neg-full: #0a4b84;
  --sb-neg-mid: #4a90c2;
  --sb-neutral: #ebe8df;
  --sb-pos-mid: #dd772c;
  --sb-pos-full: #9c2f06;
  --sb-ring: #18181b;
  --sb-hatch: #52525b;
  --sb-notyet: #fdfcfa;
  --sb-notyet-stroke: #a19e96;
}
@media (prefers-color-scheme: dark) {
  :root:not([data-theme="light"]) {
    --bg: #141518;
    --fg: #e7e7e4;
    --muted: #989ba3;
    --line: #2b2d34;
    --rule-heavy: #d2d4da;
    --rule-mid: #7d818b;
    --panel: #1b1d22;
    --lean: #5fd39a;
    --test: #5fd39a;
    --source: #63c7c4;
    --acc: #7db0f2;
    --link: #7db0f2;
    --warn: #f0946d;
    --warnbg: transparent;
    --ok: #6ee7b7;
    --okbg: transparent;
    --comp: #93c5fd;
    --compbg: transparent;
    --put: #d8b4fe;
    --putbg: transparent;
    --code: #1f2127;
    --statbg: transparent;
    --blank: #f0946d;
    --surface-hover: rgba(125, 176, 242, 0.08);
    --sn-bg: #141518;
    --sn-fg: #e7e7e4;
    --sn-muted: #989ba3;
    --sn-line: #2b2d34;
    --sn-panel: #1b1d22;
    --sn-acc: #7db0f2;
    --sn-link: #7db0f2;
    --sb-within: #34d399;
    --sb-close: #60a5fa;
    --sb-missed: #f87171;
    --sb-compared: #7db0f2;
    --sb-input: #c084fc;
    --sb-neg-full: #38bdf8;
    --sb-neg-mid: #2773a5;
    --sb-neutral: #434752;
    --sb-pos-mid: #c8641e;
    --sb-pos-full: #fb923c;
    --sb-ring: #f8fafc;
    --sb-hatch: #cbd5e1;
    --sb-notyet: #141518;
    --sb-notyet-stroke: #565b69;
  }
}
:root[data-theme="dark"] {
  --bg: #141518;
  --fg: #e7e7e4;
  --muted: #989ba3;
  --line: #2b2d34;
  --rule-heavy: #d2d4da;
  --rule-mid: #7d818b;
  --panel: #1b1d22;
  --lean: #5fd39a;
  --test: #5fd39a;
  --source: #63c7c4;
  --acc: #7db0f2;
  --link: #7db0f2;
  --warn: #f0946d;
  --warnbg: transparent;
  --ok: #6ee7b7;
  --okbg: transparent;
  --comp: #93c5fd;
  --compbg: transparent;
  --put: #d8b4fe;
  --putbg: transparent;
  --code: #1f2127;
  --statbg: transparent;
  --blank: #f0946d;
  --surface-hover: rgba(125, 176, 242, 0.08);
  --font-body: 'Latin Modern Roman', Georgia, "Times New Roman", serif;
  --font-head: 'Latin Modern Roman', Georgia, "Times New Roman", serif;
  --font-ui: ui-sans-serif, -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  --font-caps: ui-sans-serif, -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  --font-mono: 'Latin Modern Mono', ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
  --sn-bg: #141518;
  --sn-fg: #e7e7e4;
  --sn-muted: #989ba3;
  --sn-line: #2b2d34;
  --sn-panel: #1b1d22;
  --sn-acc: #7db0f2;
  --sn-link: #7db0f2;
  --sb-within: #34d399;
  --sb-close: #60a5fa;
  --sb-missed: #f87171;
  --sb-compared: #7db0f2;
  --sb-input: #c084fc;
  --sb-neg-full: #38bdf8;
  --sb-neg-mid: #2773a5;
  --sb-neutral: #434752;
  --sb-pos-mid: #c8641e;
  --sb-pos-full: #fb923c;
  --sb-ring: #f8fafc;
  --sb-hatch: #cbd5e1;
  --sb-notyet: #141518;
  --sb-notyet-stroke: #565b69;
}

* { box-sizing: border-box; }
html { scroll-behavior: smooth; }
body {
  margin: 0;
  background: var(--bg);
  color: var(--fg);
  font: 17px/1.62 var(--font-body);
  -webkit-font-smoothing: antialiased;
}
h1, h2, h3, h4 { font-family: var(--font-head); }
a, a:visited { color: var(--link); text-decoration: none; }
a:hover { text-decoration: underline; }
a:focus-visible, button:focus-visible, summary:focus-visible, input:focus-visible, select:focus-visible {
  outline: 2px solid var(--link);
  outline-offset: 2px;
  border-radius: 2px;
}
code, pre {
  font: 13.5px/1.45 var(--font-mono);
}
code {
  background: var(--code);
  padding: 0.08rem 0.28rem;
  border-radius: 3px;
}
pre {
  background: var(--code);
  padding: 0.8rem 1rem;
  border-radius: 4px;
  border: 1px solid var(--line);
  overflow-x: auto;
}
pre code {
  background: transparent;
  padding: 0;
}
.site-wrap, main {
  max-width: 68rem;
  margin: 0 auto;
  padding: 0 1.35rem 5rem;
}
.site-narrow, main {
  max-width: 54rem;
}
.hero {
  padding: 3.2rem 0 2rem;
  border-bottom: 1px solid var(--line);
  margin-bottom: 2.6rem;
}
/* the home page breathes: wider margins at the sides and more room between its blocks */
.site-wrap:has(> header.hero) { padding-left: clamp(1.35rem, 4vw, 3.5rem); padding-right: clamp(1.35rem, 4vw, 3.5rem); }
.site-wrap:has(> header.hero) > section { margin-bottom: 3.4rem; }
.site-wrap:has(> header.hero) > section > h2 { margin-top: 0; margin-bottom: 1rem; }
.hero h1 {
  font-size: 2.15rem;
  line-height: 1.18;
  margin: 0.2rem 0 0.55rem;
  letter-spacing: -0.01em;
  font-weight: 700;
}
.hero .lead {
  font-size: 1.12rem;
  margin: 0.45rem 0 0.7rem;
  max-width: 52rem;
}
.hero .hero-subtitle {
  font-family: var(--font-head);
  font-style: italic;
  font-weight: 400;
  font-size: 1.38rem;
  line-height: 1.35;
  color: var(--muted);
  max-width: 52rem;
  margin: 0.3rem 0 1.6rem;
  padding-bottom: 0.9rem;
  border-bottom: 1px solid var(--line);
}
.meta-line {
  font: 13.5px/1.5 var(--font-ui);
  color: var(--muted);
}
p.meta-line { margin: 0.5rem 0; }
.home-lead {
  font-size: 1.03rem;
  line-height: 1.7;
  max-width: 56rem;
  margin: 0.7rem 0 1.5rem;
}
.home-lead p { margin: 0 0 1rem; }
.home-lead p:last-child { margin-bottom: 0; }
.home-lead a.lead-link, .home-summary a.lead-link, .home-lead a.lead-link:visited, .home-summary a.lead-link:visited {
  color: inherit; text-decoration: underline; text-decoration-thickness: 1px; text-underline-offset: 0.18em;
  text-decoration-color: color-mix(in srgb, var(--link) 60%, transparent); }
.home-lead a.lead-link:hover, .home-summary a.lead-link:hover { color: var(--link); text-decoration-color: var(--link); }
.home-summary { line-height: 1.7; max-width: 56rem; margin: 0.4rem 0 0; }
.home-summary p { margin: 0 0 1rem; }
.home-summary-wrap h2 { margin-bottom: 0.3rem; }
.loading-physics { margin: 1.6rem 0 2rem; }
.loading-physics h3 { margin-bottom: 0.25rem; }
.lp-legend {
  display: flex;
  flex-wrap: wrap;
  gap: 0.35rem 1rem;
  margin: 0.45rem 0 0.85rem;
  font: 12.5px/1.35 var(--font-ui);
  color: var(--muted);
}
.lp-leg-item { display: inline-flex; align-items: center; gap: 0.35rem; white-space: nowrap; }
.lp-sw {
  display: inline-block;
  width: 11px;
  height: 11px;
  border-radius: 2px;
  border: 1px solid var(--sb-notyet-stroke);
  flex: none;
}
.lp-sw-reached { background: var(--sb-within); border-color: var(--sb-within); }
.lp-sw-part { background: var(--sb-pos-mid); border-color: var(--sb-pos-mid); }
.lp-sw-input { background: repeating-linear-gradient(-45deg, var(--sb-hatch) 0 2px, var(--sb-neutral) 2px 4px); border-color: var(--sb-hatch); }
.lp-sw-notyet { background: var(--sb-neutral); border-color: var(--sb-notyet-stroke); }
.lp-rows {
  border-top: 1px solid var(--line);
}
.lp-row {
  display: grid;
  grid-template-columns: minmax(10rem, 15.5rem) minmax(0, 1fr);
  gap: 0.35rem 1rem;
  align-items: start;
  padding: 0.5rem 0;
  border-bottom: 1px solid var(--line);
}
.lp-field {
  font: 600 13.5px/1.35 var(--font-ui);
  color: var(--fg);
  text-decoration: none;
  overflow-wrap: anywhere;
  min-width: 0;
}
.lp-field:hover { color: var(--acc); text-decoration: underline; }
.lp-bars {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(11.5rem, 1fr));
  gap: 0.45rem 0.9rem;
  min-width: 0;
}
.lp-bar-item {
  display: grid;
  grid-template-columns: 5.1rem minmax(0, 1fr) auto;
  align-items: center;
  gap: 0.4rem 0.5rem;
  color: var(--fg);
  text-decoration: none;
  font: 12px/1.25 var(--font-ui);
  min-width: 0;
}
.lp-bar-item:hover .lp-tag, .lp-bar-item:hover .lp-digits { color: var(--acc); text-decoration: underline; }
.lp-tag {
  color: var(--muted);
  white-space: nowrap;
  overflow: hidden;
  text-overflow: ellipsis;
}
.lp-track-wrap {
  display: block;
  min-width: 0;
  width: 100%;
}
.lp-track {
  display: flex;
  height: 10px;
  min-width: 8px;
  max-width: 100%;
  border-radius: 2px;
  overflow: hidden;
  border: 1px solid var(--sb-notyet-stroke);
  background: var(--sb-neutral);
}
.lp-track span { display: block; height: 100%; }
.lp-seg-reached { background: var(--sb-within); }
.lp-seg-part { background: var(--sb-pos-mid); }
.lp-seg-input { background: repeating-linear-gradient(-45deg, var(--sb-hatch) 0 2px, var(--sb-neutral) 2px 4px); }
.lp-seg-notyet { background: var(--sb-neutral); }
.lp-digits {
  font: 11.5px/1.2 var(--font-mono);
  font-variant-numeric: tabular-nums;
  color: var(--muted);
  white-space: nowrap;
  text-align: right;
  min-width: 4.1rem;
}
@media (max-width: 640px) {
  .lp-row { grid-template-columns: minmax(0, 1fr); gap: 0.3rem; }
  .lp-bars { grid-template-columns: minmax(0, 1fr); }
  .lp-bar-item { grid-template-columns: 4.7rem minmax(0, 1fr) auto; gap: 0.35rem; }
  .lp-digits { min-width: 3.6rem; }
}
.sec-note {
  font: 14.5px/1.55 var(--font-body);
  color: var(--muted);
  margin: 0.25rem 0 1rem;
}

/* Doors and panels: hairline separated, no heavy tinted card fills */
.doors {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(15.5rem, 1fr));
  gap: 1.25rem 1.8rem;
  margin: 1.2rem 0 2rem;
}
.doors-five { grid-template-columns: 1fr; }
@media (min-width: 46rem) {
  .doors-five { grid-template-columns: repeat(6, minmax(0, 1fr)); }
  .doors-five > .door:nth-child(-n+3) { grid-column: span 2; }
  .doors-five > .door:nth-child(n+4) { grid-column: span 3; }
}
.door {
  display: flex;
  flex-direction: column;
  background: transparent;
  border-top: 1px solid var(--line);
  border-left: 3px solid var(--line);
  padding: 0.75rem 0 0.6rem 0.95rem;
}
.door h2 {
  font: 700 1.08rem/1.3 var(--font-head);
  margin: 0 0 0.35rem;
}
.door p { margin: 0 0 0.65rem; font-size: 0.95rem; }
.door .links {
  margin-top: auto;
  font: 13px/1.5 var(--font-ui);
  display: flex;
  flex-wrap: wrap;
  gap: 0.35rem 0.75rem;
}
.start-card {
  border-top: 1px solid var(--line);
  border-bottom: 1px solid var(--line);
  border-left: 3px solid var(--acc);
  background: var(--panel);
  padding: 0.9rem 1.1rem;
  margin: 0 0 1.8rem;
}
.start-card .start-kicker {
  font: 600 11.5px/1.2 var(--font-caps);
  text-transform: uppercase;
  letter-spacing: 0.06em;
  color: var(--acc);
  margin: 0 0 0.25rem;
}
.start-card h2 {
  font: 700 1.2rem/1.3 var(--font-head);
  margin: 0 0 0.3rem;
}
.start-card p { margin: 0 0 0.45rem; font-size: 0.96rem; max-width: 52rem; }
.start-card .links { margin: 0; font: 13.5px/1.4 var(--font-ui); }
.start-card .start-choices { margin: 0.2rem 0 0; }
.start-card .start-choice { margin: 0 0 0.3rem; }
.start-card .start-choice > a:first-child, .start-card .start-choice > strong { font-weight: 600; }
.start-card .start-more { margin: 0.45rem 0 0; padding-top: 0.4rem; border-top: 1px dotted var(--line); color: var(--muted); font-size: 0.9rem; }
.start-card .start-length { color: var(--muted); font-size: 0.9em; white-space: nowrap; }
.panel {
  background: transparent;
  border-top: 1px solid var(--line);
  border-bottom: 1px solid var(--line);
  padding: 0.85rem 0;
  margin: 1rem 0;
}
.panel > h2:first-child, .chart-box > h2:first-child { margin-top: 0; }
.table-scroll {
  overflow-x: auto;
  max-width: 100%;
  -webkit-overflow-scrolling: touch;
  margin: 0.9rem 0 1.5rem;
}
.table-scroll > table.data, .table-scroll > table { margin: 0; }
table.summary-table { max-width: 44rem; }

/* Badges and statuses: meaning colour without pill fills */
.badge, .status {
  display: inline-flex;
  align-items: center;
  gap: 0.38rem;
  font: 600 12px/1.25 var(--font-ui);
  padding: 0;
  border: 0;
  border-radius: 0;
  background: transparent;
  color: var(--muted);
  white-space: nowrap;
}
.badge::before, .status::before {
  content: '';
  width: 6.5px;
  height: 6.5px;
  border-radius: 50%;
  background: currentColor;
  flex: none;
}
.badge-ok, .s-proven { color: var(--ok); }
.badge-warn, .s-open, .s-failed, .s-withdrawn { color: var(--warn); }
.badge-lean { color: var(--lean); }
.badge-comp, .s-computed { color: var(--comp); }
.s-put-in, .s-adopted { color: var(--put); }

/* Booktabs-inspired data tables */
table.data, table.idx {
  width: 100%;
  border-collapse: collapse;
  margin: 0.9rem 0 1.5rem;
  border-top: 1.5px solid var(--rule-heavy);
  border-bottom: 1.5px solid var(--rule-heavy);
  font: 14.5px/1.45 var(--font-ui);
}
table.data th, table.data td, table.idx td {
  text-align: left;
  padding: 0.44rem 0.65rem;
  border-bottom: 1px solid var(--line);
  vertical-align: top;
}
table.data tbody tr:last-child td, table.idx tr:last-child td { border-bottom: none; }
table.data tbody tr:hover, table.idx tbody tr:hover { background: var(--surface-hover); }
table.data thead th {
  font: 600 12px/1.35 var(--font-caps);
  text-transform: uppercase;
  letter-spacing: 0.04em;
  color: var(--muted);
  border-bottom: 1px solid var(--rule-mid);
}
table.data td.num, table.data th.num {
  text-align: right;
  font-variant-numeric: tabular-nums;
}
table.idx td.id { white-space: nowrap; width: 6.5rem; font-variant-numeric: tabular-nums; }
table.idx td.st { white-space: nowrap; width: 8.5rem; }

/* Charts and sheets */
.chart-box {
  background: transparent;
  border-top: 1px solid var(--line);
  border-bottom: 1px solid var(--line);
  padding: 0.9rem 0;
  margin: 1.1rem 0 1.5rem;
  overflow-x: auto;
}
.chart-box svg, .chart-box canvas { max-width: 100%; display: block; }
.tooltip {
  font: 13px/1.45 var(--font-ui);
  margin-top: 0.5rem;
  min-height: 1.4em;
  color: var(--muted);
}
.sheet-scroll {
  overflow-x: auto;
  border: 1px solid var(--line);
  background: var(--bg);
}
table.sheet {
  border-collapse: collapse;
  font-size: 13px;
  line-height: 1.38;
  min-width: 100%;
}
table.sheet th, table.sheet td {
  border: 1px solid var(--line);
  padding: 0.35rem 0.48rem;
  vertical-align: top;
  min-width: 8.5rem;
  text-transform: none;
}
.wb table.sheet th {
  text-transform: none;
  font-family: var(--font-body);
  font-size: 13px;
  color: var(--fg);
  border-bottom: 1px solid var(--line);
  padding: 0.35rem 0.48rem;
  vertical-align: top;
}
table.sheet th.rowhead, table.sheet td.rowhead {
  font-weight: 600;
  background: var(--panel);
  min-width: 9rem;
  position: sticky;
  left: 0;
  z-index: 1;
}
table.sheet tr.band th {
  background: var(--panel);
  color: var(--muted);
  font: italic 600 12px/1.3 var(--font-ui);
  text-align: left;
}
table.sheet td.open { background: color-mix(in srgb, var(--line) 42%, transparent); }
table.sheet td.na { color: var(--muted); text-align: center; }
table.sheet .consts { display: block; margin-top: 0.25rem; color: var(--link); font-size: 12px; }
table.sheet .src { display: block; margin-top: 0.25rem; color: var(--muted); font: 11px/1.3 var(--font-ui); }
.paper-sheets { margin: 1.2rem 0 2rem; }
.paper-sheets h3 { margin: 1.4rem 0 0.45rem; }
.paper-sheets-links {
  margin: 0.4rem 0 0.9rem;
  font: 13px/1.5 var(--font-ui);
  color: var(--muted);
}
.big-sheet-pz { margin: 0.85rem 0 1.35rem; }
.big-sheet-toolbar {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0.4rem 0.55rem;
  margin-bottom: 0.45rem;
  font: 12.5px/1.3 var(--font-ui);
}
.big-sheet-toolbar button {
  padding: 0.26rem 0.6rem;
  font: inherit;
  color: var(--fg);
  background: var(--panel);
  border: 1px solid var(--line);
  border-radius: 3px;
  cursor: pointer;
}
.big-sheet-toolbar button:hover { border-color: var(--acc); }
.big-pz-zoom {
  font-family: var(--font-mono);
  font-size: 12px;
  color: var(--fg);
  min-width: 3.4rem;
}
.big-sheet-viewport {
  overflow: hidden;
  position: relative;
  width: 100%;
  height: 70vh;
  min-height: 340px;
  max-height: 760px;
  border: 1px solid var(--line);
  border-radius: 3px;
  background: var(--bg);
  cursor: grab;
  touch-action: none;
}
.big-sheet-viewport.is-dragging { cursor: grabbing; }
.big-sheet-stage {
  position: absolute;
  left: 0;
  top: 0;
  transform-origin: 0 0;
  will-change: transform;
}
.anchor-alias { display: block; position: relative; top: -1rem; visibility: hidden; height: 0; }

/* Homepage: questions and answers (the two companion pages in brief: a column each, a fold a group, one line a question) */
#questions-and-answers h2 {
  margin: 2.2rem 0 0.5rem;
  padding-bottom: 0.25rem;
  border-bottom: 1px solid var(--line);
}
#questions-and-answers .lead { margin: 0 0 0.8rem; color: var(--muted); }
.qa-columns { display: grid; grid-template-columns: repeat(auto-fit, minmax(19rem, 1fr)); gap: 0.6rem 2.4rem; align-items: start; }
.qa-column { min-width: 0; }
.qa-column h3 { font: 700 1.05rem/1.35 var(--font-head); margin: 0 0 0.15rem; }
.qa-column h3 a { color: inherit; text-decoration: none; }
.qa-column h3 a:hover { text-decoration: underline; }
.qa-counts { margin: 0 0 0.45rem; font: 13.5px/1.5 var(--font-ui); color: var(--muted); }
details.qa-group { border-top: 1px solid var(--line); }
details.qa-group:last-child { border-bottom: 1px solid var(--line); }
details.qa-group > summary { cursor: pointer; padding: 0.38rem 0; font: 600 14.5px/1.45 var(--font-ui); }
details.qa-group > summary .qa-n { color: var(--muted); font-weight: 400; font-variant-numeric: tabular-nums; margin-right: 0.3em; }
.qa-chip { white-space: nowrap; color: var(--muted); font-weight: 400; font-size: 13px; margin-right: 0.25em; }
/* the states small here, so the questions' words lead (the owner, 18 Dec: "they kind of overpower the actual words") */
.qa-column .astate { font-size: 8.5px; font-weight: 500; letter-spacing: 0.04em; padding: 0 0.35em; border-color: color-mix(in srgb, currentColor 45%, transparent); vertical-align: 0.2em; opacity: 0.85; }
/* the claims index: its contents at the side, as the papers have them */
main:has(> .claims-page), main:has(.claims-page) { max-width: 72rem; }
.claims-page { display: grid; grid-template-columns: minmax(0, 1fr); gap: 0 3rem; }
@media (min-width: 1100px) { .claims-page { grid-template-columns: 15rem minmax(0, 54rem); align-items: start; } }
.claims-body { min-width: 0; }
main .claims-page details.wbtoc li a, main .claims-page details.wbtoc li a:visited { text-decoration: none; }
details.qa-group ul { list-style: none; padding: 0 0 0.5rem 1.1rem; margin: 0; }
details.qa-group li { margin: 0 0 0.3rem; font: 14.5px/1.45 var(--font-body); }
@media (max-width: 640px) { details.qa-group > summary { padding: 0.26rem 0; line-height: 1.35; } #questions-and-answers .lead { font-size: 1rem; } }
h2 .num, h3 .num, h4 .num {
  color: var(--muted);
  font-weight: 400;
  margin-right: 0.45em;
  font-variant-numeric: tabular-nums;
}
ol.result-list {
  list-style: none;
  padding: 0;
  margin: 0.4rem 0 1.8rem;
  border-top: 1px solid var(--line);
}
.result-entry {
  border-bottom: 1px solid var(--line);
  padding: 0.78rem 0 0.72rem;
  min-width: 0;
  max-width: 100%;
}
.result-entry-miss {
  border-left: 3px solid var(--warn);
  padding-left: 0.85rem;
}
.entry-head {
  display: flex;
  flex-wrap: wrap;
  align-items: baseline;
  gap: 0.25rem 0.65rem;
  margin-bottom: 0.2rem;
}
.entry-claim {
  font: 700 1.04rem/1.36 var(--font-head);
  margin: 0;
}
.entry-id {
  font: 600 12px/1.2 var(--font-ui);
  color: var(--muted);
  font-variant-numeric: tabular-nums;
}
.entry-formula {
  font-size: 0.96rem;
  min-width: 0;
  max-width: 100%;
  overflow-x: auto;
  overflow-y: hidden;
  padding: 0.15rem 0;
}
.entry-formula-display { margin: 0.25rem 0; }
.entry-formula mjx-container, .pdg-law mjx-container {
  max-width: 100%;
  overflow-x: auto;
  overflow-y: hidden;
  vertical-align: middle;
}
.entry-metric {
  font: 600 13.5px/1.45 var(--font-ui);
  color: var(--fg);
  margin: 0.18rem 0;
  font-variant-numeric: tabular-nums;
}
.entry-links {
  margin: 0.22rem 0;
  font: 13px/1.5 var(--font-ui);
  color: var(--muted);
}
.sc-link {
  font-variant-caps: small-caps;
  letter-spacing: 0.04em;
  font-weight: 600;
}
.entry-ref {
  color: var(--muted);
  font-size: 12.5px;
}
.entry-doc {
  font: 14.5px/1.55 var(--font-body);
  color: var(--fg);
  margin: 0.2rem 0 0;
}
.counts-foot {
  margin-top: 2.2rem;
  padding: 0.8rem 0 0.8rem 1rem;
  background: transparent;
  border-top: 1px solid var(--line);
  border-bottom: 1px solid var(--line);
  border-left: 3px solid var(--line);
  font: 13.5px/1.55 var(--font-ui);
  color: var(--muted);
  overflow-wrap: anywhere;
}
.counts-foot strong { color: var(--fg); }
.entry-claim, .entry-metric, .entry-doc, .entry-links, .entry-links a, .entry-links code, .home-lead {
  overflow-wrap: anywhere;
}

/* PDG status page */
.pdg-figure {
  margin: 0.8rem 0 1.8rem;
  border-top: 1.5px solid var(--rule-heavy);
  border-bottom: 1.5px solid var(--rule-heavy);
  padding: 0.55rem 0 0.65rem;
}
.pdg-figure figcaption {
  font: 13.5px/1.5 var(--font-body);
  color: var(--muted);
  margin-top: 0.6rem;
}
.ov-axis-head {
  display: grid;
  grid-template-columns: minmax(9rem, 1fr) 10rem 5.5rem;
  align-items: center;
  gap: 0.6rem;
  padding: 0.2rem 0.45rem 0.35rem;
  border-bottom: 1px solid var(--rule-mid);
  font: 600 11.5px/1.3 var(--font-caps);
  text-transform: uppercase;
  letter-spacing: 0.04em;
  color: var(--muted);
}
.ov-axis-ticks {
  display: flex;
  justify-content: space-between;
  font-size: 10.5px;
  text-transform: none;
  letter-spacing: 0;
}
.devaxis {
  position: relative;
  display: inline-block;
  width: 10rem;
  height: 12px;
  vertical-align: middle;
  margin-right: 0.45rem;
}
.devaxis::before {
  content: '';
  position: absolute;
  left: 0;
  right: 0;
  top: 50%;
  height: 1px;
  background: var(--rule-mid);
}
.devtick {
  position: absolute;
  top: 3px;
  width: 1px;
  height: 6px;
  background: var(--line);
}
.devdot {
  position: absolute;
  top: 50%;
  width: 7px;
  height: 7px;
  border-radius: 50%;
  background: var(--acc);
  transform: translate(-50%, -50%);
}
.devdot-off { background: var(--warn); }
.devaxis-none { opacity: 0.35; }
.ov { display: grid; gap: 0; margin: 0; }
.ov-row {
  display: grid;
  grid-template-columns: minmax(9rem, 1fr) 10rem 5.5rem;
  align-items: center;
  gap: 0.6rem;
  padding: 0.28rem 0.45rem;
  border-bottom: 1px solid color-mix(in srgb, var(--line) 55%, transparent);
  text-decoration: none;
  color: inherit;
  font: 14.5px/1.4 var(--font-body);
}
.ov-row:last-child { border-bottom: none; }
.ov-row:hover { background: var(--surface-hover); text-decoration: none; }
.ov-name { min-width: 0; overflow-wrap: anywhere; }
.ov-val { font-variant-numeric: tabular-nums; text-align: right; font-family: var(--font-ui); font-size: 13.5px; white-space: nowrap; }
.pdg-rows { display: grid; gap: 0.9rem; margin-bottom: 1.8rem; }
.pdg-row {
  border-top: 1px solid var(--line);
  border-left: 3px solid var(--ok);
  padding: 0.8rem 0 0.4rem 1rem;
  min-width: 0;
}
.pdg-row-off { border-left-color: var(--warn); }
.pdg-row-part { border-left-color: var(--acc); }
.pdg-row-open { border-left-color: var(--sb-notyet-stroke); }
.pdg-row.is-open,
.pdg-row[data-open="true"],
.pdg-row:target {
  background: var(--panel);
  border-top-color: var(--acc);
  border-right: 1px solid var(--line);
  border-bottom: 1px solid var(--line);
  border-left-width: 5px;
  padding-right: 1rem;
  padding-bottom: 0.65rem;
  box-shadow: 0 0 0 1px color-mix(in srgb, var(--acc) 35%, transparent);
  border-radius: 3px;
}
.pdg-head { display: flex; justify-content: space-between; gap: 1rem; align-items: baseline; flex-wrap: wrap; }
.pdg-name { font: 700 1.05rem/1.35 var(--font-head); min-width: 0; overflow-wrap: anywhere; }
.pdg-nums {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(12rem, 1fr));
  gap: 0.45rem 1.2rem;
  margin: 0.5rem 0;
  font-variant-numeric: tabular-nums;
  font-family: var(--font-ui);
  font-size: 14px;
}
.pdg-nums > div { min-width: 0; overflow-wrap: anywhere; }
.pdg-row code { overflow-wrap: anywhere; }
.pdg-row .lbl {
  display: block;
  font: 600 11px/1.3 var(--font-caps);
  text-transform: uppercase;
  letter-spacing: 0.05em;
  color: var(--muted);
}
.pdg-law { overflow-x: auto; overflow-y: hidden; padding: 0.2rem 0; max-width: 100%; }
.pdg-off { font: 14px/1.5 var(--font-body); margin: 0.35rem 0; color: var(--warn); }
.pdg-test { font: 13px/1.5 var(--font-ui); color: var(--muted); overflow-wrap: anywhere; }
.pdg-test .lbl { display: inline; margin-right: 0.5rem; }

/* Feynman diagrams page */
.fd-grid { display: grid; grid-template-columns: repeat(auto-fill, minmax(340px, 1fr)); gap: 1rem 1.4rem; margin: 0.8rem 0 1.6rem; }
.fd-grid figure { margin: 0; min-width: 0; }
.fd-grid figcaption { font-size: 13px; color: var(--muted); line-height: 1.4; margin-top: 0.2rem; }
svg.fd { width: 100%; height: auto; display: block; font-family: var(--font-ui); }
svg.fd .lv { stroke: var(--line); stroke-width: 1; stroke-dasharray: 2 3; }
svg.fd .ax { fill: var(--muted); font-size: 11px; }
svg.fd .tk { font-size: 12px; }
svg.fd .tk.pz { fill: var(--muted); }
svg.fd .ln { fill: none; stroke: var(--fg); stroke-width: 2; stroke-linejoin: round; }
svg.fd .kd { fill: var(--fg); font-size: 13px; font-family: var(--font-body); font-style: italic; }
svg.fd .st { stroke: var(--muted); stroke-width: 1.3; stroke-dasharray: 4 3; }
svg.fd .sx { fill: var(--bg); stroke: var(--muted); stroke-width: 1.2; }
svg.fd .sl { fill: var(--muted); font-size: 11px; font-family: var(--font-body); font-style: italic; }
svg.fd .vx { fill: var(--fg); }
svg.fd .sg { font-size: 13px; font-weight: 700; }
svg.fd .tot { font-size: 13px; font-weight: 700; }
svg.fd .pl { fill: var(--acc); }
svg.fd .mi { fill: var(--warn); }
.fd-key { font-size: 13.5px; color: var(--muted); }
table.fd-table thead th { text-transform: none; }
.fdc-fig { margin: 0.6rem 0 1rem; max-width: 860px; }
.fdc-fig figcaption { font-size: 13px; color: var(--muted); line-height: 1.4; margin-top: 0.3rem; }
.fdc-legend { list-style: none; display: flex; flex-wrap: wrap; gap: 0.3rem 1.1rem; padding: 0; margin: 0 0 0.4rem;
  font-size: 13.5px; font-family: var(--font-ui); color: var(--fg); }
.fdc-legend li { display: inline-flex; align-items: center; gap: 0.35rem; }
svg.fdc-key { width: 22px; height: 14px; }
svg.fdc { width: 100%; height: auto; display: block; font-family: var(--font-ui); }
svg.fdc.fdc-narrow { display: none; }
svg.fdc .gr { stroke: var(--line); stroke-width: 1; }
svg.fdc .ax { fill: var(--muted); }
svg.fdc .ax.lp { font-style: italic; }
svg.fdc .dl { fill: var(--fg); }
.sr .ln { fill: none; stroke-width: 2; stroke-linejoin: round; }
.sr .mk { stroke: var(--bg); stroke-width: 1.5; }
.sr .mk.hollow { fill: var(--bg); stroke-width: 2; }
.sr .hit { fill: transparent; stroke: none; }
.s-qed .ln { stroke: var(--put); } .s-qed .mk { fill: var(--put); }
.s-hist .ln { stroke: var(--fg); } .s-hist .mk { fill: var(--fg); }
.s-back .ln { stroke: var(--acc); } .s-back .mk { fill: var(--acc); }
.s-sum .ln { stroke: var(--warn); } .s-sum .mk { fill: var(--warn); }
.s-work .ln { stroke: var(--lean); stroke-dasharray: 5 3; } .s-work .mk.hollow { stroke: var(--lean); }
svg.fdc .pt:hover .mk { stroke: var(--fg); }
table.fd-table tfoot th, table.fd-table tfoot td { border-top: 1px solid var(--rule-mid); font-weight: normal; }
.fd-facts { padding-left: 1.3rem; }
table.fd-table td.nowrap { white-space: nowrap; }
.fd-facts > li { margin-bottom: 0.6rem; }
@media (max-width: 600px) {
  svg.fdc.fdc-wide { display: none; }
  svg.fdc.fdc-narrow { display: block; }
}

/* Dependence page: the ledger's settings against the parts of the package (tools/build_dependence_page.py) */
/* the heat map takes the column's width (the owner, 20 Dec: it did not go as wide as it should) */
.dep-fig { margin: 0.6rem 0 1rem; }
svg.dep { width: 100%; height: auto; display: block; font-family: var(--font-ui); }
svg.dep .colhead { fill: var(--fg); font-size: 11px; }
svg.dep .colhead.ex { fill: var(--muted); }
svg.dep .rowlab { fill: var(--fg); font-size: 11px; font-family: var(--font-mono); }
svg.dep .bg { fill: var(--panel); }
svg.dep .num { font-size: 10px; font-variant-numeric: tabular-nums; fill: var(--fg); }
svg.dep .num.inv { fill: var(--bg); }
svg.dep .num.ex { fill: var(--muted); }
svg.dep .sep { stroke: var(--rule-mid); stroke-width: 1; }
svg.dep g.cell:hover rect, svg.dep g.reach:hover rect, svg.dep g.row:hover .rowhit { stroke: var(--fg); stroke-width: 1.2; }
svg.dep .rowhit { fill: transparent; }
svg.dep .h1 { fill: color-mix(in srgb, var(--sb-pos-full) 12%, var(--bg)); }
svg.dep .h2 { fill: color-mix(in srgb, var(--sb-pos-full) 24%, var(--bg)); }
svg.dep .h3 { fill: color-mix(in srgb, var(--sb-pos-full) 40%, var(--bg)); }
svg.dep .h4 { fill: color-mix(in srgb, var(--sb-pos-full) 55%, var(--bg)); }
svg.dep .h5 { fill: color-mix(in srgb, var(--sb-pos-full) 80%, var(--bg)); }
svg.dep .h6 { fill: var(--sb-pos-full); }
.dep-kind { stroke: none; }
.dep-kind.k0 { fill: var(--put); }
.dep-kind.k1 { fill: var(--acc); }
.dep-kind.k2 { fill: var(--lean); }
.dep-kind.k3 { fill: var(--muted); }
.dep-legend { display: flex; flex-wrap: wrap; gap: 0.3rem 1.1rem; align-items: center; font: 13px/1.4 var(--font-ui); color: var(--muted); margin: 0.4rem 0; }
.dep-legend span { display: inline-flex; align-items: center; gap: 0.35rem; }
.dep-legend svg { width: 12px; height: 12px; }
.dep-scale i { display: inline-block; width: 18px; height: 12px; vertical-align: -1px; }
.dep-scale .h1 { background: color-mix(in srgb, var(--sb-pos-full) 12%, var(--bg)); }
.dep-scale .h2 { background: color-mix(in srgb, var(--sb-pos-full) 24%, var(--bg)); }
.dep-scale .h3 { background: color-mix(in srgb, var(--sb-pos-full) 40%, var(--bg)); }
.dep-scale .h4 { background: color-mix(in srgb, var(--sb-pos-full) 55%, var(--bg)); }
.dep-scale .h5 { background: color-mix(in srgb, var(--sb-pos-full) 80%, var(--bg)); }
.dep-scale .h6 { background: var(--sb-pos-full); }
/* the page's prose at the site's own size (the owner, 18 Dec: "the font on the dependence page looks smaller") */
.dep-cap { margin: 0.5rem 0; max-width: 44rem; }
details.dep-table summary { cursor: pointer; font: 14px/1.4 var(--font-ui); color: var(--link); margin: 0.6rem 0; }
table.dep-t thead th { text-transform: none; }
table.dep-t td code { white-space: normal; overflow-wrap: anywhere; }
table.dep-t td code.nm { white-space: nowrap; overflow-wrap: normal; }
svg.dep g.read:hover rect { stroke: var(--fg); stroke-width: 1.2; }
ul.dep-cmds { list-style: none; padding: 0; margin: 0.3rem 0 0; font: 13px/1.45 var(--font-ui); color: var(--muted); }
ul.dep-cmds li { margin: 0.15rem 0; }
ul.dep-cmds code { white-space: normal; overflow-wrap: anywhere; }
.dep-cap.dep-lead { color: var(--fg); }
ol.dep-rescues { list-style: none; padding: 0; margin: 0.8rem 0 1rem; display: grid; gap: 0.45rem; max-width: 56rem; }
li.rescue { border: 1px solid var(--rule-mid); border-radius: 6px; padding: 0.4rem 0.7rem 0.45rem; }
.rp-head { display: flex; flex-wrap: wrap; align-items: baseline; gap: 0.25rem 0.7rem; }
.rp-n { font: 600 15px/1.2 var(--font-ui); font-variant-numeric: tabular-nums; min-width: 1.5rem; text-align: right; color: var(--fg); }
.rp-pair { font-size: 14px; }
.rp-pair code { white-space: nowrap; }
svg.dep-k { width: 10px; height: 10px; margin: 0 0.25rem 0 0.1rem; vertical-align: 0; }
.rp-tags { display: inline-flex; flex-wrap: wrap; gap: 0.3rem; }
.dep-tag { font: 12px/1.35 var(--font-ui); color: var(--muted); border: 1px solid var(--rule-mid); border-radius: 9px; padding: 0 0.45rem; }
ul.rp-alts { list-style: none; margin: 0.2rem 0 0 2.2rem; padding: 0; font: 13px/1.5 var(--font-ui); color: var(--muted); }
ul.rp-alts code.alt { white-space: normal; overflow-wrap: anywhere; color: var(--fg); }
details.dep-other summary { cursor: pointer; font: 14px/1.4 var(--font-ui); color: var(--link); margin: 0.4rem 0; }
ul.dep-untested { list-style: none; padding: 0; margin: 0.3rem 0 0.8rem; display: flex; flex-wrap: wrap; gap: 0.3rem 1.4rem; }
.dep-red { font: 13px/1.4 var(--font-ui); color: var(--muted); }
/* Ledger page: every setting of physics.config, sorted by what rests on it: tiles, then rows that open
   (tools/build_ledger_page.py) */
.led-abstract p { max-width: 46rem; }
.led-filter { margin: 0.4rem 0 1.3rem; }
.led-bar { display: flex; flex-wrap: wrap; gap: 0.5rem 0.9rem; align-items: center; margin: 0.4rem 0 0.7rem; }
.led-chips { display: flex; flex-wrap: wrap; gap: 0.35rem; }
.led-chip { font: 13px/1.5 var(--font-ui); color: var(--fg); background: transparent; border: 1px solid var(--rule-mid); border-radius: 11px; padding: 0.05rem 0.6rem; display: inline-flex; align-items: center; }
.led-chip b { font-weight: 600; font-variant-numeric: tabular-nums; margin-left: 0.35rem; color: var(--muted); }
.led-js .led-chip { cursor: pointer; }
.led-js .led-chip:hover { background: var(--surface-hover); }
.led-js .led-chip[aria-pressed='true'] { border-color: var(--acc); box-shadow: inset 0 0 0 1px var(--acc); background: var(--surface-hover); }
.led-search { font: 14px/1.4 var(--font-ui); color: var(--fg); background: var(--bg); border: 1px solid var(--rule-mid); border-radius: 6px; padding: 0.25rem 0.55rem; width: 15rem; max-width: 100%; min-width: 0; box-sizing: border-box; }
dl.led-kinds { display: grid; grid-template-columns: repeat(auto-fill, minmax(min(100%, 21rem), 1fr)); gap: 0.1rem 1.6rem; margin: 0; font: 13px/1.5 var(--font-ui); color: var(--muted); }
dl.led-kinds > div { display: flex; gap: 0.5rem; align-items: baseline; }
dl.led-kinds dt { flex: 0 0 6.8rem; }
dl.led-kinds dd, dl.led-facts dd { margin: 0; }
.led-tag { font: 12px/1.5 var(--font-ui); color: var(--muted); white-space: nowrap; display: inline-flex; align-items: center; }
svg.led-k * { fill: none; stroke: var(--muted); stroke-width: 1.4; }
.led-none { color: var(--muted); }
.led-set[hidden], .led-group[hidden] { display: none; }
.led-set code { white-space: normal; overflow-wrap: anywhere; }
.led-tiles { display: grid; grid-template-columns: repeat(auto-fill, minmax(min(100%, 19rem), 1fr)); gap: 0.8rem; margin: 0.8rem 0 1.6rem; }
.led-tile { border: 1px solid var(--rule-mid); border-radius: 8px; padding: 0.65rem 0.85rem 0.6rem; min-width: 0; display: flex; flex-direction: column; gap: 0.35rem; }
.led-tile:target { border-color: var(--acc); box-shadow: 0 0 0 1px var(--acc); }
.led-tile > p { margin: 0; }
.led-head { display: flex; justify-content: space-between; align-items: baseline; gap: 0.2rem 0.6rem; flex-wrap: wrap; }
.led-tile .led-name code.nm { font-size: 15px; font-weight: 600; }
.led-big { font: 13px/1.35 var(--font-ui); color: var(--muted); }
.led-big a { color: inherit; text-decoration: none; }
.led-big a:hover { text-decoration: underline; }
.led-n { font: 600 1.7rem/1.1 var(--font-ui); color: var(--sb-pos-full); font-variant-numeric: tabular-nums; margin-right: 0.2rem; }
.led-what { font-size: 14.5px; line-height: 1.45; overflow-wrap: anywhere; }
dl.led-facts { margin: 0.1rem 0 0; font-size: 13px; line-height: 1.5; display: grid; gap: 0.25rem; }
dl.led-facts dt { color: var(--muted); font: 12px/1.5 var(--font-ui); }
dl.led-facts dd { overflow-wrap: anywhere; }
details.led-more { margin-top: auto; padding-top: 0.3rem; }
details.led-more > summary, details.led-fold > summary { cursor: pointer; font: 13px/1.4 var(--font-ui); color: var(--link); }
.led-rows { border-top: 1px solid var(--line); margin: 0.6rem 0 1.6rem; }
details.led-row { border-bottom: 1px solid var(--line); }
details.led-row:target, details.led-row[open] { background: var(--surface-hover); }
details.led-row > summary { display: grid; grid-template-columns: 0.8rem minmax(9rem, 17rem) 7.6rem minmax(0, 1fr) auto; gap: 0.1rem 0.8rem; align-items: baseline; padding: 0.28rem 0.4rem; cursor: pointer; list-style: none; font-size: 14px; }
details.led-row > summary::-webkit-details-marker { display: none; }
details.led-row > summary::before { content: '▸'; color: var(--muted); font: 11px/1.4 var(--font-ui); }
details.led-row[open] > summary::before { content: '▾'; }
details.led-row > summary .led-name { min-width: 0; overflow-wrap: anywhere; }
details.led-row > summary .led-val { min-width: 0; color: var(--muted); }
details.led-row > summary .led-reach { font: 13px/1.5 var(--font-ui); color: var(--muted); text-align: right; white-space: nowrap; }
.led-entry { padding: 0.1rem 0.4rem 0.7rem 2rem; max-width: 54rem; font-size: 14px; line-height: 1.5; overflow-wrap: anywhere; }
.led-more .led-entry { padding: 0.3rem 0 0; }
.led-entry p.led-mean { margin: 0.15rem 0 0.3rem; }
table.led-prices { max-width: 44rem; }
.led-note { display: block; margin-top: 0.25rem; font-size: 13px; line-height: 1.45; color: var(--muted); }
details.led-long { display: inline-block; vertical-align: top; }
details.led-long summary { cursor: pointer; }
details.led-long[open] summary { color: var(--muted); }
@media (max-width: 720px) {
  details.led-row > summary { grid-template-columns: 0.8rem minmax(0, 1fr) auto; }
  details.led-row > summary .led-val { grid-column: 2; }
  .led-entry { padding-left: 1.6rem; }
}
table.dep-score { max-width: 40rem; }
@media (max-width: 520px) { ul.rp-alts { margin-left: 0.4rem; } }

/* Web papers and long pages */
.wb a, .wb a:visited { color: var(--link); text-decoration: underline; text-decoration-thickness: 1px; text-underline-offset: 2px; text-decoration-color: color-mix(in srgb, var(--link) 35%, transparent); }
.wb a:hover { text-decoration-color: var(--link); }
.wb a[role="doc-biblioref"], .wb .citation a { text-decoration: none; }
.wb div.center { text-align: center; font-size: 0.92em; margin: 0.6rem 0 1.2rem; }
.wbpage { display: grid; grid-template-columns: minmax(0, 46rem); justify-content: center; gap: 0 3.5rem; max-width: 72rem; margin: 0 auto; padding: 0 1.2rem 6rem; }
@media (min-width: 1100px) { .wbpage.hastoc { grid-template-columns: 15rem minmax(0, 46rem); } }
@media (min-width: 1100px) { .wbpage.hastoc > details.wbtoc { grid-column: 1; } .wbpage.hastoc > article.wb { grid-column: 2; } }
.wb { min-width: 0; }
details.wbtoc { font: 13px/1.45 var(--font-ui); margin: .4rem 0 1rem; }
details.wbtoc > summary { cursor: pointer; color: var(--muted); font-size: 11px; letter-spacing: .07em; text-transform: uppercase; margin-bottom: .4rem; }
@media (min-width: 1100px) { details.wbtoc { position: sticky; top: calc(var(--sn-h) + var(--sn2-h) + 0.8rem); max-height: calc(100vh - var(--sn-h) - var(--sn2-h) - 1.8rem); overflow-y: auto; margin: 2.2rem 0 0; padding-right: .4rem; } }
.wbtoc ul { list-style: none; margin: 0; padding: 0; }
.wbtoc li a, .wbtoc li a:visited { display: block; color: var(--fg); opacity: .78; text-decoration: none; padding: 2px 0 2px 8px; border-left: 2px solid transparent; }
.wbtoc li a:hover, .wbtoc li a.here { opacity: 1; border-left-color: var(--acc); }
.wbtoc li.t1 a { font-weight: 600; opacity: .95; margin-top: .55rem; }
.wbtoc li.k-part a { text-transform: uppercase; letter-spacing: .05em; font-size: 11.5px; margin-top: 1rem; }
.wbtoc li.t2 a { padding-left: 16px; }
.wbtoc li.k-chapter a { padding-left: 8px; font-weight: 600; margin-top: .35rem; }
.wbtoc li.t3 a { padding-left: 20px; font-size: 12.5px; }
.wbtoc .num { color: inherit; font-variant-numeric: tabular-nums; margin-right: .25em; }   /* the link's own colour: muted under the link's opacity fell below 4.5:1 */
.wbtoc details.wbch > summary { list-style: none; cursor: default; position: relative; }
.wbtoc details.wbch > summary::-webkit-details-marker { display: none; }
.wbtoc details.wbch > summary::before { content: '\\25B8'; position: absolute; left: -6px; top: 3px; font-size: 10px; color: var(--muted); cursor: pointer; transition: transform .15s; }
.wbtoc details.wbch[open] > summary::before { transform: rotate(90deg); }
.wbtoc details.wbch > ul { margin-bottom: .3rem; }
/* The book: the contents page (site/book.html) and a page per chapter (site/book/<chapter>.html; scripts/webbook.py). */
.wb ul.wbcontents { list-style: none; padding: 0; margin: .6rem 0 1.4rem; font: 15px/1.5 var(--font-ui); }
.wb ul.wbcontents > li.k-chapter { margin: .75rem 0 0; }
.wb ul.wbcontents > li.k-chapter > a { font-weight: 600; }
.wb ul.wbcontents ul { list-style: none; padding: 0 0 0 1.5rem; margin: .15rem 0 0; font-size: 13.5px; }
.wb ul.wbcontents ul li { margin: .12rem 0; }
.wb ul.wbcontents .num { color: var(--muted); font-variant-numeric: tabular-nums; margin-right: .3em; }
.wb .wbpager { font: 14px/1.6 var(--font-ui); text-align: center; margin: 2.6rem 0 .8rem; padding-top: .8rem; border-top: 1px solid var(--line); }
/* A section of a chapter page is laid out only when it comes near the screen; once seen, its height is remembered. */
.wb section.wbsec { content-visibility: auto; contain-intrinsic-size: auto 1600px; }
@media print { .wb section.wbsec { content-visibility: visible; } }
/* There a jump is instant: a smooth scroll would lay out every section it passes and land short of its anchor. */
html:has(section.wbsec) { scroll-behavior: auto; }
/* Formulas are MathML, drawn by the browser (scripts/webbook.py): a font with a MATH table stretches brackets and roots. */
math { font-family: "Latin Modern Math", "STIX Two Math", "Cambria Math", math; }
/* A formula on its own line gets room around it, more above than below (its own depth opens the space below); a wide one scrolls. */
math[display="block"] { margin: 1.35em 0 1em; padding: .15em 0; max-width: 100%; overflow-x: auto; overflow-y: hidden; }
/* Formulas set side by side (\\qquad) are cut into pieces in a row that wraps: on a narrow column a piece goes to the next line. */
.eqrow { display: flex; flex-wrap: wrap; justify-content: center; align-items: baseline; column-gap: 2em; row-gap: .6em; margin: 1.35em 0 1em; }
.eqrow > math[display="block"] { margin: 0; }
h1.title { font-size: 1.85rem; line-height: 1.22; margin: 1.4rem 0 .45rem; letter-spacing: -.01em; font-family: var(--font-head); }
p.subtitle { font-size: 1.22rem; line-height: 1.38; margin: -.1rem 0 .7rem; color: var(--fg); opacity: .86; }
p.author { color: var(--muted); font-style: italic; margin: 0 0 1.4rem; }
.paper-pdf { margin: -0.25rem 0 0.9rem; }
.wb a.iconlink { text-decoration: none; }
.wb a.iconlink:hover { text-decoration: underline; }
.wb h2 { font-size: 1.5rem; line-height: 1.25; margin: 3.2rem 0 .8rem; padding-top: 1rem; border-top: 1px solid var(--line); }
.wb h2.chapter { font-size: 1.75rem; margin-top: 3.6rem; }
.wb h2.part { font-size: 1.05rem; letter-spacing: .09em; text-transform: uppercase; text-align: center; margin: 5rem 0 1.4rem; padding: 1.1rem 0; border-top: 3px double var(--line); border-bottom: 1px solid var(--line); }
.wb h3 { font-size: 1.22rem; line-height: 1.3; margin: 2.4rem 0 .55rem; }
.wb h4 { font-size: 1.05rem; margin: 1.7rem 0 .4rem; }
.wb h2 .num, .wb h3 .num, .wb h4 .num { color: var(--muted); font-weight: 400; margin-right: .5em; font-variant-numeric: tabular-nums; }
.wb h2.part .num { display: block; font-size: .8rem; margin: 0 0 .3rem; }
.wb .runin strong { font-weight: 700; }
.wb p { margin: .75em 0; hyphens: auto; -webkit-hyphens: auto; }
.wb ul, .wb ol { padding-left: 1.4rem; }
.wb li { margin: .25em 0; }
.wb .math.display { display: block; margin: .8em 0; overflow-x: auto; overflow-y: hidden; max-width: 100%; }
mjx-container[display="true"] { display: block; overflow-x: auto; overflow-y: hidden; padding: .15em 0; max-width: 100%; }
/* an inline formula sits on the baseline; only one wider than its line (marked by MATHJAX_WIDE_JS) is a box that scrolls */
mjx-container.mjx-wide { display: inline-block; max-width: 100%; overflow-x: auto; overflow-y: hidden; vertical-align: middle; }
.wb table { width: 100%; border-collapse: collapse; margin: 1.2rem 0; border-top: 1.5px solid var(--rule-heavy); border-bottom: 1.5px solid var(--rule-heavy); font: 14.5px/1.45 var(--font-ui); }
.wb th { font: 600 12px/1.35 var(--font-caps); text-transform: uppercase; letter-spacing: .04em; color: var(--muted); text-align: left; border-bottom: 1px solid var(--rule-mid); vertical-align: bottom; padding: .42rem .65rem; }
.wb td { vertical-align: top; padding: .42rem .65rem; border-bottom: 1px solid var(--line); }
.wb tbody tr:last-child td { border-bottom: none; }
.wb tbody tr:hover { background: var(--surface-hover); }
.wb figure { margin: 1.6rem 0; text-align: center; }
.wb figcaption { text-align: left; margin-top: .5rem; }
.wb #refs { font-size: 14px; }
.wb hr { border: 0; border-top: 1px solid var(--line); margin: 2rem 0; }
.wbmk { font: 11px/1.35 var(--font-ui); color: var(--muted); }
.wbmk a { color: var(--muted); text-decoration: none; border-bottom: 1px dotted var(--muted); white-space: nowrap; }
.astate { display: inline-block; font: 600 10.5px/1.45 var(--font-ui); letter-spacing: 0.06em; text-transform: uppercase; padding: 0 0.5em; margin: 0 0.1em; border: 1px solid currentColor; border-radius: 3px; vertical-align: 0.15em; white-space: nowrap; }
.astate-done { color: var(--ok); }
.astate-part { color: var(--acc); }
.astate-notyet { color: var(--warn); }
.astate-open { color: var(--muted); }
.wbmk-L { color: var(--lean); }
.wbmk-L a { color: var(--lean); border-color: var(--lean); }
.wbmk-T { color: var(--test); }
.wbmk-T a { color: var(--test); border-color: var(--test); }
.wbmk-S { color: var(--source); }
.wbmk-S a { color: var(--source); border-color: var(--source); }
.wbblank { color: var(--blank); font: 12px var(--font-ui); }
.wbline { display: inline-block; width: 2.2em; border-bottom: 1px solid var(--blank); }
figure.wbfig { margin: 1.4rem 0; }
figure.wbfig img { background: #fff; max-width: 100%; height: auto; }
figcaption { font-size: 14px; color: var(--muted); }
.livecap { font: 12px var(--font-ui); color: var(--muted); margin-top: .3rem; }
.csl-entry { display: flex; gap: .5rem; font-size: 14px; margin: .25rem 0; }
.csl-left-margin { min-width: 2.8em; color: var(--muted); }
.citation a { text-decoration: none; }
blockquote, .quote { border-left: 3px solid var(--line); margin-left: 0; padding-left: 1rem; color: var(--muted); }

/* Claim pages */
main h1 { font-size: 1.55rem; line-height: 1.3; margin: 1.4rem 0 0.6rem; font-weight: 700; }
main h1 .id { font: 600 0.95rem var(--font-ui); display: block; color: var(--muted); margin-bottom: 0.2rem; letter-spacing: 0.03em; }
main h2 { font: 700 1.15rem/1.3 var(--font-head); margin: 2rem 0 0.55rem; padding-bottom: 0.25rem; border-bottom: 1px solid var(--line); }
main h3 { font: 700 1rem/1.3 var(--font-head); margin: 1.5rem 0 0.4rem; color: var(--muted); }
dl.facts { display: grid; grid-template-columns: 9.5rem 1fr; gap: 0.3rem 1rem; margin: 1rem 0; font: 14px/1.5 var(--font-ui); }
dl.facts dt { color: var(--muted); font-family: var(--font-caps); }
dl.facts dd { margin: 0; }
p.notshown { border-left: 3px solid var(--line); padding-left: 0.85rem; color: var(--fg); }
.warn { background: var(--warnbg); border-left: 3px solid var(--warn); padding: 0.45rem 0.85rem; margin: 1rem 0; }
.cite-box { background: transparent; border-left: 3px solid var(--link); padding: 0.45rem 0.85rem; margin: 1rem 0; }
ul.plain { padding-left: 1.15rem; }
ul.plain li { margin: 0.28rem 0; }
.mute { color: var(--muted); }
.flag { color: var(--warn); font: 600 13px var(--font-ui); }

/* Sticky navigation bar */
header.sitebar { position: sticky; top: 0; backdrop-filter: blur(8px); }
header.sitebar.fixed { position: fixed; }
div.subbar { position: sticky; top: var(--sn-h); backdrop-filter: blur(8px); }
div.subbar.fixed { position: fixed; top: var(--sn-h); }

/* Scoreboard: Where it stands (five glances and full dataset pages) */
@view-transition { navigation: auto; }
.stands-section { margin: 0 0 2.2rem; }
.sb-legend {
  display: flex;
  flex-direction: column;
  gap: 0.45rem;
  margin: 0.5rem 0 0.9rem;
  font: 12.5px/1.4 var(--font-ui);
  color: var(--fg);
}
.sb-leg-row {
  display: flex;
  flex-wrap: wrap;
  gap: 0.45rem 1rem;
  align-items: center;
}
.sb-ramp-wrap {
  display: inline-flex;
  flex-direction: column;
  gap: 0.18rem;
  min-width: 240px;
  max-width: 440px;
  flex: 1 1 280px;
}
.sb-ramp-top {
  display: flex;
  align-items: center;
  gap: 0.5rem;
}
.sb-ramp {
  display: block;
  flex: 1 1 auto;
  height: 11px;
  border-radius: 2px;
  border: 1px solid var(--sb-notyet-stroke);
  background: linear-gradient(90deg, var(--sb-neg-full) 0%, var(--sb-neg-mid) 25%, var(--sb-neutral) 50%, var(--sb-pos-mid) 75%, var(--sb-pos-full) 100%);
}
.sb-decades {
  display: flex;
  justify-content: space-between;
  font: 10.5px/1.15 var(--font-mono);
  color: var(--muted);
  font-variant-numeric: tabular-nums;
}
.sb-leg-item { display: inline-flex; align-items: center; gap: 0.38rem; white-space: nowrap; }
.sb-swatch {
  display: inline-block;
  width: 12px;
  height: 12px;
  border-radius: 2px;
  border: 1px solid var(--sb-notyet-stroke);
  flex: none;
}
.sb-sw-ring {
  background: var(--sb-pos-mid);
  border: 2px solid var(--sb-ring);
  box-shadow: inset 0 0 0 1px var(--bg);
}
.sb-sw-hatch {
  background: repeating-linear-gradient(-45deg, var(--sb-hatch) 0 2px, var(--sb-neutral) 2px 5px);
  border-color: var(--sb-hatch);
}
.sb-sw-notyet { background: var(--sb-notyet); border-color: var(--sb-notyet-stroke); }

.sb-glances {
  display: grid;
  grid-template-columns: repeat(5, minmax(0, 1fr));
  gap: 0.85rem;
  margin: 0.4rem 0 0.85rem;
}
.sb-glance {
  min-width: 0;
  border: 1px solid var(--line);
  border-radius: 4px;
  background: var(--panel);
  transition: border-color 0.18s ease, transform 0.18s ease;
}
.sb-glance:hover { border-color: var(--acc); transform: translateY(-1px); }
.sb-glance-link {
  display: flex;
  flex-direction: column;
  height: 100%;
  padding: 0.65rem 0.7rem 0.6rem;
  color: var(--fg);
  text-decoration: none;
}
.sb-glance-link:hover { text-decoration: none; }
.sb-glance:has(.sb-glance-more) { display: flex; flex-direction: column; }
.sb-glance:has(.sb-glance-more) > .sb-glance-link { height: auto; flex: 1 1 auto; }
.sb-glance-more {
  margin: 0;
  padding: 0.35rem 0.7rem 0.55rem;
  border-top: 1px dotted var(--line);
  font: 11.5px/1.4 var(--font-ui);
  color: var(--muted);
  overflow-wrap: anywhere;
}
.sb-glance-reg .sb-glance-more { padding: 0.35rem 0 0; margin-top: 0.4rem; }
.sb-glance-head {
  display: flex;
  justify-content: space-between;
  align-items: baseline;
  gap: 0.35rem;
  margin-bottom: 0.12rem;
}
.sb-glance-name { font: 700 0.96rem/1.2 var(--font-head); color: var(--fg); }
.sb-glance-total { font: 12px/1.2 var(--font-ui); color: var(--muted); font-variant-numeric: tabular-nums; }
.sb-glance-scale {
  font: 11px/1.2 var(--font-ui);
  color: var(--muted);
  font-variant-numeric: tabular-nums;
  margin-bottom: 0.28rem;
}
.sb-glance-cv {
  display: block;
  width: 100%;
  height: 104px;
  border: 1px solid var(--line);
  border-radius: 2px;
  background: var(--bg);
}
.sb-bar {
  display: flex;
  height: 6px;
  width: 100%;
  border-radius: 2px;
  overflow: hidden;
  background: var(--sb-notyet);
  margin: 0.48rem 0 0.35rem;
}
.sb-bar span { display: block; height: 100%; }
.sb-bar-compared { background: var(--sb-compared); }
.sb-bar-input {
  background: repeating-linear-gradient(-45deg, var(--sb-hatch) 0 2px, var(--sb-neutral) 2px 4px);
}
.sb-bar-notyet { background: var(--sb-notyet); }
.sb-reg-block { margin: 0 0 1.35rem; }
.sb-reg-block h3, .sb-ds-block h3 { font: 700 1.05rem/1.3 var(--font-head); margin: 0 0 0.55rem; }
.sb-glances-reg { grid-template-columns: repeat(2, minmax(0, 1fr)); }
.sb-glance-reg {
  display: flex;
  flex-direction: column;
  padding: 0.65rem 0.7rem 0.6rem;
}
.sb-glance-top { padding: 0; height: auto; }
.sb-count-link {
  color: inherit;
  text-decoration: none;
  border-bottom: 1px dotted var(--line);
}
.sb-count-link:hover { color: var(--acc); border-bottom-color: var(--acc); text-decoration: none; }
.sb-bar-reg { border: 1px solid var(--sb-notyet-stroke); }
.sb-bar-filled { background: var(--sb-within); }
.sb-bar-part { background: var(--sb-close); }
.sb-bar-open { background: var(--sb-notyet); }
.sb-counts {
  margin: 0;
  font: 11.5px/1.4 var(--font-ui);
  color: var(--muted);
  font-variant-numeric: tabular-nums;
}
.filter-bar {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  justify-content: space-between;
  gap: 0.5rem 0.75rem;
  margin: 0.75rem 0 1rem;
  padding: 0.45rem 0.7rem;
  border: 1px solid var(--acc);
  border-radius: 4px;
  background: var(--panel);
  font: 13px/1.4 var(--font-ui);
}
.filter-bar[hidden] { display: none; }
table.summary-table a.state-filter {
  display: block;
  color: inherit;
  text-decoration: none;
}
table.summary-table a.state-filter:hover { color: var(--acc); text-decoration: underline; }
table.summary-table tr.is-active { background: var(--panel); font-weight: 700; }
table.summary-table tr.is-active a.state-filter { color: var(--acc); }
.sb-counts-main { display: block; color: var(--fg); font-weight: 500; }
.sb-counts-sub { display: block; color: var(--muted); margin-top: 0.12rem; }
.sb-leg-note { font: 11.5px/1.35 var(--font-ui); color: var(--muted); flex-basis: 100%; }
.sb-editions { font: 13.5px/1.5 var(--font-body); color: var(--muted); margin: 0.4rem 0 0; }
.sb-drawer {
  margin: 0.75rem 0;
  padding: 0.75rem 0.85rem;
  border: 1px solid var(--line);
  border-radius: 4px;
  background: var(--panel);
}
.sb-drawer-head {
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: center;
  gap: 0.4rem 0.8rem;
  margin-bottom: 0.45rem;
}
.sb-drawer-head h3 { margin: 0; font: 700 1rem/1.25 var(--font-head); }
.sb-drawer-list {
  display: grid;
  grid-template-columns: repeat(auto-fill, minmax(230px, 1fr));
  gap: 0.35rem 0.55rem;
  max-height: 260px;
  overflow-y: auto;
}
.sb-drawer-btn {
  display: flex;
  justify-content: space-between;
  align-items: center;
  gap: 0.4rem;
  width: 100%;
  text-align: left;
  padding: 0.28rem 0.5rem;
  font: 12px/1.3 var(--font-ui);
  color: var(--fg);
  background: var(--bg);
  border: 1px solid var(--line);
  border-radius: 3px;
  cursor: pointer;
}
.sb-drawer-btn:hover { border-color: var(--acc); }
.sb-nist-h-actions { display: flex; flex-wrap: wrap; gap: 0.5rem; align-items: center; margin: 0.45rem 0; }
.sb-nist-h-cv {
  display: block;
  width: 100%;
  height: auto;
  border: 1px solid var(--line);
  border-radius: 2px;
  background: var(--bg);
  cursor: pointer;
}

.sb-dataset-panel {
  border-top: 1.5px solid var(--rule-heavy);
  border-bottom: 1px solid var(--line);
  padding: 0.9rem 0 1.1rem;
  margin: 1rem 0 1.6rem;
}
.sb-panel-head {
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: baseline;
  gap: 0.5rem 1rem;
  margin-bottom: 0.55rem;
}
.sb-panel-head h2 { margin: 0; font-size: 1.2rem; }
.sb-groups {
  display: flex;
  flex-wrap: wrap;
  gap: 0.35rem;
  margin: 0.55rem 0 0.75rem;
}
.sb-group-btn {
  font: 12px/1.3 var(--font-ui);
  color: var(--fg);
  background: var(--panel);
  border: 1px solid var(--line);
  border-radius: 3px;
  padding: 0.25rem 0.55rem;
  cursor: pointer;
}
.sb-group-btn:hover { border-color: var(--muted); }
.sb-group-btn[aria-pressed="true"] {
  border-color: var(--acc);
  background: var(--surface-hover);
  font-weight: 600;
}
.sb-stage { position: relative; }
.sb-full-cv {
  display: block;
  width: 100%;
  height: auto;
  border: 1px solid var(--line);
  border-radius: 3px;
  background: var(--bg);
  cursor: pointer;
}
.sb-tip {
  margin-top: 0.45rem;
  font: 13px/1.45 var(--font-ui);
  color: var(--muted);
  min-height: 1.5em;
}
.sb-entry-panel {
  margin-top: 0.75rem;
  padding: 0.85rem 1rem;
  border: 1px solid var(--line);
  border-left: 3px solid var(--acc);
  background: var(--panel);
  border-radius: 3px;
}
.sb-entry-panel h3 { margin: 0 0 0.4rem; font-size: 1.05rem; }
.sb-entry-meta {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(11rem, 1fr));
  gap: 0.35rem 1rem;
  margin: 0.45rem 0;
  font: 13px/1.45 var(--font-ui);
  font-variant-numeric: tabular-nums;
}
.sb-entry-meta .lbl {
  display: block;
  font: 600 10.5px/1.2 var(--font-caps);
  text-transform: uppercase;
  letter-spacing: 0.04em;
  color: var(--muted);
}
.sb-table-wrap { margin-top: 0.75rem; }
.sb-table-wrap summary {
  cursor: pointer;
  font: 13px/1.4 var(--font-ui);
  color: var(--link);
}
.sb-sr-table th:first-child, .sb-sr-table td:first-child {
  min-width: 12rem;
  word-break: normal;
  overflow-wrap: break-word;
}
.sb-sr-table td.num, .sb-sr-table th.num { white-space: nowrap; }
.sb-grow-enter {
  animation: sbGrowIn 0.32s cubic-bezier(0.2, 0.7, 0.2, 1) both;
}
@keyframes sbGrowIn {
  from { opacity: 0.35; transform: scale(0.94); }
  to { opacity: 1; transform: scale(1); }
}

@media (max-width: 960px) {
  .sb-glances { grid-template-columns: repeat(3, minmax(0, 1fr)); }
}
@media (max-width: 640px) {
  .site-wrap, main { padding: 0 0.85rem 3.5rem; }
  .wbpage { padding: 0 0.85rem 3.5rem; }
  .hero h1, h1.title { font-size: 1.55rem; }
  .hero .hero-subtitle { font-size: 1.16rem; margin: 0.25rem 0 1.1rem; padding-bottom: 0.7rem; }
  .sb-glances {
    grid-template-columns: none;
    grid-auto-flow: column;
    grid-auto-columns: 42vw;
    overflow-x: auto;
    scroll-snap-type: x proximity;
    padding-bottom: 0.4rem;
    gap: 0.65rem;
  }
  .sb-glance { scroll-snap-align: start; }
  .sb-glances.sb-glances-reg {
    grid-template-columns: minmax(0, 1fr);
    grid-auto-flow: row;
    overflow-x: visible;
    padding-bottom: 0;
  }
  .fd-grid { grid-template-columns: minmax(0, 1fr); }
  .pdg-nums { grid-template-columns: minmax(0, 1fr); }
  .badge { white-space: normal; }
  dl.facts { grid-template-columns: 1fr; gap: 0.15rem; }
  dl.facts dd { overflow-wrap: anywhere; }
  .ov-axis-head, .ov-row {
    grid-template-columns: minmax(0, 1fr) 6.5rem 4.6rem;
    gap: 0.4rem;
    padding-left: 0.2rem;
    padding-right: 0.2rem;
  }
  .devaxis { width: 6.5rem; }
  .ov-val { font-size: 12px; }
  main a, main code, main .mute,
  .site-wrap a, .site-wrap code, .site-wrap .mute,
  .wb a, .wb code, .wb .csl-entry { overflow-wrap: anywhere; }
  .wbmk { white-space: normal; }
}
footer.site-foot, main footer {
  margin-top: 2.5rem;
  padding-top: 0.9rem;
  border-top: 1px solid var(--line);
  font: 13px/1.45 var(--font-ui);
  color: var(--muted);
}

/* Collapsible numbered sections (shared across long pages, papers, and status pages) */
.sec-controls {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0.45rem;
  margin: 0.75rem 0 1.1rem;
  font: 12.5px/1.3 var(--font-ui);
  color: var(--muted);
}
.sec-ctl {
  font: inherit;
  color: var(--fg);
  background: var(--panel);
  border: 1px solid var(--line);
  border-radius: 4px;
  padding: 0.24rem 0.62rem;
  cursor: pointer;
}
.sec-ctl:hover { border-color: var(--acc); color: var(--acc); }
.sec-count { margin-left: 0.25rem; font-variant-numeric: tabular-nums; }
button.sec-toggle {
  appearance: none;
  -webkit-appearance: none;
  background: none;
  border: 0;
  padding: 0;
  margin: 0;
  font: inherit;
  color: inherit;
  letter-spacing: inherit;
  text-transform: inherit;
  line-height: inherit;
  text-align: left;
  display: flex;
  align-items: baseline;
  justify-content: space-between;
  gap: 0.5em;
  width: 100%;
  cursor: pointer;
}
.sec-label { flex: 1 1 auto; min-width: 0; }
button.sec-toggle:hover .sec-chev { color: var(--acc); }
h2.part button.sec-toggle { justify-content: space-between; text-align: center; width: 100%; }
h2.part .sec-label { text-align: center; padding-left: 0.9em; }
button.sec-toggle-runin { width: auto; display: inline-flex; align-items: baseline; gap: 0.28em; font-weight: 700; }
button.sec-toggle-runin .sec-label { flex: 0 1 auto; }
.sec-chev {
  display: inline-block;
  width: 0.9em;
  flex: none;
  margin-left: auto;
  text-align: right;
  font-family: var(--font-ui);
  font-size: 0.72em;
  color: var(--muted);
  transition: transform 0.14s ease;
}
button.sec-toggle-runin .sec-chev { margin-left: 0.15em; text-align: center; }
button.sec-toggle[aria-expanded="false"] .sec-chev { transform: rotate(90deg); }
h2.sec-collapsed, h3.sec-collapsed, h4.sec-collapsed { margin-bottom: 0.35rem; }
.sec-body[hidden], .sec-body-inline[hidden] { display: none; }
@media print {
  .sec-controls, .sec-chev { display: none !important; }
  .sec-body[hidden] { display: block !important; }
  .sec-body-inline[hidden] { display: inline !important; }
}
"""


# The one site menu (14 Dec: "the menu kind of jumps all over the place"): every page of the site carries this bar,
# made by site_nav(), with the same items in the same order, at the top of the page, full width, one fixed height
# (16 Dec: it wraps, two rows if needed, so on a phone every item is seen without scrolling; --sn-h and --sn2-h
# follow the bars' measured heights, set by bar_height_script()). Its colours are its own (--sn-*), following the site's
# theme (data-theme on <html>, else the system's), so it looks the same on pages whose own palettes differ.
# A page's own sub-links go in a line of class "subnav" under the page's title, never in a second bar.
SITE_NAV_HEIGHT_PX = 44
SITE_SUBNAV_HEIGHT_PX = 34
SITE_NAV_CSS = """\
:root {
  --sn-bg: #fdfcfa; --sn-fg: #18181b; --sn-muted: #5c5e66; --sn-line: #e4e2dc; --sn-panel: #f7f5f0; --sn-acc: #1e4b82;
  --sn-link: #1e4b82; --sn-h: %(h)dpx; --sn2-h: %(h2)dpx;
}
/* An anchor jump lands just below the sticky bars, not under them (16 Dec): the measured heights, 0 for a page with
   no second bar (bar_height_script()); scrollIntoView() follows the same padding. */
html { scroll-padding-top: calc(var(--sn-h) + var(--sn2-h) + 8px); }
@media (prefers-color-scheme: dark) {
  :root:not([data-theme="light"]) {
    --sn-bg: #141518; --sn-fg: #e7e7e4; --sn-muted: #989ba3; --sn-line: #2b2d34; --sn-panel: #1b1d22; --sn-acc: #7db0f2;
    --sn-link: #7db0f2;
  }
}
:root[data-theme="dark"] {
  --sn-bg: #141518; --sn-fg: #e7e7e4; --sn-muted: #989ba3; --sn-line: #2b2d34; --sn-panel: #1b1d22; --sn-acc: #7db0f2;
  --sn-link: #7db0f2;
}
header.sitebar {
  box-sizing: border-box;
  display: block;
  position: relative;
  z-index: 40;
  margin: 0;
  padding: 0;
  min-height: %(h)dpx;
  background: var(--sn-bg);
  border-bottom: 1px solid var(--sn-line);
}
header.sitebar.fixed { position: fixed; top: 0; left: 0; right: 0; }
.sitenav {
  box-sizing: border-box;
  max-width: 1152px;   /* px, not rem: some pages set their own root size; = 72rem of the site pages */
  min-height: %(h_in)dpx;
  margin: 0 auto;
  padding: 0 19.2px;
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  align-content: center;
  gap: 0 22px;
  white-space: nowrap;
  font: 13px/1.4 var(--font-ui, -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif);
  letter-spacing: normal;
  text-transform: none;
}
.sitenav a, .sitenav a:visited {
  display: inline;
  flex: none;
  margin: 0;
  padding: 0;
  border: 0;
  color: var(--sn-acc);
  background: none;
  text-decoration: none;
  font: inherit;
}
.sitenav a:hover { text-decoration: underline; }
.sitenav a.home, .sitenav a.home:visited { color: var(--sn-fg); font-weight: 600; margin-right: 5px; }
.sitenav a[aria-current] {
  color: var(--sn-fg);
  text-decoration: underline;
  text-decoration-thickness: 2px;
  text-underline-offset: 5px;
  text-decoration-color: var(--sn-acc);
}
.sitenav a.home[aria-current] { text-decoration: none; }
.sitenav .sn-end { display: inline-flex; flex: none; align-items: center; gap: 0 22px; margin-left: auto; }
.sitenav a.repo { display: inline-flex; align-items: center; gap: 4px; }
.sitenav a.repo .gh-ico { display: inline-block; width: 14px; height: 14px; flex: none; }
.sitenav a.repo .ext-mark { font-size: 0.9em; line-height: 1; }
.sitenav .wbtheme {
  flex: none;
  margin: 0;
  min-width: 5.2em;
  font: 12px/1 var(--font-ui, -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif);
  color: var(--sn-muted);
  background: var(--sn-panel);
  border: 1px solid var(--sn-line);
  border-radius: 6px;
  padding: 4px 9px;
  cursor: pointer;
}
.sitenav .wbtheme:hover { color: var(--sn-fg); border-color: var(--sn-muted); }
.iconlink, .iconlink:visited {
  display: inline-flex;
  align-items: center;
  gap: 0.35em;
  font: 12.5px/1.3 var(--font-ui, -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif);
  color: var(--sn-muted);
  text-decoration: none;
  white-space: nowrap;
}
.iconlink:hover { color: var(--sn-fg); text-decoration: underline; }
.iconlink svg { display: inline-block; width: 14px; height: 14px; flex: none; }
@media (max-width: 640px) {
  .sitenav { gap: 4px 18px; padding: 5px 12px; }
  .sitenav .sn-end { gap: 0 18px; }
  .sitenav a.home { margin-right: 0; }
  .sitenav a.home .home-lbl { display: none; }
  .sitenav .sep { display: none; }
  .sitenav a.repo { display: inline-flex; align-items: center; }
  .sitenav a.repo .gh-ico { display: inline-block; }
  .sitenav a.repo .gh-lbl { display: none; }
  .sitenav .wbtheme { min-width: 0; padding: 4px 7px; }
  .sitenav .wbtheme .wbt { display: none; }
}
@media (max-width: 480px) {
  .sitenav { font-size: 12px; gap: 4px 16px; padding: 5px 8px; }
  .sitenav .sn-end { gap: 0 16px; }
  .sitenav .wbtheme { padding: 3px 6px; }
}
@media print { header.sitebar, div.subbar { display: none; } }
div.subbar {
  box-sizing: border-box;
  display: block;
  position: relative;
  z-index: 39;
  margin: 0;
  padding: 0;
  min-height: %(h2)dpx;
  background: var(--sn-bg);
  border-bottom: 1px solid var(--sn-line);
}
div.subbar.fixed { position: fixed; top: var(--sn-h); left: 0; right: 0; }
.subbar-in {
  box-sizing: border-box;
  max-width: 1152px;
  min-height: %(h2_in)dpx;
  margin: 0 auto;
  padding: 0 19.2px;
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  white-space: nowrap;
}
.subbar p.subnav {
  display: inline-flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0 0.65em;
  margin: 0;
  padding: 0;
  font: 12.5px/1.4 var(--font-ui, -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif);
  letter-spacing: normal;
  text-transform: none;
  color: var(--sn-muted);
  white-space: nowrap;
}
.subbar p.subnav a, .subbar p.subnav a:visited { color: var(--sn-link); text-decoration: none; }
.subbar p.subnav a:hover { text-decoration: underline; }
.subbar p.subnav a[aria-current] { color: var(--sn-fg); font-weight: 600; }
@media (max-width: 640px) {
  .subbar-in { padding: 5px 12px; }
}
@media (max-width: 480px) {
  .subbar-in { padding: 5px 8px; }
  .subbar p.subnav { font-size: 12px; gap: 0 0.55em; }
}
.subnav, .breadcrumb {
  font: 13px/1.5 var(--font-ui, -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif);
  color: var(--sn-muted);
  margin: 0.3rem 0 1.2rem;
}
.subnav a, .subnav a:visited, .breadcrumb a, .breadcrumb a:visited { color: var(--sn-link); text-decoration: none; }
.subnav a:hover, .breadcrumb a:hover { text-decoration: underline; }
.subnav a[aria-current] { color: var(--sn-fg); font-weight: 600; }
.breadcrumb span { color: var(--sn-fg); font-weight: 600; }
.title-row {
  display: flex;
  align-items: baseline;
  justify-content: space-between;
  gap: 0.45rem 1.2rem;
  flex-wrap: wrap;
}
.title-row h1 { margin-bottom: 0.15rem; }
.page-action {
  margin-left: auto;
  font: 13px/1.4 var(--font-ui, -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif);
  color: var(--sn-link);
  white-space: nowrap;
}
a[href^="http"]:not([href^="https://physics.misera.org"]):not([href^="https://modemuser.github.io/physics"]):not(.external)::after {
  content: "\\00a0\\2197";
  font-size: 0.78em;
  opacity: 0.75;
}
.wbmk-T a[href]::after, .wbmk-S a[href]::after { content: none !important; }   /* a [T] or [S] mark is its link: no arrow inside the bracket */
""" % {"h": SITE_NAV_HEIGHT_PX, "h2": SITE_SUBNAV_HEIGHT_PX,
       "h_in": SITE_NAV_HEIGHT_PX - 1, "h2_in": SITE_SUBNAV_HEIGHT_PX - 1}

# Accessibility, on every page that carries the bar (its stylesheet reaches every page: site.css, claims.css, and the
# pages with their own styles through site_nav_style()). tools/test_site_meta.py checks each piece.
#  - the skip link (tools/site_meta.py puts it first in <body>): hidden until it has the keyboard's focus;
#  - a visible focus ring on everything a keyboard can reach;
#  - links inside running text are underlined (colour alone does not tell a link from its sentence);
#  - a reader who asks the system for less motion gets none: CSS animations and transitions stop here, and each
#    canvas page starts paused under the same media query (hypercube, modem, visuals, proofs).
A11Y_CSS = """\
.skip-link {
  position: absolute; left: 8px; top: -60px; z-index: 1000;
  padding: 8px 14px; border-radius: 4px;
  background: var(--sn-bg, #fdfcfa); color: var(--sn-link, #1e4b82);
  border: 2px solid var(--sn-link, #1e4b82);
  font: 600 14px/1.3 -apple-system, BlinkMacSystemFont, "Helvetica Neue", Arial, sans-serif;
  text-decoration: none;
}
.skip-link:focus, .skip-link:focus-visible { top: 8px; }
:focus-visible {
  outline: 2px solid var(--sn-link, #1e4b82);
  outline-offset: 2px;
}
a:focus-visible, button:focus-visible, summary:focus-visible, input:focus-visible, select:focus-visible,
textarea:focus-visible, [tabindex]:focus-visible { outline: 2px solid var(--sn-link, #1e4b82); outline-offset: 2px; }
:where(p, dd, td, blockquote, figcaption, .breadcrumb, .counts-foot, main li:not(.wbtoc li), .site-wrap li, .wbpage li:not(.wbtoc li)):not(.subnav) a:not(.iconlink):not(.home):not(.page-action) {
  text-decoration: underline;
  text-decoration-thickness: 1px;
  text-underline-offset: 0.16em;
}
@media (prefers-reduced-motion: reduce) {
  *, *::before, *::after {
    animation-duration: 0.01ms !important;
    animation-iteration-count: 1 !important;
    transition-duration: 0.01ms !important;
    scroll-behavior: auto !important;
  }
}
"""
SITE_NAV_CSS += A11Y_CSS


def site_css(font_prefix: str = "fonts/") -> str:
    return SITE_NAV_CSS + "\n" + SITE_CSS_BODY.replace("__FONT_PREFIX__", font_prefix)


SITE_CSS = site_css("fonts/")

# The measured data sets in the one order the site shows them: the status overview's tiles (build_scoreboard) and the
# Status menu after Overview, Laws, Observations (the owner, 18 Dec: "the same order").
DATASETS: tuple[str, ...] = ("pdg", "iaea", "nist", "codata", "planck")

# The one table of sections and pages (docs/SITE-NAV.md): bar and section lines are generated from it.
SITE_HOME = ("home", sw("nav.home"), "index.html")
SITE_SECTIONS = (
    ("read", sw("nav.read"), "note.html", (
        ("note", "Note", "note.html"),
        ("letter", "Letter", "letter.html"),
        ("article", "Article", "article.html"),
        ("book", "Book", "book.html"),
        ("questions", "Questions", "questions.html"),
        ("answers", "Answers", "answers.html"),
    )),
    ("method", sw("nav.method"), "method.html", (
        ("method", sw("nav.method"), "method.html"),
        ("ledger", sw("nav.ledger"), "ledger.html"),               # the list the method's section 2 speaks of (18 Dec)
        ("proofs", sw("nav.proofs"), "proofs.html"),
        ("progress", sw("nav.progress"), "progress.html"),
    )),
    ("tools", sw("nav.tools"), "visuals/index.html", (   # Tools opens the visuals (the owner, 18 Dec)
        ("visuals", sw("nav.visuals"), "visuals/index.html"),      # first in the submenu (the owner, 18 Dec)
        ("tables", sw("nav.tables"), "tables/index.html"),
        ("hypercube", sw("nav.hypercube"), "hypercube/index.html"),
        ("feynman", sw("nav.feynman"), "feynman.html"),
        ("dependence", sw("nav.dependence"), "dependence.html"),
    )),
    ("status", sw("nav.status"), "status/index.html", (   # the overview's order (the owner, 18 Dec)
        ("status-index", "Overview", "status/index.html"),
        ("laws", "Laws", "status/laws.html"),
        ("observations", "Observations", "status/observations.html"),
    ) + tuple((ds, sw(f"sb.ds_{ds}_label"), f"status/{ds}.html") for ds in DATASETS)),
    ("claims", sw("nav.claims"), "claims/index.html", ()),
    ("about", sw("nav.about"), "how-it-was-made.html", ()),
)

# The menu's items, in order: (key, label, address from the site's root). Derived from SITE_HOME and SITE_SECTIONS.
SITE_NAV_ITEMS = (SITE_HOME,) + tuple((k, lab, href) for k, lab, href, _pages in SITE_SECTIONS)
SITE_NAV_EXTERNAL = (("repo", "GitHub", REPO_URL),)

# Which menu item a page belongs to, by its address in site/ (first match wins).
_SECTION_RULES = (
    ("claims/", "claims"), ("tables/nist.html", "status"), ("tables/", "tools"), ("status/", "status"),
    ("visuals/", "tools"), ("hypercube/", "tools"), ("sims/", "tools"),
    ("paper/", "read"), ("s/", "read"), ("book/", "read"),
    ("index.html", "home"),
    ("note.html", "read"), ("letter.html", "read"), ("article.html", "read"), ("article-illustrated.html", "read"),
    ("book.html", "read"), ("questions.html", "read"), ("answers.html", "read"),
    ("method.html", "method"), ("ledger.html", "method"), ("how-it-was-made.html", "about"),
    ("progress.html", "method"), ("proofs.html", "method"), ("proofs-old.html", "method"),
    ("one-map.html", "method"), ("crystal.html", "method"), ("crystal-old.html", "method"),
    ("feynman.html", "tools"), ("dependence.html", "tools"),
)


def nav_section_for(rel_path: str) -> str:
    """The menu item a page marks as its own, from its address relative to site/ ('' when none)."""
    rel = rel_path.replace(os.sep, "/").lstrip("./")
    for pat, key in _SECTION_RULES:
        if pat.endswith("/") and rel.startswith(pat):
            return key
        if rel == pat:
            return key
    return ""


def nav_prefix_for(rel_path: str) -> str:
    """'../' once per folder between the page and site/'s root."""
    return "../" * rel_path.replace(os.sep, "/").strip("/").count("/")


def site_nav_style() -> str:
    """The menu's stylesheet, for a page that does not link site.css."""
    return "<style id='sitenav-css'>\n" + SITE_NAV_CSS + "</style>"


def site_version(root: str) -> str:
    vf = os.path.join(root, "paper", "version.tex")
    if os.path.isfile(vf):
        try:
            txt = open(vf, encoding="utf-8").read()
            m = re.search(r"\\paperversion\}\{([^}]*)\}", txt)
            if m and m.group(1).strip():
                return m.group(1).strip()
        except OSError:
            pass
    try:
        out = subprocess.run(
            ["git", "-C", root, "describe", "--tags", "--always"],
            capture_output=True, text=True, check=True,
        ).stdout.strip()
        if out:
            return out
    except Exception:
        pass
    return "draft"


def theme_init_script() -> str:
    return (
        "<script>try { var q = new URLSearchParams(location.search).get('theme'), "
        "raw = q || localStorage.getItem('eu-theme'), low = raw ? raw.toLowerCase() : '', t = null;\n"
        "  if (low.slice(-4) === 'dark') t = 'dark'; else if (low.slice(-5) === 'light') t = 'light';\n"
        "  if (t) { document.documentElement.setAttribute('data-theme', t); "
        "if (!q && raw !== t) localStorage.setItem('eu-theme', t); } } catch (e) {}</script>"
    )


def site_head_scripts() -> str:
    """Shared <head> scripts for every generated page: theme init and cookieless analytics beacon."""
    return theme_init_script() + "\n" + ANALYTICS_HEAD


def section_collapse_script() -> str:
    """Shared client-side outline toggle for numbered headings (and numbered run-ins on note.html).
    All sections default open without JS; print CSS reveals every section; state persists per page in localStorage;
    navigating to any #anchor opens every enclosing collapsed section."""
    sec_words = json.dumps({
        "aria": sw("nav.sec_aria"),
        "col": sw("nav.collapse_all"),
        "exp": sw("nav.expand_all"),
        "cnt1": sw("nav.sections_count_one", count="__N__"),
        "cnt": sw("nav.sections_count", count="__N__"),
    }, separators=(",", ":"))
    return (
        f"<script>(function () {{\n  var W = {sec_words};\n"
        "  function countText(n) {\n"
        "    return (n === 1 ? W.cnt1 : W.cnt).replace('__N__', String(n));\n"
        "  }\n"
        "  var root = document.querySelector('article.wb') || document.querySelector('.site-wrap') || document.querySelector('main');\n"
        "  if (!root || document.querySelector('.hd-sheet') || document.getElementById('om-app')) return;\n"
        "  var STORE_KEY = 'eu-sections:' + location.pathname;\n"
        "  function numChild(el) {\n"
        "    for (var i = 0; i < el.children.length; i++) {\n"
        "      if (el.children[i].classList && el.children[i].classList.contains('num')) return el.children[i];\n"
        "    }\n"
        "    return null;\n"
        "  }\n"
        "  function headingLevel(el) {\n"
        "    if (!el || el.nodeType !== 1) return 99;\n"
        "    var tag = el.tagName;\n"
        "    if (tag === 'H1') return 0;\n"
        "    if (tag === 'H2') return el.classList.contains('part') ? 1 : 2;\n"
        "    if (tag === 'H3') return 3;\n"
        "    if (tag === 'H4') return 4;\n"
        "    return 99;\n"
        "  }\n"
        "  function isStop(el, lvl) {\n"
        "    if (!el || el.nodeType !== 1) return false;\n"
        "    if (el.tagName === 'FOOTER' || el.tagName === 'SCRIPT') return true;\n"
        "    if (el.classList.contains('livecap') || el.classList.contains('counts-foot')) return true;\n"
        "    return headingLevel(el) <= lvl;\n"
        "  }\n"
        "  function isAliasSpan(n) {\n"
        "    return n && n.nodeType === 1 && n.tagName === 'SPAN' && n.getAttribute('aria-hidden') === 'true' && n.id && !n.textContent.trim();\n"
        "  }\n"
        "  var heads = Array.prototype.slice.call(root.querySelectorAll('h2, h3, h4')).filter(function (h) {\n"
        "    if (h.closest('.wbtoc, .sb-entry-panel, .door, header.sitebar')) return false;\n"
        "    return !!numChild(h);\n"
        "  });\n"
        "  var entries = [];\n"
        "  var seq = 0;\n"
        "  function attachToggle(host, bodies, isRunin, keyHint) {\n"
        "    seq += 1;\n"
        "    var bid = 'sec-body-' + seq;\n"
        "    if (bodies[0] && !bodies[0].id) bodies[0].id = bid;\n"
        "    var btn = document.createElement('button');\n"
        "    btn.type = 'button';\n"
        "    btn.className = isRunin ? 'sec-toggle sec-toggle-runin' : 'sec-toggle';\n"
        "    btn.setAttribute('aria-expanded', 'true');\n"
        "    btn.setAttribute('aria-controls', bodies.map(function (b) { return b.id; }).join(' '));\n"
        "    var chev = document.createElement('span');\n"
        "    chev.className = 'sec-chev';\n"
        "    chev.setAttribute('aria-hidden', 'true');\n"
        "    chev.innerHTML = '&#9662;';\n"
        "    var lbl = document.createElement('span');\n"
        "    lbl.className = 'sec-label';\n"
        "    while (host.firstChild) lbl.appendChild(host.firstChild);\n"
        "    btn.appendChild(lbl);\n"
        "    btn.appendChild(chev);\n"
        "    host.appendChild(btn);\n"
        "    var key = keyHint || host.id || ('sec-' + seq);\n"
        "    var rec = { key: key, host: host, btn: btn, bodies: bodies };\n"
        "    bodies.forEach(function (b) { b.__secRec = rec; });\n"
        "    host.__secRec = rec;\n"
        "    entries.push(rec);\n"
        "    btn.addEventListener('click', function () {\n"
        "      setExpanded(rec, btn.getAttribute('aria-expanded') !== 'true', true);\n"
        "    });\n"
        "  }\n"
        "  if (heads.length > 0) {\n"
        "    var byLvl = heads.slice().sort(function (a, b) { return headingLevel(b) - headingLevel(a); });\n"
        "    byLvl.forEach(function (h) {\n"
        "      var lvl = headingLevel(h);\n"
        "      var anchorEl = h.parentNode && h.parentNode.classList && h.parentNode.classList.contains('sb-panel-head') ? h.parentNode : h;\n"
        "      var nodes = [];\n"
        "      var cur = anchorEl.nextSibling;\n"
        "      while (cur) {\n"
        "        if (isStop(cur, lvl)) break;\n"
        "        nodes.push(cur);\n"
        "        cur = cur.nextSibling;\n"
        "      }\n"
        "      while (nodes.length > 0) {\n"
        "        var last = nodes[nodes.length - 1];\n"
        "        if ((last.nodeType === 3 && !last.textContent.trim()) || isAliasSpan(last)) nodes.pop();\n"
        "        else break;\n"
        "      }\n"
        "      var hasContent = nodes.some(function (n) { return n.nodeType === 1 || (n.nodeType === 3 && n.textContent.trim()); });\n"
        "      if (!hasContent) return;\n"
        "      var bodyDiv = document.createElement('div');\n"
        "      bodyDiv.className = 'sec-body';\n"
        "      anchorEl.parentNode.insertBefore(bodyDiv, anchorEl.nextSibling);\n"
        "      nodes.forEach(function (n) { bodyDiv.appendChild(n); });\n"
        "      attachToggle(h, [bodyDiv], false, h.id || (anchorEl !== h && anchorEl.parentNode ? anchorEl.parentNode.id : ''));\n"
        "    });\n"
        "  } else {\n"
        "    var runins = Array.prototype.slice.call(root.querySelectorAll('p > span.runin')).filter(function (sp) {\n"
        "      return !!numChild(sp);\n"
        "    });\n"
        "    if (runins.length === 0) return;\n"
        "    runins.forEach(function (sp) {\n"
        "      var p = sp.parentNode;\n"
        "      var inlineNodes = [];\n"
        "      var n = sp.nextSibling;\n"
        "      while (n) { inlineNodes.push(n); n = n.nextSibling; }\n"
        "      var bodies = [];\n"
        "      if (inlineNodes.length > 0) {\n"
        "        var spanBody = document.createElement('span');\n"
        "        spanBody.className = 'sec-body-inline';\n"
        "        spanBody.id = 'sec-body-in-' + (seq + 1);\n"
        "        inlineNodes.forEach(function (x) { spanBody.appendChild(x); });\n"
        "        p.appendChild(spanBody);\n"
        "        bodies.push(spanBody);\n"
        "      }\n"
        "      var blockNodes = [];\n"
        "      var cur = p.nextSibling;\n"
        "      while (cur) {\n"
        "        if (cur.nodeType === 1) {\n"
        "          if (cur.tagName === 'H1' || cur.tagName === 'FOOTER' || cur.tagName === 'SCRIPT' || cur.classList.contains('livecap')) break;\n"
        "          if (cur.tagName === 'P' && cur.querySelector('span.runin')) break;\n"
        "        }\n"
        "        blockNodes.push(cur);\n"
        "        cur = cur.nextSibling;\n"
        "      }\n"
        "      if (blockNodes.some(function (x) { return x.nodeType === 1 || (x.nodeType === 3 && x.textContent.trim()); })) {\n"
        "        var blk = document.createElement('div');\n"
        "        blk.className = 'sec-body';\n"
        "        blk.id = 'sec-body-blk-' + (seq + 1);\n"
        "        p.parentNode.insertBefore(blk, p.nextSibling);\n"
        "        blockNodes.forEach(function (x) { blk.appendChild(x); });\n"
        "        bodies.push(blk);\n"
        "      }\n"
        "      if (bodies.length > 0) attachToggle(sp, bodies, true, sp.id);\n"
        "    });\n"
        "  }\n"
        "  if (entries.length === 0) return;\n"
        "  function setExpanded(rec, open, save) {\n"
        "    rec.btn.setAttribute('aria-expanded', open ? 'true' : 'false');\n"
        "    rec.host.classList.toggle('sec-collapsed', !open);\n"
        "    rec.bodies.forEach(function (b) { b.hidden = !open; });\n"
        "    if (save) saveState();\n"
        "  }\n"
        "  function saveState() {\n"
        "    try {\n"
        "      var closed = entries.filter(function (r) { return r.btn.getAttribute('aria-expanded') === 'false'; }).map(function (r) { return r.key; });\n"
        "      if (closed.length) localStorage.setItem(STORE_KEY, JSON.stringify(closed));\n"
        "      else localStorage.removeItem(STORE_KEY);\n"
        "    } catch (e) {}\n"
        "  }\n"
        "  function loadState() {\n"
        "    try {\n"
        "      var raw = localStorage.getItem(STORE_KEY);\n"
        "      if (!raw) return;\n"
        "      var closed = JSON.parse(raw);\n"
        "      if (!Array.isArray(closed)) return;\n"
        "      var set = Object.create(null);\n"
        "      closed.forEach(function (k) { set[k] = true; });\n"
        "      entries.forEach(function (r) { if (set[r.key]) setExpanded(r, false, false); });\n"
        "    } catch (e) {}\n"
        "  }\n"
        "  var firstEl = heads.length > 0\n"
        "    ? (entries[0].host.parentNode && entries[0].host.parentNode.classList && entries[0].host.parentNode.classList.contains('sb-panel-head')\n"
        "       ? entries[0].host.parentNode.parentNode : (entries[0].host.parentNode && entries[0].host.parentNode.tagName === 'SECTION' ? entries[0].host.parentNode : entries[0].host))\n"
        "    : entries[0].host.parentNode;\n"
        "  var ctl = document.createElement('div');\n"
        "  ctl.className = 'sec-controls';\n"
        "  ctl.setAttribute('role', 'group');\n"
        "  ctl.setAttribute('aria-label', W.aria);\n"
        "  var btnCol = document.createElement('button');\n"
        "  btnCol.type = 'button'; btnCol.className = 'sec-ctl'; btnCol.dataset.secAction = 'collapse'; btnCol.textContent = W.col;\n"
        "  var btnExp = document.createElement('button');\n"
        "  btnExp.type = 'button'; btnExp.className = 'sec-ctl'; btnExp.dataset.secAction = 'expand'; btnExp.textContent = W.exp;\n"
        "  var cnt = document.createElement('span');\n"
        "  cnt.className = 'sec-count'; cnt.textContent = countText(entries.length);\n"
        "  ctl.appendChild(btnCol); ctl.appendChild(btnExp); ctl.appendChild(cnt);\n"
        "  firstEl.parentNode.insertBefore(ctl, firstEl);\n"
        "  btnCol.addEventListener('click', function () { entries.forEach(function (r) { setExpanded(r, false, false); }); saveState(); });\n"
        "  btnExp.addEventListener('click', function () { entries.forEach(function (r) { setExpanded(r, true, false); }); saveState(); });\n"
        "  function openForTarget(el) {\n"
        "    if (!el) return false;\n"
        "    var changed = false;\n"
        "    if (el.__secRec) { setExpanded(el.__secRec, true, false); changed = true; }\n"
        "    if (isAliasSpan(el) && el.nextElementSibling && el.nextElementSibling.__secRec) {\n"
        "      setExpanded(el.nextElementSibling.__secRec, true, false); changed = true;\n"
        "    }\n"
        "    var cur = el;\n"
        "    while (cur && cur !== root) {\n"
        "      if (cur.__secRec && cur.__secRec.btn.getAttribute('aria-expanded') === 'false') {\n"
        "        setExpanded(cur.__secRec, true, false);\n"
        "        changed = true;\n"
        "      }\n"
        "      cur = cur.parentElement;\n"
        "    }\n"
        "    if (changed) saveState();\n"
        "    return changed;\n"
        "  }\n"
        "  function openForHash(raw) {\n"
        "    if (!raw) return;\n"
        "    var id = raw.charAt(0) === '#' ? raw.slice(1) : raw;\n"
        "    if (!id) return;\n"
        "    var el = document.getElementById(id);\n"
        "    if (!el) { try { el = document.getElementById(decodeURIComponent(id)); } catch (e) {} }\n"
        "    if (el && openForTarget(el)) {\n"
        "      try { el.scrollIntoView(); } catch (e) {}\n"
        "    }\n"
        "  }\n"
        "  loadState();\n"
        "  openForHash(location.hash);\n"
        "  window.addEventListener('hashchange', function () { openForHash(location.hash); });\n"
        "  document.addEventListener('click', function (ev) {\n"
        "    var a = ev.target.closest('a[href^=\"#\"]');\n"
        "    if (a) openForHash(a.getAttribute('href'));\n"
        "  });\n"
        "})();</script>"
    )


def bar_height_script() -> str:
    """The bars wrap on a narrow screen (16 Dec), so their heights vary: keep --sn-h and --sn2-h, which place the
    second bar, every sticky or fixed panel and every anchor jump below the bars, equal to the bars' measured
    heights (--sn2-h 0 on a page with no second bar). It runs after both bars (they open the <body>)."""
    return (
        "<script>(function () { var r = document.documentElement, b = document.querySelector('header.sitebar'),\n"
        "    s = document.querySelector('div.subbar');\n"
        "  if (!b) return;\n"
        "  function fit() {\n"
        "    r.style.setProperty('--sn-h', b.offsetHeight + 'px');\n"
        "    r.style.setProperty('--sn2-h', (s ? s.offsetHeight : 0) + 'px');\n"
        "  }\n"
        "  fit();\n"
        "  if (window.ResizeObserver) { var o = new ResizeObserver(fit); o.observe(b); if (s) o.observe(s); }\n"
        "  else window.addEventListener('resize', fit);\n"
        "})();</script>\n"
    )


def anchor_landing_script() -> str:
    """A jump to an anchor ends with the target just below the bars (16 Dec). The browser aims a jump once, at its
    start; on a long page a smooth scroll lays out what it passes, late scripts and fonts move the text, and the jump
    lands short or long. So for a few seconds after a jump (a load with a fragment, a hash change, a click on an
    in-page link), each time the scrolling stops the target is put back at the top of the window, under the
    scroll-padding (html's scroll-padding-top). A wheel, a touch or a key of the reader's own ends it at once.
    Since 19 Dec it also lays out the target's own section first (a section off screen is skipped by the browser,
    content-visibility, and some browsers then give the target no place to measure) and tries again every quarter
    second while the jump is fresh, since a jump from another page may end with no scroll event at all."""
    return (
        "<script>(function () { var r = document.documentElement, want = '', until = 0, tick = 0;\n"
        "  function aim(h) { h = (h || '').charAt(0) === '#' ? h.slice(1) : ''; if (!h) return;\n"
        "    try { h = decodeURIComponent(h); } catch (e) {} want = h; until = Date.now() + 4000;\n"
        "    clearInterval(tick); tick = setInterval(land, 250); }\n"
        "  function land() { if (!want || Date.now() > until) { want = ''; clearInterval(tick); return; }\n"
        "    var el = document.getElementById(want); if (!el) return;\n"
        "    var sec = el.closest && el.closest('section.wbsec');   // a section off screen is not laid out: lay the target's out\n"
        "    if (sec && sec.style.contentVisibility !== 'visible') sec.style.contentVisibility = 'visible';\n"
        "    if (!el.getClientRects().length) return;\n"
        "    var pad = parseFloat(getComputedStyle(r).scrollPaddingTop) || 0, top = el.getBoundingClientRect().top;\n"
        "    if (Math.abs(top - pad) > 2) el.scrollIntoView({ block: 'start', behavior: 'instant' }); }\n"
        "  function quit() { want = ''; clearInterval(tick); }\n"
        "  aim(location.hash);\n"
        "  window.addEventListener('hashchange', function () { aim(location.hash); });\n"
        "  document.addEventListener('click', function (ev) { var a = ev.target.closest && ev.target.closest('a[href^=\"#\"]');\n"
        "    if (a) aim(a.getAttribute('href')); }, true);\n"
        "  ['wheel', 'touchstart', 'keydown', 'mousedown'].forEach(function (t) { window.addEventListener(t, quit, { passive: true }); });\n"
        "  var tm = 0; function settle() { clearTimeout(tm); tm = setTimeout(land, 150); }\n"
        "  window.addEventListener('onscrollend' in window ? 'scrollend' : 'scroll', settle, { passive: true });\n"
        "  window.addEventListener('load', function () { if (want) { until = Date.now() + 4000; settle(); } });\n"
        "  if (document.fonts && document.fonts.ready) document.fonts.ready.then(settle);\n"
        "})();</script>\n"
    )


def theme_toggle_script() -> str:
    """The menu's light/dark toggle button: switches between 'light' and 'dark' in Theme B, persists in
    localStorage ('eu-theme'), and dispatches an 'eu-theme' event on document for custom-canvas pages.
    Also appends the shared section-collapse script so every generated page shares one implementation."""
    return (
        "<script>(function () { var b = document.getElementById('wbtheme'), r = document.documentElement;\n"
        "  if (!b) return;\n"
        "  function now() {\n"
        "    var t = (r.getAttribute('data-theme') || '').toLowerCase();\n"
        "    if (t.slice(-4) === 'dark') return 'dark';\n"
        "    if (t.slice(-5) === 'light') return 'light';\n"
        "    return matchMedia('(prefers-color-scheme: dark)').matches ? 'dark' : 'light';\n"
        "  }\n"
        "  function say() {\n"
        "    var isDark = now() === 'dark';\n"
        "    b.innerHTML = (isDark ? '\\u263E' : '\\u2600') + '<span class=\"wbt\"> ' + (isDark ? 'Dark' : 'Light') + '</span>';\n"
        "  }\n"
        "  b.onclick = function () {\n"
        "    var t = now() === 'dark' ? 'light' : 'dark';\n"
        "    r.setAttribute('data-theme', t); try { localStorage.setItem('eu-theme', t); } catch (e) {} say();\n"
        "    try { document.dispatchEvent(new CustomEvent('eu-theme', { detail: t })); } catch (e) {} };\n"
        "  say(); })();</script>\n"
        + bar_height_script()
        + anchor_landing_script()
        + section_collapse_script()
    )


GH_ICON_SVG = (
    "<svg class='gh-ico' viewBox='0 0 16 16' width='14' height='14' aria-hidden='true' fill='currentColor'>"
    "<path d='M8 0C3.58 0 0 3.58 0 8c0 3.54 2.29 6.53 5.47 7.59.4.07.55-.17.55-.38 "
    "0-.19-.01-.82-.01-1.49-2.01.37-2.53-.49-2.69-.94-.09-.23-.48-.94-.82-1.13-.28-.15-.68-.52-.01-.53"
    ".63-.01 1.08.58 1.23.82.72 1.21 1.87.87 2.33.66.07-.52.28-.87.51-1.07-1.78-.2-3.64-.89-3.64-3.95 "
    "0-.87.31-1.59.82-2.15-.08-.2-.36-1.02.08-2.12 0 0 .67-.21 2.2.82.64-.18 1.32-.27 2-.27.68 0 "
    "1.36.09 2 .27 1.53-1.04 2.2-.82 2.2-.82.44 1.1.16 1.92.08 2.12.51.56.82 1.27.82 2.15 0 3.07-1.87 "
    "3.75-3.65 3.95.29.25.54.73.54 1.48 0 1.07-.01 1.93-.01 2.2 0 .21.15.46.55.38A8.013 8.013 0 0 0 "
    "16 8c0-4.42-3.58-8-8-8Z'/></svg>"
)


def site_nav(active: str = "", prefix: str = "") -> str:
    """The one site menu: a full-width bar with SITE_NAV_ITEMS in their order, the item of the page's section marked
    with aria-current (still a link), GitHub, and the theme button. prefix is '../' once per folder below site/."""
    parts = []
    for key, label, href in SITE_NAV_ITEMS:
        cls = " class='home'" if key == "home" else ""
        cur = " aria-current='page'" if key == active else ""
        if key == "home":
            text = f"&#8962;<span class='home-lbl'> {html.escape(label)}</span>"
        else:
            text = html.escape(label)
        aria = " aria-label='Home'" if key == "home" else ""
        parts.append(f"<a{cls} href='{html.escape(prefix + href)}'{cur}{aria}>{text}</a>")
    end = []   # GitHub and the theme button: one pair at the right, wrapping together on a phone
    for _key, label, href in SITE_NAV_EXTERNAL:
        end.append(
            f"<a class='repo external iconlink' rel='noopener' href='{html.escape(href)}' "
            f"aria-label='{html.escape(label)} (external)' title='{html.escape(label)} (external)'>"
            f"{GH_ICON_SVG}<span class='gh-lbl'>{html.escape(label)}</span>"
            f"<span class='ext-mark' aria-hidden='true'> &#8599;</span></a>"
        )
    theme_aria = sw_html("nav.theme_aria")
    end.append(
        "<button class='wbtheme' id='wbtheme' type='button' "
        f"aria-label='{theme_aria}' "
        f"title='{theme_aria}'></button>"
    )
    parts.append("<span class='sn-end'>" + "".join(end) + "</span>")
    return ("<header class='sitebar'><nav class='sitenav' aria-label='Site'>" + "".join(parts) + "</nav></header>")


def section_by_key(key: str):
    """Return the SITE_SECTIONS row for key, or None."""
    for sec in SITE_SECTIONS:
        if sec[0] == key:
            return sec
    return None


def section_page_for(rel_path: str) -> tuple[str, str] | None:
    """Return (section_key, page_key) if rel_path is listed in SITE_SECTIONS, else None."""
    rel = rel_path.replace(os.sep, "/").lstrip("./")
    for sec_key, _sec_label, _idx_href, pages in SITE_SECTIONS:
        for page_key, _page_label, href in pages:
            if "#" in href:
                continue
            if rel == href:
                return sec_key, page_key
    return None


def section_line(section_key: str, current_key: str = "", prefix: str = "", fixed: bool = False) -> str:
    """Level 2 navigation: uniform second bar directly under the top bar on every page of a section."""
    sec = section_by_key(section_key)
    if not sec or not sec[3]:
        return ""
    links = []
    for page_key, label, href in sec[3]:
        cur = " aria-current='page'" if page_key == current_key else ""
        links.append(f"<a href='{html.escape(prefix + href)}'{cur}>{html.escape(label)}</a>")
    cls = "subbar fixed" if fixed else "subbar"
    return f"<div class='{cls}'><div class='subbar-in'><p class='subnav'>" + " · ".join(links) + "</p></div></div>"


def breadcrumb(trail: list[tuple[str, str]], current: str) -> str:
    """Breadcrumb for item pages: Section › [Index ›] This page, every part except the last a link."""
    parts = [f"<a href='{html.escape(href)}'>{html.escape(label)}</a>" for label, href in trail]
    parts.append(f"<span>{html.escape(current)}</span>")
    return "<p class='breadcrumb' aria-label='Breadcrumb'>" + " &#8250; ".join(parts) + "</p>"


def subnav(links: list[tuple[str, str]], current: str = "") -> str:
    """A page's own sub-links, as one secondary line (under the page's title): [(label, href)], the current one marked."""
    out = []
    for label, href in links:
        cur = " aria-current='page'" if label == current else ""
        out.append(f"<a href='{html.escape(href)}'{cur}>{html.escape(label)}</a>")
    return "<p class='subnav'>" + " · ".join(out) + "</p>"


def insert_site_nav(raw: str, active: str, prefix: str, fixed: bool = False, extra_css: str = "", subbar: str = "") -> str:
    """Put the site's menu into a page made elsewhere (self-contained, its own styles): the theme script and the menu's
    stylesheet into <head>, the menu (plus optional second bar) right after <body>, the theme button's script before </body>."""
    head = site_head_scripts() + "\n" + site_nav_style() + ("\n<style>" + extra_css + "</style>" if extra_css else "")
    if "</head>" in raw:
        raw = raw.replace("</head>", head + "\n</head>", 1)
    elif "<body" in raw:
        k = raw.index("<body")
        raw = raw[:k] + head + "\n" + raw[k:]
    else:
        raw = head + "\n" + raw
    nav = site_nav(active=active, prefix=prefix)
    if fixed:
        nav = nav.replace("<header class='sitebar'>", "<header class='sitebar fixed'>", 1)
        if subbar:
            subbar = subbar.replace("<div class='subbar'>", "<div class='subbar fixed'>", 1)
    bar_block = nav + ("\n" + subbar if subbar else "")
    m = re.search(r"<body[^>]*>", raw)
    if m:
        raw = raw[:m.end()] + "\n" + bar_block + raw[m.end():]
    else:
        raw = raw.replace("</style>", "</style>\n<body>\n" + bar_block, 1) if "</style>" in raw else bar_block + raw
    if "</body>" in raw:
        raw = raw.replace("</body>", theme_toggle_script() + "\n</body>", 1)
    else:
        raw = raw + "\n" + theme_toggle_script() + "\n"
    return raw


def redirect_stub_html(target_rel: str, canonical_url: str, title: str, label: str) -> str:
    """Minimal redirect page preserving #anchor when present."""
    t_esc = html.escape(target_rel, quote=True)
    c_esc = html.escape(canonical_url, quote=True)
    # Split off any default fragment on target_rel so window.location.hash overrides if given
    if "#" in target_rel:
        base, frag = target_rel.split("#", 1)
        js_target = f"{json.dumps(base)} + (location.hash || {json.dumps('#' + frag)})"
    else:
        js_target = f"{json.dumps(target_rel)} + (location.hash || '')"
    return (
        "<!DOCTYPE html>\n"
        "<html lang='en'>\n"
        "<head>\n"
        "<meta charset='utf-8'>\n"
        f"<title>{html.escape(title)}</title>\n"
        f"<link rel='canonical' href='{c_esc}'>\n"
        f"<meta http-equiv='refresh' content='0; url={t_esc}'>\n"
        f"<script>location.replace({js_target});</script>\n"
        "</head>\n"
        "<body>\n"
        f"<p>{sw_html('nav.redirect_moved')} <a href='{t_esc}'>{html.escape(label)}</a>.</p>\n"
        "</body>\n"
        "</html>\n"
    )


def site_wrap_css() -> str:
    """The site's one content container (.site-wrap: its width, centring and margins), for a self-contained page that
    does not link site.css; taken from SITE_CSS_BODY, so the two never differ."""
    m = re.search(r"\.site-wrap, main \{([^}]*)\}", SITE_CSS_BODY)
    assert m, "SITE_CSS_BODY has no .site-wrap rule"
    return ".site-wrap {" + m.group(1) + "}"
