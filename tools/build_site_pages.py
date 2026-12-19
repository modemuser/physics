#!/usr/bin/env python3
"""Generate site/site.css, the five-door front page site/index.html,
section redirect stubs under site/s/<key>.html, registry/redirects.json stubs,
and site/paper/index.html fallback.
"""
from __future__ import annotations

import argparse
import ast
import collections
import glob
import html
import json
import os
import posixpath
import re
import subprocess
import sys

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))
from book_pages import book_href  # noqa: E402  (the book is a page per chapter: links go to the page holding the anchor)

import build_scoreboard  # noqa: E402
from physics import config  # noqa: E402
from site_words import sw, sw_html  # noqa: E402
from site_common import (  # noqa: E402
    MATHJAX_HEAD,
    REPO_URL,
    SITE_BASE_URL,
    SITE_CSS,
    SITE_SUBTITLE,
    SITE_TITLE,
    breadcrumb,
    insert_site_nav,
    nav_prefix_for,
    nav_section_for,
    redirect_stub_html,
    section_line,
    site_head_scripts,
    site_nav,
    site_version,
    mark_sources,
    mark_tests,
    words_of_test,
    tex_text,
    theme_toggle_script,
)

_PUBLIC_DROP_CI_RE = re.compile(
    r"\b(?:gates?|a\s+reading,\s*not\s+proven|not\s+shown|looks\s+like|not\s+derived)\b",
    re.I,
)
_PUBLIC_DROP_CS_RE = re.compile(r"\bNOR\b")
_PUBLIC_TOWER_RE = re.compile(r"\btower\b", re.I)
_PUBLIC_SPINE_RE = re.compile(r"\bspines?\b", re.I)
_PUBLIC_ROPE_RE = re.compile(r"\bropes?\b", re.I)
_PUBLIC_PROVEN_RE = re.compile(r"\bproven\s+(?:whole\s+)?in\s+Lean\b(?!\s*4\b)", re.I)
_PUBLIC_EST_RES_RE = re.compile(r"\bestablished\s+results?\b", re.I)


def _map_tower(m: re.Match[str]) -> str:
    w = m.group(0)
    if w.isupper():
        return "SERIES"
    return "Series" if w[0].isupper() else "series"


def _map_spine(m: re.Match[str]) -> str:
    w = m.group(0)
    pl = "s" if w.lower().endswith("s") else ""
    if w.isupper():
        return "BOOK" + ("S" if pl else "")
    return ("Book" if w[0].isupper() else "book") + pl


def _map_rope(m: re.Match[str]) -> str:
    w = m.group(0)
    pl = w.lower().endswith("s")
    if w.isupper():
        return "LINES OF WORK" if pl else "LINE OF WORK"
    if w[0].isupper():
        return "Lines of work" if pl else "Line of work"
    return "lines of work" if pl else "line of work"


def _map_proven(m: re.Match[str]) -> str:
    w = m.group(0)
    if w.isupper():
        return "PROVEN"
    return "Proven" if w[0].isupper() else "proven"


def _map_est_res(m: re.Match[str]) -> str:
    w = m.group(0)
    pl = "s" if w.lower().endswith("s") else ""
    if w.isupper():
        return "OBSERVATION" + ("S" if pl else "")
    return ("Observation" if w[0].isupper() else "observation") + pl


def _public_words(text: str) -> str:
    """Drop sentences with banned phrases and map tower->series, spine->book, rope->line of work, plus public state words."""
    if not text:
        return ""
    parts = re.split(r"(?<=[.!?])\s+", " ".join(str(text).split()))
    kept = []
    for s in parts:
        if not s:
            continue
        if _PUBLIC_DROP_CI_RE.search(s) or _PUBLIC_DROP_CS_RE.search(s):
            continue
        s = _PUBLIC_TOWER_RE.sub(_map_tower, s)
        s = _PUBLIC_SPINE_RE.sub(_map_spine, s)
        s = _PUBLIC_ROPE_RE.sub(_map_rope, s)
        s = _PUBLIC_PROVEN_RE.sub(_map_proven, s)
        s = _PUBLIC_EST_RES_RE.sub(_map_est_res, s)
        kept.append(s)
    return " ".join(kept)


def _first_sentence(text: str, max_len: int = 220) -> str:
    cleaned = _public_words(text)
    if not cleaned:
        return ""
    sent = re.split(r"(?<=[.!?])\s+", cleaned, maxsplit=1)[0].strip()
    if len(sent) > max_len:
        sent = sent[: max_len - 4].rsplit(" ", 1)[0] + " ..."
    return sent


def _module_docstring_sentence(root: str, rel_path: str) -> str:
    full = os.path.join(root, rel_path)
    if not os.path.isfile(full):
        return ""
    try:
        tree = ast.parse(open(full, encoding="utf-8").read())
        doc = ast.get_docstring(tree) or ""
    except (OSError, SyntaxError):
        return ""
    return _first_sentence(doc)


def _lab_notes_sentence(root: str, rel_path: str) -> str:
    full = os.path.join(root, rel_path)
    if not os.path.isfile(full):
        return ""
    for line in open(full, encoding="utf-8", errors="replace"):
        s = line.strip()
        if not s or s.startswith("#") or s.startswith("```"):
            continue
        sent = _first_sentence(s)
        if sent:
            return sent
    return ""


def _resolve_physics_module(root: str, mod_parts: list[str]) -> str | None:
    if not mod_parts or mod_parts[0] != "physics":
        return None
    sub = os.path.join(root, "src", "python", *mod_parts)
    if os.path.isfile(sub + ".py"):
        return os.path.relpath(sub + ".py", root).replace(os.sep, "/")
    if os.path.isfile(os.path.join(sub, "__init__.py")):
        return os.path.relpath(os.path.join(sub, "__init__.py"), root).replace(os.sep, "/")
    return None


def _parse_test_docstring(doc: str) -> tuple[str, str]:
    """Return (first Tested/body sentence, first Statement sentence) from a test docstring."""
    if not doc:
        return "", ""
    tested_txt = ""
    stmt_txt = ""
    if "Tested:" in doc:
        tail = doc.split("Tested:", 1)[1]
        for stop in ("NOT tested:", "Source:", "Statement:"):
            if stop in tail:
                tail = tail.split(stop, 1)[0]
        tested_txt = _first_sentence(tail)
    if "Statement:" in doc:
        tail = doc.split("Statement:", 1)[1]
        for stop in ("Tested:", "NOT tested:", "Source:"):
            if stop in tail:
                tail = tail.split(stop, 1)[0]
        stmt_txt = _first_sentence(tail)
    if not tested_txt:
        lines = [ln.strip() for ln in doc.splitlines() if ln.strip()]
        # Skip single metadata/header lines like "CRY-010 ... [whole]" or "proved in Lean: ..." or "Source: ..."
        body_lines = [
            ln for ln in lines
            if not re.match(r"^(?:CRY-\d+|H-\d+|proved in Lean:|Source:)", ln)
        ]
        tested_txt = _first_sentence(" ".join(body_lines))
    return tested_txt, stmt_txt


def _index_tests(root: str) -> tuple[dict[str, dict], dict[str, dict]]:
    """Index test functions by 'subpath/test_file.py::fn' and by 'CRY-nnn' / 'H-nnn'."""
    tests_root = os.path.join(root, "src", "python", "physics", "tests")
    by_spec: dict[str, dict] = {}
    by_id: dict[str, dict] = {}

    for dp, dns, fns in os.walk(tests_root):
        dns.sort()
        for fn in sorted(fns):
            if not (fn.startswith("test_") and fn.endswith(".py")):
                continue
            full = os.path.join(dp, fn)
            rel_repo = os.path.relpath(full, root).replace(os.sep, "/")
            rel_tests = os.path.relpath(full, tests_root).replace(os.sep, "/")
            try:
                tree = ast.parse(open(full, encoding="utf-8").read())
            except (OSError, SyntaxError):
                continue

            alias_to_mod: dict[str, str] = {}
            default_mod: str | None = None
            for node in tree.body:
                if isinstance(node, ast.ImportFrom) and node.module and node.module.startswith("physics"):
                    base_parts = node.module.split(".")
                    if "tests" in base_parts:
                        continue
                    for al in node.names:
                        asname = al.asname or al.name
                        cand = _resolve_physics_module(root, base_parts + [al.name]) or _resolve_physics_module(root, base_parts)
                        if cand:
                            alias_to_mod[asname] = cand
                            if default_mod is None:
                                default_mod = cand
                elif isinstance(node, ast.Import):
                    for al in node.names:
                        if al.name.startswith("physics") and ".tests" not in al.name:
                            asname = al.asname or al.name.split(".")[-1]
                            cand = _resolve_physics_module(root, al.name.split("."))
                            if cand:
                                alias_to_mod[asname] = cand
                                if default_mod is None:
                                    default_mod = cand

            for node in tree.body:
                if not isinstance(node, ast.FunctionDef) or not node.name.startswith("test_"):
                    continue
                used_mods: list[str] = []
                for sub in ast.walk(node):
                    if isinstance(sub, ast.Attribute) and isinstance(sub.value, ast.Name):
                        mod_path = alias_to_mod.get(sub.value.id)
                        if mod_path and mod_path not in used_mods:
                            used_mods.append(mod_path)
                    elif isinstance(sub, ast.Name) and sub.id in alias_to_mod:
                        mod_path = alias_to_mod[sub.id]
                        if mod_path not in used_mods:
                            used_mods.append(mod_path)
                primary_mod = used_mods[0] if used_mods else (default_mod or rel_repo)
                doc = ast.get_docstring(node) or ""
                tested_sent, stmt_sent = _parse_test_docstring(doc)
                entry = {
                    "rel_repo": rel_repo,
                    "rel_tests": rel_tests,
                    "name": node.name,
                    "lineno": node.lineno,
                    "module": primary_mod,
                    "doc": tested_sent or stmt_sent or _module_docstring_sentence(root, primary_mod),
                }
                by_spec[f"{rel_tests}::{node.name}"] = entry
                m = re.match(r"test_(H|CRY)_?(\d+)", node.name)
                if m:
                    rid = f"{m.group(1)}-{m.group(2)}"
                    by_id.setdefault(rid, entry)

    return by_spec, by_id


def load_registry_counts(root: str) -> dict[str, int]:
    latest: dict[str, dict] = {}
    for fp in sorted(glob.glob(os.path.join(root, "registry", "results", "*.jsonl"))):
        with open(fp, encoding="utf-8") as f:
            for line in f:
                if not line.strip():
                    continue
                try:
                    r = json.loads(line)
                except ValueError:
                    continue
                latest[r["id"]] = r
    st = collections.Counter(r.get("status") for r in latest.values())
    open_by_kind = collections.Counter(r.get("kind") for r in latest.values() if r.get("status") == "open")
    headlines = json.load(open(os.path.join(root, "registry", "headlines.json"), encoding="utf-8"))
    est = json.load(open(os.path.join(root, "registry", "established.json"), encoding="utf-8"))
    est_st = collections.Counter(d.get("state") for d in est)
    putin_count = sum(1 for s in config.SETTINGS.values() if s.kind == "put in")
    open_debts = open_by_kind["debt"]
    open_questions = open_by_kind["question"]
    open_leads = open_by_kind["lead"]
    open_other = st["open"] - (open_debts + open_questions + open_leads)
    return {
        "total": len(latest),
        "proven": st["proven"],
        "computed": st["computed"],
        "putin": putin_count,
        "open": st["open"],
        "open_debts": open_debts,
        "open_questions": open_questions,
        "open_leads": open_leads,
        "open_other": open_other,
        "sections": len(headlines),
        "established": len(est),
        "est_filled": est_st["filled"] + est_st["escaped"],      # reached, as Status counts it
        "est_part": est_st["part"],
    }


def render_shell(title: str, active: str, body: str, prefix: str = "", narrow: bool = False, mathjax: bool = False, subbar: str = "") -> str:
    cls = "site-wrap site-narrow" if narrow else "site-wrap"
    mj = MATHJAX_HEAD if mathjax else ""
    sb = f"{subbar}\n" if subbar else ""
    return (
        "<!DOCTYPE html>\n"
        "<html lang='en'>\n"
        "<head>\n"
        "<meta charset='utf-8'>\n"
        "<meta name='viewport' content='width=device-width, initial-scale=1'>\n"
        f"<title>{html.escape(title)}</title>\n"
        f"{site_head_scripts()}\n"
        f"<link rel='stylesheet' href='{prefix}site.css'>\n"
        f"{mj}"
        "</head>\n"
        "<body>\n"
        f"{site_nav(active=active, prefix=prefix)}\n"
        f"{sb}"
        f"<div class='{cls}'>\n"
        f"{body}\n"
        f"<footer class='site-foot'>{sw_html('nav.footer_gen')} · "
        f"<a href='{REPO_URL}'>{sw_html('nav.footer_repo')}</a></footer>\n"
        "</div>\n"
        f"{theme_toggle_script()}\n"
        "</body>\n"
        "</html>\n"
    )


def _tex_prose_to_html(tex: str) -> str:
    """Convert inline TeX ($...$, \\emph{...}, and the text marks site_common.tex_text knows) to HTML with \\(...\\)
    for MathJax."""
    txt = " ".join(tex.split())
    txt = re.sub(r"\\emph\{([^{}]*)\}", r"<em>\1</em>", txt)
    out: list[str] = []
    pos = 0
    for m in re.finditer(r"(?<!\\)\$([^$]+?)(?<!\\)\$", txt):
        if m.start() > pos:
            out.append(html.escape(tex_text(txt[pos:m.start()])))
        inner = m.group(1)
        out.append(f"\\({html.escape(inner)}\\)")
        pos = m.end()
    if pos < len(txt):
        out.append(html.escape(tex_text(txt[pos:])))
    return "".join(out).replace("&lt;em&gt;", "<em>").replace("&lt;/em&gt;", "</em>")


# The home page's abstract: each promise a link to the page that keeps it. The words are paper/abstract.tex's; only
# the first standing of each phrase is linked; the table is the abstract's own '% link:' lines (tools/test_site_data.py
# holds the phrases and the pages).
def home_abstract_links(root: str) -> tuple[tuple[str, str], ...]:
    return home_links(root, "abstract.tex")


def home_links(root: str, name: str) -> tuple[tuple[str, str], ...]:
    """The '% link: phrase | page' lines of paper/<name>, in order."""
    raw = open(os.path.join(root, "paper", name), encoding="utf-8").read()
    return tuple((m.group(1).strip(), m.group(2).strip())
                 for m in re.finditer(r"^%\s*link:\s*(.*?)\s*\|\s*(\S+)\s*$", raw, re.M))


def _home_abstract_html(root: str, name: str = "abstract.tex") -> str:
    out = _note_opening_html(root, name)
    for phrase, href in home_links(root, name):
        shown = html.escape(phrase)
        hits = [m.start() for m in re.finditer(re.escape(shown), out)]
        # a phrase inside a link already made (a shorter one within a longer) is not linked again
        free = [i for i in hits if out.rfind("<a ", 0, i) <= out.rfind("</a>", 0, i)]
        if not free:
            raise ValueError(f"paper/{name} no longer says '{phrase}' (its link line)")
        i = free[0]
        out = out[:i] + f"<a class='lead-link' href='{href}'>{shown}</a>" + out[i + len(shown):]
    return out


def _summary_html(root: str) -> str:
    """Read paper/summary.tex (the abstract's long form), drop % comment lines, and render paragraphs to HTML."""
    return _note_opening_html(root, "summary.tex")


def _note_opening_html(root: str, name: str = "abstract.tex") -> str:
    """Read paper/abstract.tex (the one abstract), drop % comment lines, and render paragraphs to HTML."""
    abs_path = os.path.join(root, "paper", name)
    if not os.path.isfile(abs_path):
        return ""
    raw = open(abs_path, encoding="utf-8").read()
    lines = [ln for ln in raw.splitlines() if not ln.lstrip().startswith("%")]
    paras = [p.strip() for p in re.split(r"\n\s*\n", "\n".join(lines).strip()) if p.strip()]
    return "".join(f"<p>{_tex_prose_to_html(p)}</p>" for p in paras)


def _extract_docstring_equation(root: str, rel_path: str, prefix: str) -> str:
    full = os.path.join(root, rel_path)
    if not os.path.isfile(full):
        return ""
    try:
        doc = ast.get_docstring(ast.parse(open(full, encoding="utf-8").read())) or ""
    except (OSError, SyntaxError):
        return ""
    for line in doc.splitlines():
        s = line.strip()
        if s.startswith(prefix):
            return s.split("  ", 1)[0].strip()
    return ""


def _fmt_num(val: float, sig: int = 5) -> str:
    return "0" if val == 0 else f"{val:.{sig}g}"


def _find_symbol_line(root: str, rel_path: str, pattern: str) -> int:
    full = os.path.join(root, rel_path)
    if os.path.isfile(full):
        rx = re.compile(pattern)
        for idx, line in enumerate(open(full, encoding="utf-8", errors="replace"), 1):
            if rx.search(line):
                return idx
    return 1


def _make_card(
    *,
    cid: str,
    group: str,
    claim_text: str,
    formula_latex: str,
    metric_text: str,
    badge: str,
    badge_cls: str,
    proof_url: str,
    proof_label: str,
    words_href: str,
    words_label: str,
    code_url: str,
    code_label: str,
    code_doc: str,
    is_miss: bool = False,
) -> dict:
    return {
        "id": cid,
        "group": group,
        "claim": _public_words(claim_text),
        "formula_latex": formula_latex,
        "metric_text": _public_words(metric_text),
        "badge": _public_words(badge),
        "badge_cls": badge_cls,
        "proof_url": proof_url,
        "proof_label": proof_label,
        "words_href": words_href,
        "words_label": _public_words(words_label),
        "code_url": code_url,
        "code_label": code_label,
        "code_doc": _public_words(code_doc),
        "is_miss": is_miss,
    }


def _load_status_json_or_build(root: str, site_dir: str, name: str) -> dict:
    p = os.path.join(site_dir, "status", f"{name}.json")
    if os.path.isfile(p):
        return json.load(open(p, encoding="utf-8"))
    import build_status  # noqa: E402
    if name == "iaea":
        return build_status.build_iaea_data()
    if name == "nist":
        return build_status.build_nist_data(root, include_hf=False)
    return build_status.build_pdg_data(root)


def _extract_formula_from_text(text: str) -> str:
    if not text:
        return ""
    m = re.search(r"\$([^$]+)\$", text)
    if m:
        return m.group(1).strip()
    return ""


def build_homepage_data(root: str, site_dir: str) -> dict:
    """Build every card and section on the homepage directly from registry, JSON data, tests, and Lean."""
    import claim as claim_mod  # noqa: E402

    reg = claim_mod.Registry(root, claim_mod.LEAN_DIRS, None)
    tests_by_spec, tests_by_id = _index_tests(root)

    headlines = json.load(open(os.path.join(root, "registry", "headlines.json"), encoding="utf-8"))
    hl_by_key = {h["key"]: h for h in headlines if h.get("key")}
    est_list = json.load(open(os.path.join(root, "registry", "established.json"), encoding="utf-8"))

    crystal_recs: dict[str, dict] = {}
    crystal_path = os.path.join(root, "registry", "results", "crystal.jsonl")
    if os.path.isfile(crystal_path):
        for line in open(crystal_path, encoding="utf-8"):
            if line.strip():
                r = json.loads(line)
                crystal_recs[r["id"]] = r

    pdg_path = os.path.join(root, "sheets", "pdg.json")
    pdg = json.load(open(pdg_path, encoding="utf-8")) if os.path.isfile(pdg_path) else _load_status_json_or_build(root, site_dir, "pdg")
    nist = _load_status_json_or_build(root, site_dir, "nist")
    iaea = _load_status_json_or_build(root, site_dir, "iaea")

    reaches_measured: list[dict] = []
    misses_pdg: list[dict] = []

    import build_status as _bs  # noqa: E402
    pdg_line_cache: dict[str, dict[str, int]] = {}

    # 1. PDG off rows for section 2.1 (section 1.1 links to the five scoreboard status pages)
    for r in pdg.get("rows") or []:
        if not r.get("off"):
            continue
        unit = f" {r['unit']}" if r.get("unit") else ""
        pred_s = str(r["exact"]) if r.get("exact") else _fmt_num(float(r["predicted"]))
        meas_s = _fmt_num(float(r["measured"]))
        proof = _bs.resolve_pdg_row_proof(root, r, pdg_line_cache)
        proof_url = proof["primary_url"]
        proof_label = proof["primary_label"]
        code_mod = proof["law_file"]
        code_url = proof["law_url"]
        code_label = os.path.relpath(code_mod, "src/python") if code_mod.startswith("src/python/") else os.path.basename(code_mod)
        if proof["specific_tests"]:
            t_entry = tests_by_spec.get(proof["specific_tests"][0])
            code_doc = (t_entry["doc"] if t_entry else "") or proof["law_doc"] or _module_docstring_sentence(root, code_mod)
        else:
            code_doc = proof["law_doc"] or _module_docstring_sentence(root, code_mod)
        if r.get("is_limit"):
            miss_s = sw("home.card_dex_below", dex=f"{float(r['miss']):.2f}")
        else:
            miss_s = sw("home.card_rel_err", pct=f"{float(r['rel_err']) * 100:+.1f}%")
        metric = sw("home.card_pred_vs", pred=pred_s, unit=unit, meas=meas_s, miss=miss_s, reason=r.get("off_reason", ""))
        misses_pdg.append(_make_card(
            cid=f"PDG:{r['key']}",
            group="pdg_off",
            claim_text=r["name"],
            formula_latex=r.get("law") or "",
            metric_text=metric,
            badge=sw("home.card_off_pdg"),
            badge_cls="badge-warn",
            proof_url=proof_url,
            proof_label=proof_label,
            words_href="status/pdg.html",
            words_label=sw("home.card_pdg_status"),
            code_url=code_url,
            code_label=code_label,
            code_doc=code_doc,
            is_miss=True,
        ))

    # 4. Whole named laws proven in Lean (crystal.jsonl)
    reaches_lean: list[dict] = []
    for rid in sorted(crystal_recs, key=lambda x: (x.partition("-")[0], int(x.partition("-")[2]) if x.partition("-")[2].isdigit() else 0)):
        r = crystal_recs[rid]
        if not (r.get("name") and r.get("whole") and r.get("status") == "proven" and r.get("lean")):
            continue
        c = reg.claim(rid)
        lean_ok = [e for e in c["lean"] if e.get("file") and e.get("line")]
        if not lean_ok:
            continue
        le = lean_ok[0]
        proof_url = f"{REPO_URL}/blob/main/{le['file']}#L{le['line']}"
        proof_label = le.get("decl") or os.path.basename(le["file"])
        sec = r.get("section")
        if sec and sec in hl_by_key:
            words_href = book_href(sec)
            words_label = hl_by_key[sec].get("short") or sec
        else:
            words_href = f"claims/{rid}.html"
            words_label = rid
        t_entry = tests_by_id.get(rid)
        if t_entry:
            code_mod = t_entry["module"]
            code_url = f"{REPO_URL}/blob/main/{code_mod}"
            code_label = os.path.relpath(code_mod, "src/python") if code_mod.startswith("src/python/") else os.path.basename(code_mod)
            code_doc = t_entry["doc"] or _first_sentence(r.get("statement") or "")
        else:
            code_url = f"{REPO_URL}/blob/main/{le['file']}"
            code_label = os.path.relpath(le["file"], "src/lean")
            code_doc = _first_sentence(r.get("statement") or "")
        formula = _extract_formula_from_text(r.get("statement") or "")
        reaches_lean.append(_make_card(
            cid=rid,
            group="lean_law",
            claim_text=str(r["name"]),
            formula_latex=formula,
            metric_text=_first_sentence(r.get("title") or "", max_len=160),
            badge=sw("home.card_lean"),
            badge_cls="badge-lean",
            proof_url=proof_url,
            proof_label=proof_label,
            words_href=words_href,
            words_label=words_label,
            code_url=code_url,
            code_label=code_label,
            code_doc=code_doc,
        ))

    def _resolve_established_links(d: dict) -> tuple[str, str, str, str, str, str]:
        """Return (badge, badge_cls, proof_url, proof_label, code_url, code_label, code_doc) for an established item."""
        eid = d["id"]
        t_entry = tests_by_id.get(eid)
        lean_hit = None
        run_hit = None
        for rid in d.get("records") or []:
            if rid not in reg.recs:
                continue
            c = reg.claim(rid)
            if not lean_hit:
                for e in c["lean"]:
                    if e.get("file") and e.get("line"):
                        lean_hit = e
                        break
            if not run_hit:
                for ru in c["runs"]:
                    if not ru.get("missing") and ru.get("main"):
                        run_hit = ru
                        break
        if lean_hit:
            proof_url = f"{REPO_URL}/blob/main/{lean_hit['file']}#L{lean_hit['line']}"
            proof_label = lean_hit.get("decl") or os.path.basename(lean_hit["file"])
            badge, badge_cls = "Lean proof", "badge-lean"
        elif t_entry:
            proof_url = f"{REPO_URL}/blob/main/{t_entry['rel_repo']}#L{t_entry['lineno']}"
            proof_label = t_entry["name"]
            badge, badge_cls = sw("home.card_comp_tested"), "badge-ok"
        else:
            run_file = None
            if run_hit:
                cand = f"{run_hit['folder']}/{run_hit['main']}"
                if os.path.isfile(os.path.join(root, cand)):
                    run_file = cand
            if not run_file:
                for rn in d.get("runs") or []:
                    for cand in (f"sims/run{rn}/run.py", f"sims/run{rn}/lab_notes.md"):
                        if os.path.isfile(os.path.join(root, cand)):
                            run_file = cand
                            break
                    if run_file:
                        break
            run_file = run_file or "registry/established.json"
            proof_url = f"{REPO_URL}/blob/main/{run_file}#L1"
            proof_label = os.path.basename(run_file)
            badge, badge_cls = sw("home.card_comp_run"), "badge"

        if t_entry:
            code_mod = t_entry["module"]
            code_url = f"{REPO_URL}/blob/main/{code_mod}"
            code_label = os.path.relpath(code_mod, "src/python") if code_mod.startswith("src/python/") else os.path.basename(code_mod)
            code_doc = t_entry["doc"] or _first_sentence(d.get("statement") or "")
        elif lean_hit and os.path.isfile(os.path.join(root, lean_hit["file"])):
            code_url = f"{REPO_URL}/blob/main/{lean_hit['file']}"
            code_label = os.path.relpath(lean_hit["file"], "src/lean")
            code_doc = _first_sentence(d.get("statement") or "")
        else:
            # Prefer a run script/lab_notes for code link and docstring
            run_code = None
            for rn in d.get("runs") or []:
                cand_py = f"sims/run{rn}/run.py"
                if os.path.isfile(os.path.join(root, cand_py)):
                    run_code = cand_py
                    break
            if not run_code:
                for rn in d.get("runs") or []:
                    cand_md = f"sims/run{rn}/lab_notes.md"
                    if os.path.isfile(os.path.join(root, cand_md)):
                        run_code = cand_md
                        break
            run_code = run_code or "registry/established.json"
            code_url = f"{REPO_URL}/blob/main/{run_code}"
            code_label = run_code
            doc = _module_docstring_sentence(root, run_code) if run_code.endswith(".py") else ""
            if not doc:
                for rn in d.get("runs") or []:
                    doc = _lab_notes_sentence(root, f"sims/run{rn}/lab_notes.md")
                    if doc:
                        break
            code_doc = doc or _first_sentence(d.get("statement") or "")
        return badge, badge_cls, proof_url, proof_label, code_url, code_label, code_doc

    # 5. Filled established results
    reaches_est: list[dict] = []
    misses_est: list[dict] = []
    for d in est_list:
        st = d.get("state")
        if st not in ("filled", "broken", "different"):
            continue
        eid = d["id"]
        badge, badge_cls, proof_url, proof_label, code_url, code_label, code_doc = _resolve_established_links(d)
        if st == "filled":
            reaches_est.append(_make_card(
                cid=eid,
                group="established_filled",
                claim_text=str(d["name"]),
                formula_latex=_extract_formula_from_text(d.get("statement") or ""),
                metric_text=_first_sentence(d.get("statement") or "", max_len=160),
                badge=sw("home.card_est_target", badge=badge),
                badge_cls=badge_cls,
                proof_url=proof_url,
                proof_label=proof_label,
                words_href=f"claims/{eid}.html",
                words_label=eid,
                code_url=code_url,
                code_label=code_label,
                code_doc=code_doc,
            ))
        else:
            reason = _first_sentence(d.get("note") or d.get("statement") or "", max_len=200)
            misses_est.append(_make_card(
                cid=eid,
                group=f"established_{st}",
                claim_text=str(d["name"]),
                formula_latex=_extract_formula_from_text(d.get("statement") or ""),
                metric_text=reason,
                badge=sw("home.card_est_diff", state=sw(f"st.obs_{st}") if st in ("broken", "different") else st),
                badge_cls="badge-warn",
                proof_url=proof_url,
                proof_label=proof_label,
                words_href=f"claims/{eid}.html",
                words_label=eid,
                code_url=code_url,
                code_label=code_label,
                code_doc=code_doc,
                is_miss=True,
            ))

    # 6. Quantities with no route (pdg.json missing)
    misses_missing: list[dict] = []
    miss_test = tests_by_spec.get("observer/particles/test_pdg_views.py::test_what_stays_missing_says_why")
    miss_line = miss_test["lineno"] if miss_test else _find_symbol_line(root, "src/python/physics/tests/observer/particles/test_pdg_views.py", r"def\s+test_what_stays_missing_says_why")
    miss_doc = (miss_test["doc"] if miss_test else "") or _module_docstring_sentence(root, "src/python/physics/observer/particles/pdg_views.py")
    mr_line = _find_symbol_line(root, "src/python/physics/observer/particles/pdg_views.py", r"MISSING_REASON")
    for m in pdg.get("missing") or []:
        misses_missing.append(_make_card(
            cid=m["pdgid"],
            group="no_route",
            claim_text=m["name"],
            formula_latex="",
            metric_text=m.get("missing_reason") or "",
            badge=sw("home.card_no_route"),
            badge_cls="badge-warn",
            proof_url=f"{REPO_URL}/blob/main/src/python/physics/tests/observer/particles/test_pdg_views.py#L{miss_line}",
            proof_label="test_what_stays_missing_says_why",
            words_href="status/pdg.html",
            words_label=sw("home.card_pdg_status"),
            code_url=f"{REPO_URL}/blob/main/src/python/physics/observer/particles/pdg_views.py#L{mr_line}",
            code_label="physics/observer/particles/pdg_views.py",
            code_doc=miss_doc,
            is_miss=True,
        ))

    sb_path = os.path.join(site_dir, "status", "scoreboard.json")
    if os.path.isfile(sb_path):
        sb_data = json.load(open(sb_path, encoding="utf-8"))
    else:
        sb_data = build_scoreboard.build_scoreboard_data(root)

    return {
        "note_opening_html": _home_abstract_html(root),
        "summary_html": _home_abstract_html(root, "summary.tex"),
        "scoreboard": sb_data,
        "reaches_measured": reaches_measured,
        "reaches_lean": reaches_lean,
        "reaches_established": reaches_est,
        "misses_pdg": misses_pdg,
        "misses_established": misses_est,
        "misses_missing": misses_missing,
        "counts": load_registry_counts(root),
    }


def _is_long_formula(latex: str) -> bool:
    return len(latex) > 36 or any(tok in latex for tok in ("\\frac", "\\sum", "\\sqrt", "\\quad", "\\Big", "\\prod"))


def _render_card(card: dict) -> str:
    cls = "result-entry result-entry-miss" if card["is_miss"] else "result-entry"
    latex = card["formula_latex"]
    if latex:
        if _is_long_formula(latex):
            formula_html = f"<div class='entry-formula entry-formula-display'>\\[{html.escape(latex)}\\]</div>"
        else:
            formula_html = f"<div class='entry-formula'>\\({html.escape(latex)}\\)</div>"
    else:
        formula_html = ""
    metric_html = f"<p class='entry-metric'>{html.escape(card['metric_text'])}</p>" if card["metric_text"] else ""
    if "/src/python/physics/tests/" in card["proof_url"]:   # a test: a [T] mark, its name in words on hover (18 Dec)
        mod = re.search(r"/physics/tests/([\w/]+)\.py", card["proof_url"])
        proof_ref = "Proof " + mark_tests([{"url": card["proof_url"],
                                           "title": words_of_test(card["proof_label"]) + (f" ({mod.group(1)})" if mod else "")}])
    else:
        proof_ref = (f"<a class='sc-link' href='{html.escape(card['proof_url'])}'>Proof</a> "
                     f"<span class='entry-ref'><code>{html.escape(card['proof_label'])}</code></span>")
    src = re.search(r"/blob/main/src/python/physics/(?!tests/)([\w/]+?)(?:/__init__)?\.py", card["code_url"])
    if src:   # the source: an [S] mark, 'module' on hover (18 Dec)
        code_ref = "Code " + mark_sources([{"url": card["code_url"], "title": src.group(1)}])
    else:
        code_ref = (f"<a class='sc-link' href='{html.escape(card['code_url'])}'>Code</a> "
                    f"<span class='entry-ref'><code>{html.escape(card['code_label'])}</code></span>")
    return (
        f"<li class='{cls}' id='card-{html.escape(card['id'])}'>"
        f"<div class='entry-head'><span class='entry-claim'>{html.escape(card['claim'])}</span>"
        f"<span class='entry-id'>{html.escape(card['id'])}</span>"
        f"<span class='badge {html.escape(card['badge_cls'])}'>{html.escape(card['badge'])}</span></div>"
        f"{formula_html}"
        f"{metric_html}"
        f"<p class='entry-links'>"
        f"{proof_ref} · "
        f"<a class='sc-link' href='{html.escape(card['words_href'])}'>Words</a> <span class='entry-ref'>{html.escape(card['words_label'])}</span> · "
        f"{code_ref}"
        f"</p>"
        f"<p class='entry-doc'>{html.escape(card['code_doc'])}</p>"
        f"</li>"
    )


WORDS_A_MINUTE = 200   # a reader's pace through technical prose, for the start card's lengths (a layout number)


def _tex_words(root: str, rel: str, seen: set[str]) -> int:
    """The words a reader meets in the body of paper/<rel>.tex and every file it \\inputs (comments dropped, a formula
    one word; the appendices, everything after \\appendix, and the references are not counted)."""
    p = os.path.join(root, "paper", rel if rel.endswith(".tex") else rel + ".tex")
    if p in seen or not os.path.isfile(p):
        return 0
    seen.add(p)
    t = "\n".join(re.sub(r"(?<!\\)%.*", "", ln) for ln in open(p, encoding="utf-8").read().splitlines())
    t = t.split("\\appendix", 1)[0]          # the body: what follows \appendix is looked up, not read through
    n = sum(_tex_words(root, m.group(1), seen) for m in re.finditer(r"\\(?:input|include)\{([^}]+)\}", t))
    t = re.sub(r"\\(?:input|include)\{[^}]+\}", " ", t)
    t = re.sub(r"\$\$.*?\$\$|\\\[.*?\\\]|(?<!\\)\$[^$]*\$", " x ", t, flags=re.S)
    t = re.sub(r"\\[A-Za-z]+\*?", " ", t)
    return n + len(re.findall(r"[A-Za-z0-9][\w'’-]*", t))


def reading_minutes(root: str, level: str) -> int:
    """Minutes to read a level of the papers (note, letter, article, book), from its TeX at WORDS_A_MINUTE."""
    return max(1, round(_tex_words(root, level, set()) / WORDS_A_MINUTE))


def _start_length(minutes: int) -> str:
    if minutes < 90:
        return sw("home.start_minutes", n=max(5, 5 * round(minutes / 5)))
    return sw("home.start_hours", n=round(minutes / 60))


ANSWER_STATES = ("part", "notyet", "open", "done")   # the order the answers' states are counted in


def _qa_column(page: str) -> str:
    """One companion page in brief (the owner, 18 Dec): each group of paper/<page>.tex one fold, its summary the
    group's title, its count and (answers) a chip for each state with its count; open, its questions one line each, an
    answer's state as the Answers page draws it and the question a link to its heading. Every group starts
    open (the owner, 18 Dec: "the questions and answers section could be expanded"), the state marks drawn small so
    the words lead. Read once by webbook.page_outline, never listed here."""
    sys.path.insert(0, os.path.join(ROOT, "scripts"))
    import webbook
    groups = webbook.page_outline(page)
    folds = []
    for g in groups:
        states = collections.Counter(q["state"] for q in g["questions"] if q["state"])
        chips = "".join(f' <span class="qa-chip">{webbook.answer_badge(k)} {states[k]}</span>'
                        for k in ANSWER_STATES if states.get(k))
        items = "".join(
            f'<li>{webbook.answer_badge(q["state"]) + " " if q["state"] else ""}'
            f'<a href="{page}.html#{html.escape(q["id"])}">{q["html"]}</a></li>'
            for q in g["questions"])
        folds.append(f'<details class="qa-group" open><summary><span class="qa-title">{g["title"]}</span>'
                     f' <span class="qa-n">{len(g["questions"])}</span>{chips}</summary><ul>{items}</ul></details>')
    total = sum(len(g["questions"]) for g in groups)
    if page == "answers":
        states = collections.Counter(q["state"] for g in groups for q in g["questions"] if q["state"])
        counts = " · ".join(f'{webbook.answer_badge(k)} {states.get(k, 0)}' for k in ANSWER_STATES)
        sub = f'<p class="qa-counts">{sw_html("home.qa_answers_count", count=sum(states.values()))} {counts}</p>'
    else:
        sub = f'<p class="qa-counts">{sw_html("home.qa_questions_count", count=total)}</p>'
    return (f'<div class="qa-column" data-page="{page}"><h3><a href="{page}.html">{sw_html("home.qa_" + page)}</a></h3>'
            f'{sub}{"".join(folds)}</div>')


_FIELD_DATASETS: dict[str, tuple[str, ...]] = {
    "atomic-and-nuclear-physics": ("nist", "iaea"),
    "particle-physics-the-masses": ("pdg",),
    "cosmology-the-universe-as-a-whole": ("planck",),
    "the-constants": ("codata",),
}


def _lp_slug(chapter: str) -> str:
    return re.sub(r"[^a-z0-9]+", "-", chapter.lower()).strip("-") or "chapter"


def build_loading_physics_data(root: str, sb_data: dict) -> dict:
    """Build per-field Loading physics bar counts solely from existing Status data."""
    laws_obs = sb_data.get("laws_observations") or {}
    laws_data = laws_obs.get("laws") or {"summary": {}, "chapters": []}
    obs_data = laws_obs.get("observations") or {"summary": {}, "chapters": []}
    datasets = sb_data.get("datasets") or {}

    headlines = json.load(open(os.path.join(root, "registry", "headlines.json"), encoding="utf-8"))
    chapter_order = list(dict.fromkeys(_public_text(str(h.get("group") or "")) for h in headlines if h.get("group")))

    obs_by_ch: dict[str, dict] = {}
    for ch in obs_data.get("chapters") or []:
        c = collections.Counter(e.get("state") for e in ch.get("entries") or [])
        reached = int(c["filled"] + c["escaped"])
        in_part = int(c["part"])
        total = len(ch.get("entries") or [])
        obs_by_ch[ch["chapter"]] = {
            "reached": reached,
            "in_part": in_part,
            "not_yet": total - reached - in_part,
            "total": total,
        }

    laws_by_ch: dict[str, dict] = {}
    for ch in laws_data.get("chapters") or []:
        c = collections.Counter(e.get("fill") for e in ch.get("entries") or [])
        reached = int(c[3])
        in_part = int(c[2] + c[1])
        not_yet = int(c[0])
        total = len(ch.get("entries") or [])
        laws_by_ch[ch["chapter"]] = {
            "reached": reached,
            "in_part": in_part,
            "not_yet": not_yet,
            "total": total,
        }

    tables_by_ds: dict[str, dict] = {}
    for ds_key in build_scoreboard.DATASETS:
        ds = datasets.get(ds_key) or {}
        s = ds.get("summary") or {}
        w = int(s.get("within error", 0))
        cl = int(s.get("close", 0))
        mi = int(s.get("missed", 0))
        inp = int(s.get("input", 0))
        ny = int(s.get("not yet", 0))
        tot = int(s.get("total", w + cl + mi + inp + ny))
        tables_by_ds[ds_key] = {
            "key": ds_key,
            "label": str(ds.get("label") or ds_key.upper()),
            "reached": w,
            "in_part": cl + mi,
            "input": inp,
            "not_yet": inp + ny,
            "not_yet_raw": ny,
            "total": tot,
        }

    seen_ch: set[str] = set()
    ordered_ch: list[str] = []
    all_ch = set(obs_by_ch) | set(laws_by_ch)
    for ch in chapter_order:
        if ch in all_ch and ch not in seen_ch:
            ordered_ch.append(ch)
            seen_ch.add(ch)
    for ch in sorted(all_ch):
        if ch not in seen_ch:
            ordered_ch.append(ch)
            seen_ch.add(ch)

    fields: list[dict] = []
    for ch in ordered_ch:
        slug = _lp_slug(ch)
        item: dict = {"field": ch, "slug": slug}
        if ch in obs_by_ch:
            item["observations"] = obs_by_ch[ch]
        if ch in laws_by_ch:
            item["laws"] = laws_by_ch[ch]
        ds_keys = _FIELD_DATASETS.get(slug) or ()
        if ds_keys:
            item["tables"] = [tables_by_ds[k] for k in ds_keys if k in tables_by_ds]
        fields.append(item)

    totals = {
        "observations": {
            "reached": sum(v["reached"] for v in obs_by_ch.values()),
            "in_part": sum(v["in_part"] for v in obs_by_ch.values()),
            "not_yet": sum(v["not_yet"] for v in obs_by_ch.values()),
            "total": sum(v["total"] for v in obs_by_ch.values()),
        },
        "laws": {
            "reached": sum(v["reached"] for v in laws_by_ch.values()),
            "in_part": sum(v["in_part"] for v in laws_by_ch.values()),
            "not_yet": sum(v["not_yet"] for v in laws_by_ch.values()),
            "total": sum(v["total"] for v in laws_by_ch.values()),
        },
        "tables": {
            "reached": sum(v["reached"] for v in tables_by_ds.values()),
            "in_part": sum(v["in_part"] for v in tables_by_ds.values()),
            "input": sum(v["input"] for v in tables_by_ds.values()),
            "not_yet": sum(v["not_yet"] for v in tables_by_ds.values()),
            "total": sum(v["total"] for v in tables_by_ds.values()),
        },
    }
    return {"totals": totals, "fields": fields}


def record_loading_history(root: str, lp_data: dict) -> str:
    """Append the current git-describe snapshot to registry/loading-history.json only if counts changed."""
    hist_path = os.path.join(root, "registry", "loading-history.json")
    try:
        ver = subprocess.run(
            ["git", "-C", root, "describe", "--tags", "--always"],
            capture_output=True, text=True, check=True,
        ).stdout.strip()
    except Exception:
        ver = site_version(root)

    hist: list[dict] = []
    if os.path.isfile(hist_path):
        try:
            loaded = json.load(open(hist_path, encoding="utf-8"))
            if isinstance(loaded, list):
                hist = loaded
        except ValueError:
            hist = []

    snap = {"version": ver, "totals": lp_data["totals"], "fields": lp_data["fields"]}
    if hist and hist[-1].get("totals") == snap["totals"] and hist[-1].get("fields") == snap["fields"]:
        return ver
    hist.append(snap)
    with open(hist_path, "w", encoding="utf-8") as f:
        json.dump(hist, f, indent=2)
        f.write("\n")
    return ver


def _lp_bar_link(
    *,
    kind: str,
    field_key: str,
    tag: str,
    href: str,
    reached: int,
    in_part: int,
    not_yet: int,
    total: int,
    max_total: int,
    aria: str,
    inp: int = 0,
    not_yet_raw: int | None = None,
) -> str:
    track_pct = (total / max_total * 100.0) if max_total > 0 else 0.0
    segs: list[str] = []
    if total > 0:
        if reached > 0:
            segs.append(f"<span class='lp-seg-reached' style='width:{reached / total * 100.0:.3f}%'></span>")
        if in_part > 0:
            segs.append(f"<span class='lp-seg-part' style='width:{in_part / total * 100.0:.3f}%'></span>")
        if inp > 0:
            segs.append(f"<span class='lp-seg-input' style='width:{inp / total * 100.0:.3f}%'></span>")
        rem = not_yet if not_yet_raw is None else not_yet_raw
        if rem > 0:
            segs.append(f"<span class='lp-seg-notyet' style='width:{rem / total * 100.0:.3f}%'></span>")
    aria_e = html.escape(aria, quote=True)
    return (
        f"<a class='lp-bar-item' data-lp-bar='1' data-kind='{html.escape(kind)}' "
        f"data-field='{html.escape(field_key, quote=True)}' "
        f"data-reached='{reached}' data-in-part='{in_part}' data-not-yet='{not_yet}' data-total='{total}' "
        f"href='{html.escape(href, quote=True)}' aria-label='{aria_e}' title='{aria_e}'>"
        f"<span class='lp-tag'>{html.escape(tag)}</span>"
        f"<span class='lp-track-wrap'><span class='lp-track' style='width:{track_pct:.3f}%'>{''.join(segs)}</span></span>"
        f"<span class='lp-digits'>{reached} / {total}</span>"
        f"</a>"
    )


def render_loading_physics_section(lp_data: dict, href_prefix: str = "status/") -> str:
    """Render the plain-HTML/CSS 'Loading physics' horizontal bar chart for the homepage."""
    fields = lp_data["fields"]
    max_obs = max((f["observations"]["total"] for f in fields if "observations" in f), default=1)
    max_laws = max((f["laws"]["total"] for f in fields if "laws" in f), default=1)
    max_tbl = max((t["total"] for f in fields for t in f.get("tables") or []), default=1)

    obs_lbl = sw("home.loading_kind_obs")
    laws_lbl = sw("home.loading_kind_laws")
    rows_html: list[str] = []
    for f in fields:
        ch = f["field"]
        slug = f["slug"]
        if "observations" in f:
            field_href = f"{href_prefix}observations.html#chap-{slug}"
        elif "laws" in f:
            field_href = f"{href_prefix}laws.html#chap-{slug}"
        else:
            field_href = f"{href_prefix}{f['tables'][0]['key']}.html"

        bars: list[str] = []
        if "observations" in f:
            o = f["observations"]
            bars.append(_lp_bar_link(
                kind="observations", field_key=ch, tag=obs_lbl,
                href=f"{href_prefix}observations.html#chap-{slug}",
                reached=o["reached"], in_part=o["in_part"], not_yet=o["not_yet"],
                total=o["total"], max_total=max_obs,
                aria=sw("home.loading_bar_aria", field=ch, kind=obs_lbl, **o),
            ))
        if "laws" in f:
            lw = f["laws"]
            bars.append(_lp_bar_link(
                kind="laws", field_key=ch, tag=laws_lbl,
                href=f"{href_prefix}laws.html#chap-{slug}",
                reached=lw["reached"], in_part=lw["in_part"], not_yet=lw["not_yet"],
                total=lw["total"], max_total=max_laws,
                aria=sw("home.loading_bar_aria", field=ch, kind=laws_lbl, **lw),
            ))
        for t in f.get("tables") or []:
            bars.append(_lp_bar_link(
                kind="table", field_key=t["key"], tag=t["label"],
                href=f"{href_prefix}{t['key']}.html",
                reached=t["reached"], in_part=t["in_part"], not_yet=t["not_yet"],
                inp=t["input"], not_yet_raw=t["not_yet_raw"],
                total=t["total"], max_total=max_tbl,
                aria=sw("home.loading_table_aria", dataset=t["label"],
                        reached=t["reached"], in_part=t["in_part"],
                        input=t["input"], not_yet=t["not_yet_raw"], total=t["total"]),
            ))
        rows_html.append(
            f"<div class='lp-row'>"
            f"<a class='lp-field' href='{html.escape(field_href, quote=True)}'>{html.escape(ch)}</a>"
            f"<div class='lp-bars'>{''.join(bars)}</div>"
            f"</div>"
        )

    legend = (
        "<div class='lp-legend'>"
        f"<span class='lp-leg-item'><span class='lp-sw lp-sw-reached' aria-hidden='true'></span>{sw_html('home.loading_leg_reached')}</span>"
        f"<span class='lp-leg-item'><span class='lp-sw lp-sw-part' aria-hidden='true'></span>{sw_html('home.loading_leg_part')}</span>"
        f"<span class='lp-leg-item'><span class='lp-sw lp-sw-input' aria-hidden='true'></span>{sw_html('home.loading_leg_input')}</span>"
        f"<span class='lp-leg-item'><span class='lp-sw lp-sw-notyet' aria-hidden='true'></span>{sw_html('home.loading_leg_notyet')}</span>"
        "</div>"
    )
    return (
        f"<div class='loading-physics' id='loading-physics' aria-label='{sw_html('home.loading_aria')}'>\n"
        f"  <h3>{sw_html('home.loading_title')}</h3>\n"
        f"  <p class='sec-note'>{sw_html('home.loading_caption')}</p>\n"
        f"  {legend}\n"
        f"  <div class='lp-rows'>{''.join(rows_html)}</div>\n"
        f"</div><!--/loading-physics-->\n"
    )


def build_index(root: str, site_dir: str) -> None:
    data = build_homepage_data(root, site_dir)
    counts = data["counts"]
    ver = site_version(root)
    lp_data = build_loading_physics_data(root, data["scoreboard"])
    record_loading_history(root, lp_data)
    loading_physics_html = render_loading_physics_section(lp_data)

    hash_redirects: dict[str, str] = {}
    rp = os.path.join(root, "registry", "redirects.json")
    if os.path.isfile(rp):
        for old_path, target in json.load(open(rp, encoding="utf-8")).items():
            if old_path.startswith(("/index.html#", "/#")):
                frag = old_path.split("#", 1)[1]
                hash_redirects[frag] = target.lstrip("/")
    hash_script = (
        f"<script>(function(){{var h=location.hash.replace(/^#/,'');"
        f"if(!h)return;var m={json.dumps(hash_redirects, separators=(',', ':'))};"
        f"if(m[h])location.replace(m[h]);}})();</script>"
        if hash_redirects
        else ""
    )

    sb_datasets = data["scoreboard"]["datasets"]
    sb_table_rows = []
    for ds_key in build_scoreboard.DATASETS:
        ds = sb_datasets[ds_key]
        s = ds["summary"]
        sb_table_rows.append(
            f"<tr>"
            f"<td><a href='status/{ds_key}.html'>{html.escape(ds['title'])}</a></td>"
            f"<td class='num'>{s['within error']}</td>"
            f"<td class='num'>{s['close']}</td>"
            f"<td class='num'>{s['missed']}</td>"
            f"<td class='num'>{s['input']}</td>"
            f"<td class='num'>{s['not yet']}</td>"
            f"<td class='num'>{s['total']}</td>"
            f"<td>{html.escape(ds['edition'])}</td>"
            f"</tr>"
        )
    reaches_measured_html = (
        "<div class='table-scroll'><table class='data'>"
        "<thead><tr><th>Data set</th><th class='num'>Within error</th><th class='num'>Close</th>"
        "<th class='num'>Missed</th><th class='num'>Input</th><th class='num'>Not yet</th>"
        "<th class='num'>Total</th><th>Edition</th></tr></thead>"
        f"<tbody>{''.join(sb_table_rows)}</tbody></table></div>"
    )
    reaches_lean_html = "".join(_render_card(c) for c in data["reaches_lean"])
    reaches_est_html = "".join(_render_card(c) for c in data["reaches_established"])

    misses_pdg_html = "".join(_render_card(c) for c in data["misses_pdg"])
    misses_est_html = "".join(_render_card(c) for c in data["misses_established"])
    misses_missing_html = "".join(_render_card(c) for c in data["misses_missing"])


    lengths = {lvl: reading_minutes(root, lvl) for lvl in ("note", "letter", "article", "book")}
    longer_html = ", ".join(
        f"<a href='{lvl}.html'>{sw_html('home.start_' + lvl)}</a> (<span class='start-length'>{_start_length(lengths[lvl])}</span>)"
        for lvl in ("letter", "article", "book"))

    from build_feynman_page import home_section          # here, not at the top: that module imports render_shell from this one
    sum_over_histories_html = home_section()

    open_sub = sw("home.counts_open_sub", debts=counts["open_debts"], questions=counts["open_questions"], leads=counts["open_leads"])
    if counts["open_other"] > 0:
        open_sub += f", other {counts['open_other']}"

    body = f"""
<header class="hero">
  <h1>{html.escape(SITE_TITLE)}</h1>
  <p class="hero-subtitle">{html.escape(SITE_SUBTITLE)}</p>
  <div class="home-lead">{data['note_opening_html']}</div>
  <p class="meta-line">Version <code>{html.escape(ver)}</code> · {sw_html('home.meta_unreviewed')}</p>
</header>

<section class="home-summary-wrap" id="summary">
  <h2>{sw_html('home.summary')}</h2>
  <div class="home-summary">{data['summary_html']}</div>
</section>

<section class="start-card" id="start-here">
  <p class="start-kicker">{sw_html('home.start_kicker')}</p>
  <h2>{sw_html('home.start_title')}</h2>
  <div class="start-choices">
    <p class="start-choice"><a href="note.html">{sw_html('home.start_note')}</a>: {sw_html('home.start_note_desc')} <span class='start-length'>{_start_length(lengths['note'])}</span>.</p>
    <p class="start-choice"><a href="visuals/index.html">{sw_html('home.start_visuals')}</a>: {sw_html('home.start_visuals_desc')}.</p>
    <p class="start-choice"><a href="tables/index.html">{sw_html('home.start_tables')}</a>: {sw_html('home.start_tables_desc')} <a href="status/index.html">{sw_html('home.start_tables_status')}</a>.</p>
  </div>
  <p class="start-more">{sw_html('home.start_longer')}, {sw_html('home.start_longer_desc')} {longer_html}.</p>
</section>

{build_scoreboard.render_glances_section(data['scoreboard'], between=loading_physics_html)}

{sum_over_histories_html}
<section id="questions-and-answers">
  <h2>{sw_html('home.qa_title')}</h2>
  <p class="lead">{sw_html('home.qa_lead')}</p>
  <div class="qa-columns">{_qa_column('answers')}{_qa_column('questions')}</div>
  <p class="meta-line">{sw_html('home.qa_more')} <a href="answers.html">{sw_html('home.qa_answers_link')}</a> ·
  <a href="questions.html">{sw_html('home.qa_questions_link')}</a>.
  {sw_html('home.qa_method')} <a href="method.html">{sw_html('home.qa_method_link')}</a>.</p>
</section>

<section class="counts-foot" id="counts" aria-label="Registry counts">
  <strong>{sw_html('home.counts_label')}</strong> {sw_html('home.counts_records', total=counts['total'], proven=counts['proven'], computed=counts['computed'])} ·
  {sw_html('home.counts_putin', putin=counts['putin'])} (<code>physics.config</code>) ·
  {sw_html('home.counts_open', open=counts['open'], open_sub=open_sub)} ·
  {sw_html('home.counts_sections', sections=counts['sections'])} ·
  {sw_html('home.counts_est', established=counts['established'], filled=counts['est_filled'], part=counts['est_part'])}
  {sw_html('home.counts_links')} <a href="status/index.html">{sw_html('home.counts_status')}</a> · <a href="status/pdg.html">PDG</a> ·
  <a href="status/iaea.html">IAEA nuclei</a> · <a href="status/nist.html">NIST atoms</a> · <a href="s/index.html">{sw_html('home.counts_book_secs')}</a> · <a href="paper/index.html">{sw_html('home.counts_pdfs')}</a>.
</section>
{hash_script}
"""
    with open(os.path.join(site_dir, "index.html"), "w", encoding="utf-8") as f:
        f.write(render_shell(SITE_TITLE, active="home", body=body, mathjax=True))


def _public_text(text: str) -> str:
    import re
    def _spine(m: re.Match[str]) -> str:
        w = m.group(0)
        pl = "s" if w.lower().endswith("s") else ""
        if w.isupper():
            return "BOOK" + ("S" if pl else "")
        return ("Book" if w[0].isupper() else "book") + pl

    def _rope(m: re.Match[str]) -> str:
        w = m.group(0)
        pl = w.lower().endswith("s")
        if w.isupper():
            return "LINES OF WORK" if pl else "LINE OF WORK"
        if w[0].isupper():
            return "Lines of work" if pl else "Line of work"
        return "lines of work" if pl else "line of work"

    text = re.sub(r"\bspines?\b", _spine, text, flags=re.I)
    text = re.sub(r"\bropes?\b", _rope, text, flags=re.I)
    text = _PUBLIC_PROVEN_RE.sub(_map_proven, text)
    return _PUBLIC_EST_RES_RE.sub(_map_est_res, text)


def retired_sections(root: str) -> dict[str, str]:
    """{a retired section's key: the live key its forwarding page points to} from registry/retired-sections.json
    (a list of {key, moved_to, date}). A section merged or removed keeps its address /s/<key>.html; a chain of
    retirements is followed to its live end. ValueError if an entry lacks a field, is a live key, or leads nowhere."""
    p = os.path.join(root, "registry", "retired-sections.json")
    if not os.path.isfile(p):
        return {}
    live = {h["key"] for h in json.load(open(os.path.join(root, "registry", "headlines.json"), encoding="utf-8")) if h.get("key")}
    moved: dict[str, str] = {}
    for e in json.load(open(p, encoding="utf-8")):
        if not (e.get("key") and e.get("moved_to") and e.get("date")):
            raise ValueError(f"retired-sections.json: an entry needs key, moved_to and date: {e}")
        if e["key"] in live or e["key"] in moved:
            raise ValueError(f"retired-sections.json: {e['key']} is a live key or listed twice")
        moved[e["key"]] = e["moved_to"]
    out: dict[str, str] = {}
    for key in moved:
        to, seen = moved[key], {key}
        while to in moved:
            if to in seen:
                raise ValueError(f"retired-sections.json: {key} moves in a circle")
            seen.add(to)
            to = moved[to]
        if to not in live:
            raise ValueError(f"retired-sections.json: {key} leads to {to}, which is no section's key")
        out[key] = to
    return out


def build_section_stubs(root: str, site_dir: str) -> int:
    headlines = json.load(open(os.path.join(root, "registry", "headlines.json"), encoding="utf-8"))
    retired = retired_sections(root)
    s_dir = os.path.join(site_dir, "s")
    os.makedirs(s_dir, exist_ok=True)
    by_part: dict[str, list[dict]] = collections.OrderedDict()
    count = 0
    for h in headlines:
        key = h.get("key")
        if not key:
            continue
        title = _public_text(h.get("short") or h.get("title") or key)
        part = _public_text(h.get("part") or "Sections")
        by_part.setdefault(part, []).append(h)
        target_rel = book_href(key, '../')
        canon = f"{SITE_BASE_URL}/book.html#{key}"
        stub = redirect_stub_html(target_rel, canon, f"{title} — {SITE_TITLE}", sw("home.sec_stub_lbl", title=title))
        with open(os.path.join(s_dir, f"{key}.html"), "w", encoding="utf-8") as f:
            f.write(stub)
        count += 1
    shorts = {h["key"]: _public_text(h.get("short") or h.get("title") or h["key"]) for h in headlines if h.get("key")}
    for key, to in retired.items():     # a section merged or removed: its address forwards to its successor
        stub = redirect_stub_html(book_href(to, '../'), f"{SITE_BASE_URL}/book.html#{to}", f"{shorts[to]} — {SITE_TITLE}",
                                  sw("home.sec_stub_lbl", title=shorts[to]))
        with open(os.path.join(s_dir, f"{key}.html"), "w", encoding="utf-8") as f:
            f.write(stub)
        count += 1

    parts_html = [
        f"<h1>{sw_html('home.sec_title')}</h1>",
        breadcrumb([("Read", "../note.html"), ("Book", "../book.html")], sw("home.sec_title")),
        f"<p class='lead'>{sw_html('lead.sections')}</p>",
        f"<p>{sw_html('home.sec_intro', count=count)} (<code>/s/&lt;key&gt;.html</code>){sw_html('home.sec_fwd')} <a href='../book.html'>{sw_html('home.sec_book')}</a>.</p>",
    ]
    for part, items in by_part.items():
        parts_html.append(f"<h2>{html.escape(part)}</h2><div class='table-scroll'><table class='data'><thead><tr><th>Id</th><th>Key</th><th>Title</th><th>Says</th></tr></thead><tbody>")
        for h in items:
            key = h["key"]
            title = _public_text(h.get("title") or h.get("short") or key)
            says = _public_text(h.get("says") or "")
            parts_html.append(
                f"<tr><td><code>{html.escape(h.get('id', ''))}</code></td>"
                f"<td><a href='{html.escape(key)}.html'><code>{html.escape(key)}</code></a></td>"
                f"<td><a href='{html.escape(book_href(key, '../'))}'>{html.escape(title)}</a></td>"
                f"<td class='meta-line'>{html.escape(says)}</td></tr>"
            )
        parts_html.append("</tbody></table></div>")
    with open(os.path.join(s_dir, "index.html"), "w", encoding="utf-8") as f:
        f.write(render_shell(f"Book sections — {SITE_TITLE}", active="read", body="".join(parts_html), prefix="../"))
    return count


def build_redirects(root: str, site_dir: str) -> int:
    rp = os.path.join(root, "registry", "redirects.json")
    if not os.path.isfile(rp):
        return 0
    redirects = json.load(open(rp, encoding="utf-8"))
    count = 0
    for old_path, target in redirects.items():
        if "#" in old_path:
            continue
        clean = old_path.lstrip("/")
        if not clean or clean.endswith("/"):
            clean = clean + "index.html"
        out_path = os.path.join(site_dir, clean)
        os.makedirs(os.path.dirname(out_path), exist_ok=True)
        t_clean = target.lstrip("/")
        depth = clean.count("/")
        rel = ("../" * depth) + t_clean
        canon = f"{SITE_BASE_URL}/{t_clean}"
        stub = redirect_stub_html(rel, canon, f"Redirect -> {target}", target)
        with open(out_path, "w", encoding="utf-8") as f:
            f.write(stub)
        count += 1
    return count


def build_paper_index_fallback(root: str, site_dir: str) -> None:
    pdir = os.path.join(site_dir, "paper")
    os.makedirs(pdir, exist_ok=True)
    idx = os.path.join(pdir, "index.html")
    # written at every build (19 Dec: a page kept from an earlier build still showed the old title)
    # CI's job papers writes a bare listing (no menu) as paper/index.html; it is replaced here by the site's page,
    # which lists the same named PDFs, so every page of the site carries the one menu.
    ver = site_version(root)
    levels = [("note", "Note"), ("letter", "Letter"), ("article", "Article"), ("book", "Book"), ("questions", "Questions"), ("answers", "Answers")]
    rows = []
    for slug, label in levels:
        pdf_plain = f"{slug}.pdf"
        named = sorted(glob.glob(os.path.join(pdir, f"Physics-in-Git-{label}-*.pdf")))
        if named:
            pdf_link = f"<a href='{html.escape(os.path.basename(named[-1]))}'>PDF ({html.escape(ver)})</a>"
        elif os.path.isfile(os.path.join(pdir, pdf_plain)):
            pdf_link = f"<a href='{pdf_plain}'>PDF</a>"
        else:
            pdf_link = f"<a href='{REPO_URL}/releases/latest/download/Physics-in-Git-{label}.pdf'>{sw_html('home.paper_latest')}</a>"
        rows.append(f"<li><a href='../{slug}.html'><b>{label}</b> ({sw_html('home.paper_web')})</a> · {pdf_link}</li>")
    body = (
        f"<h1>{sw_html('home.paper_title', title=SITE_TITLE)}</h1>"
        f"{breadcrumb([('Read', '../note.html')], 'PDFs')}"
        f"<p class='lead'>{sw_html('lead.pdfs')}</p>"
        f"<p>Version <code>{html.escape(ver)}</code>. {sw_html('home.paper_older')} <a href='{REPO_URL}/releases'>{sw_html('home.paper_releases')}</a>.</p>"
        f"<ul>{''.join(rows)}</ul>"
    )
    with open(idx, "w", encoding="utf-8") as f:
        f.write(render_shell(sw("home.paper_title", title=SITE_TITLE), active="read", body=body, prefix="../", narrow=True))


# Pages copied in whole by tools/build_site.sh (made elsewhere, self-contained): the menu is put in here.
# (address in site/, fixed bar?, the page's own CSS to move its fixed parts below the bar)
FRAMED_PAGES: tuple[tuple[str, bool, str], ...] = ()   # the holodeck's page was the one; the holodeck is parked (16 Dec)


def frame_copied_pages(site_dir: str) -> int:
    n = 0
    for rel, fixed, css in FRAMED_PAGES:
        path = os.path.join(site_dir, rel)
        if not os.path.isfile(path):
            continue
        raw = open(path, encoding="utf-8").read()
        if "class='sitenav'" in raw:
            continue
        subbar = ""
        raw = insert_site_nav(raw, active=nav_section_for(rel), prefix=nav_prefix_for(rel), fixed=fixed, extra_css=css, subbar=subbar)
        with open(path, "w", encoding="utf-8") as f:
            f.write(raw)
        n += 1
    return n


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--root", default=ROOT)
    ap.add_argument("--site", default=None)
    a = ap.parse_args(argv)

    root = os.path.abspath(a.root)
    site_dir = os.path.abspath(a.site or os.path.join(root, "site"))
    os.makedirs(site_dir, exist_ok=True)

    with open(os.path.join(site_dir, "site.css"), "w", encoding="utf-8") as f:
        f.write(SITE_CSS)
    build_index(root, site_dir)
    n_sec = build_section_stubs(root, site_dir)
    n_red = build_redirects(root, site_dir)
    build_paper_index_fallback(root, site_dir)
    frame_copied_pages(site_dir)
    print(f"build_site_pages: index.html, {n_sec} section stubs in s/, {n_red} redirects")
    return 0


if __name__ == "__main__":
    sys.exit(main())
