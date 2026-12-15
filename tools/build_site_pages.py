#!/usr/bin/env python3
"""Generate site/site.css, the five-door front page site/index.html,
section redirect stubs under site/s/<key>.html, registry/redirects.json stubs,
the holodeck placeholder (when holodeck/ is absent), and site/paper/index.html fallback.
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
import sys

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

from physics import config  # noqa: E402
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
    site_nav,
    site_version,
    theme_init_script,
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


def _public_words(text: str) -> str:
    """Drop sentences with banned phrases and map tower->series, spine->book, rope->line of work."""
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
        "est_filled": est_st["filled"],
        "est_part": est_st["part"],
    }


def render_shell(title: str, active: str, body: str, prefix: str = "", narrow: bool = False, mathjax: bool = False) -> str:
    cls = "site-wrap site-narrow" if narrow else "site-wrap"
    mj = MATHJAX_HEAD if mathjax else ""
    return (
        "<!DOCTYPE html>\n"
        "<html lang='en'>\n"
        "<head>\n"
        "<meta charset='utf-8'>\n"
        "<meta name='viewport' content='width=device-width, initial-scale=1'>\n"
        f"<title>{html.escape(title)}</title>\n"
        f"{theme_init_script()}\n"
        f"<link rel='stylesheet' href='{prefix}site.css'>\n"
        f"{mj}"
        "</head>\n"
        "<body>\n"
        f"{site_nav(active=active, prefix=prefix)}\n"
        f"<div class='{cls}'>\n"
        f"{body}\n"
        f"<footer class='site-foot'>Base address: <code>{SITE_BASE_URL}/</code> · "
        f"Generated from the repository; never edit pages by hand. · "
        f"<a href='{REPO_URL}'>Source repository</a></footer>\n"
        "</div>\n"
        f"{theme_toggle_script()}\n"
        "</body>\n"
        "</html>\n"
    )


def _tex_prose_to_html(tex: str) -> str:
    """Convert inline TeX ($...$, \\emph{...}, --, \\,) to HTML with \\(...\\) for MathJax."""
    txt = " ".join(tex.split())
    txt = re.sub(r"\\emph\{([^{}]*)\}", r"<em>\1</em>", txt)
    out: list[str] = []
    pos = 0
    for m in re.finditer(r"\$([^$]+)\$", txt):
        if m.start() > pos:
            seg = txt[pos:m.start()].replace("---", "—").replace("--", "–").replace(r"\,", " ")
            out.append(html.escape(seg))
        inner = m.group(1).replace(r"\,", " ")
        out.append(f"\\({html.escape(inner)}\\)")
        pos = m.end()
    if pos < len(txt):
        seg = txt[pos:].replace("---", "—").replace("--", "–").replace(r"\,", " ")
        out.append(html.escape(seg))
    return "".join(out).replace("&lt;em&gt;", "<em>").replace("&lt;/em&gt;", "</em>")


def _note_opening_html(root: str) -> str:
    note_path = os.path.join(root, "paper", "note.tex")
    if not os.path.isfile(note_path):
        return ""
    raw = open(note_path, encoding="utf-8").read()
    m = re.search(r"\\begin\{quote\}(?:\\small)?(.*?)\\end\{quote\}", raw, re.S)
    if not m:
        return ""
    return _tex_prose_to_html(m.group(1))


def _method_summary_lines(root: str, limit: int = 4) -> list[tuple[str, str]]:
    mp = os.path.join(root, "METHOD.md")
    if not os.path.isfile(mp):
        return []
    txt = open(mp, encoding="utf-8").read()
    out: list[tuple[str, str]] = []
    for m in re.finditer(r"^##\s+([^\n]+)\n+(.*?)(?=^##\s|\Z)", txt, re.M | re.S):
        heading = m.group(1).strip()
        if heading.lower().startswith("the code"):
            continue
        body_lines = []
        for ln in m.group(2).splitlines():
            s = ln.strip()
            if not s or s.startswith("|") or s.startswith("```"):
                continue
            s = re.sub(r"^[-*]\s+", "", s).replace("**", "").replace("`", "")
            body_lines.append(s)
            if "." in s:
                break
        sent = _first_sentence(" ".join(body_lines), max_len=190)
        if sent:
            out.append((heading, sent))
        if len(out) >= limit:
            break
    return out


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

    # 1. PDG rows (within error / within 1% -> reaches; off -> misses)
    for r in pdg.get("rows") or []:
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

        if not r.get("off") and r.get("status") in ("within error", "within 1%"):
            if r.get("pull") is not None and abs(float(r["pull"])) <= 1.0:
                err_txt = f"pull {float(r['pull']):+.2f}σ"
            elif r.get("rel_err") is not None:
                err_txt = f"rel. err {float(r['rel_err']) * 100:+.3f}%"
            else:
                err_txt = r["status"]
            metric = f"Predicted {pred_s}{unit} vs PDG {meas_s}{unit} ({err_txt})"
            reaches_measured.append(_make_card(
                cid=f"PDG:{r['key']}",
                group="measured",
                claim_text=r["name"],
                formula_latex=r.get("law") or "",
                metric_text=metric,
                badge=f"Compared with measurement · PDG ({r['status']})",
                badge_cls="badge-ok",
                proof_url=proof_url,
                proof_label=proof_label,
                words_href="status/pdg.html",
                words_label="PDG status",
                code_url=code_url,
                code_label=code_label,
                code_doc=code_doc,
                is_miss=False,
            ))
        elif r.get("off"):
            if r.get("is_limit"):
                miss_s = f"{float(r['miss']):.2f} dex below lower limit"
            else:
                miss_s = f"rel. err {float(r['rel_err']) * 100:+.1f}%"
            metric = f"Predicted {pred_s}{unit} vs PDG {meas_s}{unit} ({miss_s}) — {r.get('off_reason', '')}"
            misses_pdg.append(_make_card(
                cid=f"PDG:{r['key']}",
                group="pdg_off",
                claim_text=r["name"],
                formula_latex=r.get("law") or "",
                metric_text=metric,
                badge="Off · PDG",
                badge_cls="badge-warn",
                proof_url=proof_url,
                proof_label=proof_label,
                words_href="status/pdg.html",
                words_label="PDG status",
                code_url=code_url,
                code_label=code_label,
                code_doc=code_doc,
                is_miss=True,
            ))

    # 2. NIST atoms headline card
    nist_test = tests_by_spec.get("test_site_status.py::test_nist_status_matches_package")
    nist_proof_line = nist_test["lineno"] if nist_test else _find_symbol_line(root, "src/python/physics/tests/test_site_status.py", r"def\s+test_nist_status_matches_package")
    nist_med = f"{nist['median_rel_err'] * 100:.1f}%" if nist.get("median_rel_err") is not None else "n/a"
    nist_metric = (
        f"Hartree–Fock Z ≤ 18: median error {nist_med}, "
        f"{nist['hf_within_5pct']} of {nist['hf_covered_count']} within 5%; "
        f"ground configurations {nist['config_exact_count']} of {nist['config_covered_count']}"
    )
    hf_mod = "src/python/physics/atoms/field/hartree_fock.py"
    nist_eq = _extract_docstring_equation(root, hf_mod, "h =")
    reaches_measured.append(_make_card(
        cid="NIST",
        group="measured",
        claim_text=f"Atomic shells and first ionization energies: {nist_eq}" if nist_eq else "Atomic shells and first ionization energies",
        formula_latex="",
        metric_text=nist_metric,
        badge="Compared with measurement · NIST ASD",
        badge_cls="badge-ok",
        proof_url=f"{REPO_URL}/blob/main/src/python/physics/tests/test_site_status.py#L{nist_proof_line}",
        proof_label="test_nist_status_matches_package",
        words_href="status/nist.html",
        words_label="NIST status",
        code_url=f"{REPO_URL}/blob/main/{hf_mod}",
        code_label="physics/atoms/field/hartree_fock.py",
        code_doc=_module_docstring_sentence(root, hf_mod),
    ))

    # 3. IAEA nuclear chart headline card
    iaea_test_rel = "src/python/physics/tests/nuclei/test_chart.py"
    iaea_test_line = _find_symbol_line(root, iaea_test_rel, r"^def\s+test_")
    iaea_mod = "src/python/physics/nuclei/chart.py"
    iaea_eq = _extract_docstring_equation(root, iaea_mod, "B(Z, N) =")
    iaea_metric = (
        f"RMS {iaea['rms_MeV']:.3f} MeV across {iaea['measured_count']} measured nuclides; "
        f"{iaea['within_1pct_count']} of {iaea['measured_count']} ({iaea['within_1pct_frac'] * 100:.1f}%) within 1% "
        f"(median rel. error {iaea['median_rel_err'] * 100:.3f}%)"
    )
    reaches_measured.append(_make_card(
        cid="IAEA",
        group="measured",
        claim_text=f"Nuclear ground-state binding chart: {iaea_eq}" if iaea_eq else "Nuclear ground-state binding chart",
        formula_latex="",
        metric_text=iaea_metric,
        badge="Compared with measurement · IAEA LiveChart",
        badge_cls="badge-ok",
        proof_url=f"{REPO_URL}/blob/main/{iaea_test_rel}#L{iaea_test_line}",
        proof_label="test_chart.py",
        words_href="status/iaea.html",
        words_label="IAEA status",
        code_url=f"{REPO_URL}/blob/main/{iaea_mod}",
        code_label="physics/nuclei/chart.py",
        code_doc=_module_docstring_sentence(root, iaea_mod),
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
            words_href = f"book.html#{sec}"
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
            badge="Lean proof · whole law",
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
            badge, badge_cls = "Computed and tested", "badge-ok"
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
            badge, badge_cls = "Computed (run)", "badge"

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
                badge=f"{badge} · established target",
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
                badge=f"{st.capitalize()} · established target",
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
    miss_test = tests_by_spec.get("particles/test_pdg_views.py::test_what_stays_missing_says_why")
    miss_line = miss_test["lineno"] if miss_test else _find_symbol_line(root, "src/python/physics/tests/particles/test_pdg_views.py", r"def\s+test_what_stays_missing_says_why")
    miss_doc = (miss_test["doc"] if miss_test else "") or _module_docstring_sentence(root, "src/python/physics/particles/pdg_views.py")
    mr_line = _find_symbol_line(root, "src/python/physics/particles/pdg_views.py", r"MISSING_REASON")
    for m in pdg.get("missing") or []:
        misses_missing.append(_make_card(
            cid=m["pdgid"],
            group="no_route",
            claim_text=m["name"],
            formula_latex="",
            metric_text=m.get("missing_reason") or "",
            badge="No route yet · PDG",
            badge_cls="badge-warn",
            proof_url=f"{REPO_URL}/blob/main/src/python/physics/tests/particles/test_pdg_views.py#L{miss_line}",
            proof_label="test_what_stays_missing_says_why",
            words_href="status/pdg.html",
            words_label="PDG status",
            code_url=f"{REPO_URL}/blob/main/src/python/physics/particles/pdg_views.py#L{mr_line}",
            code_label="physics/particles/pdg_views.py",
            code_doc=miss_doc,
            is_miss=True,
        ))

    return {
        "note_opening_html": _note_opening_html(root),
        "method_lines": _method_summary_lines(root, limit=4),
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
    return (
        f"<li class='{cls}' id='card-{html.escape(card['id'])}'>"
        f"<div class='entry-head'><span class='entry-claim'>{html.escape(card['claim'])}</span>"
        f"<span class='entry-id'>{html.escape(card['id'])}</span>"
        f"<span class='badge {html.escape(card['badge_cls'])}'>{html.escape(card['badge'])}</span></div>"
        f"{formula_html}"
        f"{metric_html}"
        f"<p class='entry-links'>"
        f"<a class='sc-link' href='{html.escape(card['proof_url'])}'>Proof</a> <span class='entry-ref'><code>{html.escape(card['proof_label'])}</code></span> · "
        f"<a class='sc-link' href='{html.escape(card['words_href'])}'>Words</a> <span class='entry-ref'>{html.escape(card['words_label'])}</span> · "
        f"<a class='sc-link' href='{html.escape(card['code_url'])}'>Code</a> <span class='entry-ref'><code>{html.escape(card['code_label'])}</code></span>"
        f"</p>"
        f"<p class='entry-doc'>{html.escape(card['code_doc'])}</p>"
        f"</li>"
    )


def build_index(root: str, site_dir: str) -> None:
    data = build_homepage_data(root, site_dir)
    counts = data["counts"]
    ver = site_version(root)
    has_holo = os.path.isdir(os.path.join(root, "holodeck"))
    has_questions = os.path.isfile(os.path.join(root, "paper", "questions.tex"))
    has_method = os.path.isfile(os.path.join(root, "METHOD.md"))
    has_made = os.path.isfile(os.path.join(root, "HOW-IT-WAS-MADE.md"))
    has_hypercube = os.path.isfile(os.path.join(root, "sheets", "hypercube.html"))

    quick_links = [
        "<a href='note.html'>Note</a>",
        "<a href='letter.html'>Letter</a>",
        "<a href='article.html'>Article</a>",
        "<a href='book.html'>Book</a>",
    ]
    if has_questions:
        quick_links.append("<a href='questions.html'>Questions</a>")
    if has_method:
        quick_links.append("<a href='method.html'>Method</a>")
        quick_links.append("<a href='method.html#code'>Code</a>")
    if os.path.isfile(os.path.join(root, "tools", "build_feynman_page.py")):
        quick_links.append("<a href='feynman.html'>Feynman diagrams</a>")
    if has_made:
        quick_links.append("<a href='how-it-was-made.html'>How it was made</a>")
    if has_holo:
        quick_links.append("<a href='holodeck/index.html'>Holodeck</a>")
    quick_links.append("<a href='two_stars.html'>Two stars</a>")
    if os.path.isfile(os.path.join(root, "sheets", "cheatsheet-unskewed.pdf")):
        quick_links.append("<a href='sheets/cheatsheet-unskewed.pdf'>Unskewed cheat sheet</a>")
    if has_hypercube:
        quick_links.append("<a href='sheets/hypercube.html'>Hypercube</a>")
    quick_links.extend([
        "<a href='sheets/index.html'>Sheets</a>",
        "<a href='status/index.html'>Status</a>",
        "<a href='one-map.html'>Map</a>",
        "<a href='claims/index.html'>Claims</a>",
    ])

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

    reaches_measured_html = "".join(_render_card(c) for c in data["reaches_measured"])
    reaches_lean_html = "".join(_render_card(c) for c in data["reaches_lean"])
    reaches_est_html = "".join(_render_card(c) for c in data["reaches_established"])

    misses_pdg_html = "".join(_render_card(c) for c in data["misses_pdg"])
    misses_est_html = "".join(_render_card(c) for c in data["misses_established"])
    misses_missing_html = "".join(_render_card(c) for c in data["misses_missing"])

    method_items_html = "".join(
        f"<li class='method-item'><h3>{html.escape(h)}</h3><p>{html.escape(s)}</p></li>"
        for h, s in data["method_lines"]
    )

    open_sub = f"debts {counts['open_debts']}, questions {counts['open_questions']}, leads {counts['open_leads']}"
    if counts["open_other"] > 0:
        open_sub += f", other {counts['open_other']}"

    body = f"""
<header class="hero">
  <h1>{html.escape(SITE_TITLE)}</h1>
  <p class="lead">{html.escape(SITE_SUBTITLE)}</p>
  <p class="home-lead">{data['note_opening_html']}</p>
  <p class="meta-line">Version <code>{html.escape(ver)}</code> · Unreviewed work in progress · <a href="{SITE_BASE_URL}/"><code>{SITE_BASE_URL}/</code></a></p>
  <div class="quick-links">{' · '.join(quick_links)}</div>
</header>

<section id="reaches">
  <h2><span class="num">1</span> What it reaches</h2>
  <p class="sec-note">Every entry below is built directly from the registry, the Lean proofs, the tests, and the measured comparison tables — each with a link to its proof, its text, and its code.</p>

  <h3><span class="num">1.1</span> Compared with measurement (PDG, NIST, IAEA)</h3>
  <ol class="result-list">{reaches_measured_html}</ol>

  <h3><span class="num">1.2</span> Named laws proven whole in Lean ({len(data['reaches_lean'])})</h3>
  <ol class="result-list">{reaches_lean_html}</ol>

  <h3><span class="num">1.3</span> Established targets reached ({len(data['reaches_established'])} filled)</h3>
  <ol class="result-list">{reaches_est_html}</ol>
</section>

<section id="misses">
  <h2><span class="num">2</span> What it misses</h2>
  <p class="sec-note">Nothing is dropped for missing: off rows on the PDG list, broken or different established targets, and headline quantities with no route yet.</p>

  <h3><span class="num">2.1</span> Off on the PDG list ({len(data['misses_pdg'])})</h3>
  <ol class="result-list">{misses_pdg_html}</ol>

  <h3><span class="num">2.2</span> Broken and different established targets ({len(data['misses_established'])})</h3>
  <ol class="result-list">{misses_est_html}</ol>

  <h3><span class="num">2.3</span> No route yet ({len(data['misses_missing'])})</h3>
  <ol class="result-list">{misses_missing_html}</ol>
</section>

<section id="method">
  <h2><span class="num">3</span> How we work</h2>
  <ol class="method-list">{method_items_html}</ol>
  <p class="meta-line"><a href="method.html">Method</a> · <a href="method.html#code">Code</a> · <a href="feynman.html">Feynman diagrams</a> · <a href="paper/index.html">Download PDFs</a></p>
</section>

<section class="counts-foot" id="counts" aria-label="Registry counts">
  <strong>Registry counts:</strong> {counts['total']} records ({counts['proven']} proven in Lean, {counts['computed']} computed) ·
  {counts['putin']} put in (<code>physics.config</code>) ·
  {counts['open']} open items (all sections: {open_sub}) ·
  {counts['sections']} book sections ·
  {counts['established']} established targets ({counts['est_filled']} filled, {counts['est_part']} part).
  Full tables and trends: <a href="status/index.html">Status overview</a> · <a href="status/iaea.html">IAEA nuclei</a> ·
  <a href="status/nist.html">NIST atoms</a> · <a href="status/pdg.html">PDG</a> · <a href="s/index.html">Book sections</a>.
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
    return re.sub(r"\bropes?\b", _rope, text, flags=re.I)


def build_section_stubs(root: str, site_dir: str) -> int:
    headlines = json.load(open(os.path.join(root, "registry", "headlines.json"), encoding="utf-8"))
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
        target_rel = f"../book.html#{key}"
        canon = f"{SITE_BASE_URL}/book.html#{key}"
        stub = redirect_stub_html(target_rel, canon, f"{title} — {SITE_TITLE}", f"book section: {title}")
        with open(os.path.join(s_dir, f"{key}.html"), "w", encoding="utf-8") as f:
            f.write(stub)
        count += 1

    parts_html = [
        "<h1>Book sections</h1>",
        breadcrumb([("Read", "../note.html"), ("Book", "../book.html")], "Book sections"),
        f"<p>{count} immovable section addresses (<code>/s/&lt;key&gt;.html</code>), each forwarding to its place in <a href='../book.html'>the book</a>.</p>",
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
                f"<td><a href='../book.html#{html.escape(key)}'>{html.escape(title)}</a></td>"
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


def build_holodeck_placeholder(root: str, site_dir: str) -> None:
    if os.path.isdir(os.path.join(root, "holodeck")):
        return
    hdir = os.path.join(site_dir, "holodeck")
    os.makedirs(hdir, exist_ok=True)
    body = f"""
<h1>See: the holodeck</h1>
{section_line("see", "holodeck", prefix="../")}
<div class="panel">
  <p><span class="badge">Placeholder</span> The layered interactive scenes (<code>holodeck/</code>) enter the repository in the next step of the site plan.</p>
  <p>Meanwhile you can browse the papers under <a href="../note.html">Read</a>, the cheat sheets under <a href="../sheets/index.html">Sheets</a>,
  the data comparisons under <a href="../status/index.html">Status</a>, and the <a href="../two_stars.html">two-star simulation</a>.</p>
</div>
"""
    with open(os.path.join(hdir, "index.html"), "w", encoding="utf-8") as f:
        f.write(render_shell(f"See: the holodeck — {SITE_TITLE}", active="see", body=body, prefix="../", narrow=True))


def build_paper_index_fallback(root: str, site_dir: str) -> None:
    pdir = os.path.join(site_dir, "paper")
    os.makedirs(pdir, exist_ok=True)
    idx = os.path.join(pdir, "index.html")
    if os.path.isfile(idx) and "class='sitenav'" in open(idx, encoding="utf-8").read():
        return
    # CI's job papers writes a bare listing (no menu) as paper/index.html; it is replaced here by the site's page,
    # which lists the same named PDFs, so every page of the site carries the one menu.
    ver = site_version(root)
    levels = [("note", "Note"), ("letter", "Letter"), ("article", "Article"), ("book", "Book"), ("questions", "Questions")]
    rows = []
    for slug, label in levels:
        pdf_plain = f"{slug}.pdf"
        named = sorted(glob.glob(os.path.join(pdir, f"Exceptional-Universe-{label}-*.pdf")))
        if named:
            pdf_link = f"<a href='{html.escape(os.path.basename(named[-1]))}'>PDF ({html.escape(ver)})</a>"
        elif os.path.isfile(os.path.join(pdir, pdf_plain)):
            pdf_link = f"<a href='{pdf_plain}'>PDF</a>"
        else:
            pdf_link = f"<a href='{REPO_URL}/releases/latest/download/Exceptional-Universe-{label}.pdf'>PDF (latest release)</a>"
        rows.append(f"<li><a href='../{slug}.html'><b>{label}</b> (web page)</a> · {pdf_link}</li>")
    body = (
        f"<h1>{html.escape(SITE_TITLE)}: the papers</h1>"
        f"{breadcrumb([('Read', '../note.html')], 'PDFs')}"
        f"<p>Version <code>{html.escape(ver)}</code>. Older versions are attached to <a href='{REPO_URL}/releases'>GitHub releases</a>.</p>"
        f"<ul>{''.join(rows)}</ul>"
    )
    with open(idx, "w", encoding="utf-8") as f:
        f.write(render_shell(f"{SITE_TITLE}: the papers", active="read", body=body, prefix="../", narrow=True))


# Pages copied in whole by tools/build_site.sh (made elsewhere, self-contained): the menu is put in here.
# (address in site/, fixed bar?, the page's own CSS to move its fixed parts below the bar)
FRAMED_PAGES = (
    ("holodeck/index.html", False, ""),   # made by holodeck/build_index.py, when the holodeck is in the tree
    ("two_stars.html", True, "#ui{top:calc(var(--sn-h) + 12px)} #ui .subnav{margin:0 0 8px;font-size:12px}"),
)


def frame_copied_pages(site_dir: str) -> int:
    n = 0
    for rel, fixed, css in FRAMED_PAGES:
        path = os.path.join(site_dir, rel)
        if not os.path.isfile(path):
            continue
        raw = open(path, encoding="utf-8").read()
        if "class='sitenav'" in raw:
            continue
        if rel == "two_stars.html":
            raw = raw.replace("</h1>", "</h1>" + section_line("see", "two-stars", prefix=""), 1)
        elif rel == "holodeck/index.html":
            raw = raw.replace("</h1>", "</h1>\n" + section_line("see", "holodeck", prefix="../"), 1)
        raw = insert_site_nav(raw, active=nav_section_for(rel), prefix=nav_prefix_for(rel), fixed=fixed, extra_css=css)
        with open(path, "w", encoding="utf-8") as f:
            f.write(raw)
        n += 1
    # Canonicalize sims/run1893/two_stars.html as a redirect stub to two_stars.html
    sim_dir = os.path.join(site_dir, "sims", "run1893")
    os.makedirs(sim_dir, exist_ok=True)
    with open(os.path.join(sim_dir, "two_stars.html"), "w", encoding="utf-8") as f:
        f.write(redirect_stub_html("../../two_stars.html", f"{SITE_BASE_URL}/two_stars.html", "Two stars below the limit", "Two stars"))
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
    build_holodeck_placeholder(root, site_dir)
    build_paper_index_fallback(root, site_dir)
    frame_copied_pages(site_dir)
    print(f"build_site_pages: index.html, {n_sec} section stubs in s/, {n_red} redirects")
    return 0


if __name__ == "__main__":
    sys.exit(main())
