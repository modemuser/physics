#!/usr/bin/env python3
"""Build site/sheets/ from physics.cheatsheet (read-only) and copy built PDFs / sheets/nist.html / sheets/hypercube.html.

Never modifies physics/cheatsheet.py, tools/cheatsheet.py, sheets/nist.html, or sheets/hypercube.html (tools/hypercube.py
writes it; the site's copy gets the site title and nav).
"""
from __future__ import annotations

import argparse
import html
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

from physics import cheatsheet as C  # noqa: E402
from site_common import (  # noqa: E402
    REPO_URL,
    SITE_BASE_URL,
    SITE_TITLE,
    insert_site_nav,
    section_line,
    site_head_scripts,
    site_nav,
    site_version,
    theme_toggle_script,
)

MATHJAX_HEAD = (
    "<script>window.MathJax = { tex: { inlineMath: [['$', '$'], ['\\\\(', '\\\\)']] } };</script>\n"
    "<script id='MathJax-script' async src='https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js'></script>\n"
)
RECORD_LINK_RE = re.compile(r"^(CRY-\d+)$")


def _text_to_html(part: str) -> str:
    part = part.replace(r'\"o', "ö").replace(r'\"a', "ä").replace(r'\"u', "ü")
    part = part.replace(r"\'", "'").replace(r"\.", ".")
    part = part.replace(r"\_", "_")
    part = part.replace("---", "—").replace("--", "–")
    return html.escape(part)


def cell_to_html(latex: str) -> str:
    """Convert cell text with $...$ math to HTML while preserving math for MathJax (a pointer \\fn{...} filled)."""
    latex = C.fill(latex)
    out: list[str] = []
    pos = 0
    for m in re.finditer(r"\$[^$]+\$", latex):
        if m.start() > pos:
            out.append(_text_to_html(latex[pos:m.start()]))
        out.append(html.escape(m.group(0)))
        pos = m.end()
    if pos < len(latex):
        out.append(_text_to_html(latex[pos:]))
    return "".join(out)


def tag_html(src: str) -> str:
    tag = C._tag(src).replace(r"\_", "_")  # noqa: SLF001
    if RECORD_LINK_RE.fullmatch(tag):
        return f"<a href='../claims/{tag}.html'>{tag}</a>"
    return html.escape(tag)


def render_page(title: str, body: str, mathjax: bool = True) -> str:
    mj = MATHJAX_HEAD if mathjax else ""
    return (
        "<!DOCTYPE html>\n"
        "<html lang='en'>\n"
        "<head>\n"
        "<meta charset='utf-8'>\n"
        "<meta name='viewport' content='width=device-width, initial-scale=1'>\n"
        f"<title>{html.escape(title)}</title>\n"
        f"{site_head_scripts()}\n"
        "<link rel='stylesheet' href='../site.css'>\n"
        f"{mj}"
        "</head>\n"
        "<body>\n"
        f"{site_nav(active='sheets', prefix='../')}\n"
        "<div class='site-wrap'>\n"
        f"{body}\n"
        f"<footer class='site-foot'>Generated from <code>physics.cheatsheet</code> by <code>tools/build_sheets.py</code>. "
        f"Cells live once in the package. · <a href='{REPO_URL}'>Source repository</a></footer>\n"
        "</div>\n"
        f"{theme_toggle_script()}\n"
        "</body>\n"
        "</html>\n"
    )


def render_series_html() -> str:
    cols = [c[0] for c in C.SERIES_COLUMNS]
    head_cells = "".join(
        f"<th>{html.escape(c[1])}<br><span class='meta-line'>{_text_to_html(c[2])}</span></th>"
        for c in C.SERIES_COLUMNS
    )
    rows_html = [f"<tr><th class='rowhead'>Storey</th>{head_cells}</tr>"]
    for title, ns in C.SERIES_GROUPS:
        rows_html.append(f"<tr class='band'><th colspan='{len(cols) + 1}'>{_text_to_html(title)}</th></tr>")
        for n in ns:
            tds = []
            for c in cols:
                x = C.SERIES[n].get(c)
                if x is None:
                    tds.append("<td class='open'><span class='meta-line'>·</span></td>")
                elif x[0] == C.NA:
                    tds.append(f"<td class='na'>—<span class='src'>{tag_html(x[1])}</span></td>")
                elif c == "name":
                    tds.append(f"<td><em>{_text_to_html(x[0])}</em></td>")
                else:
                    tds.append(f"<td>{cell_to_html(x[0])}<span class='src'>{tag_html(x[1])}</span></td>")
            rows_html.append(f"<tr><th class='rowhead'>$E_{{{n}}}$</th>{''.join(tds)}</tr>")
    return f"<div class='sheet-scroll'><table class='sheet'>{''.join(rows_html)}</table></div>"


def render_layer_table_html(rows: dict, groups: tuple = (), ties: bool = False) -> str:
    cols = C.COLUMNS
    group_hdr = "".join(f"<th colspan='{n}'>{_text_to_html(t)}</th>" for t, n in C.GROUPS)
    col_hdr = "".join(
        f"<th>{html.escape(c[1])}<br><span class='meta-line'>{_text_to_html(c[2])}</span></th>"
        for c in cols
    )
    extra_top = "<th></th>" if ties else ""
    extra_sub = "<th>ties</th>" if ties else ""
    out = [
        f"<tr><th class='rowhead'></th>{group_hdr}{extra_top}</tr>",
        f"<tr><th class='rowhead'></th>{col_hdr}{extra_sub}</tr>",
    ]
    starts = {rs[0]: t for t, rs in groups}
    ncols = len(cols) + 1 + (1 if ties else 0)
    for name, row in rows.items():
        if name in starts:
            out.append(f"<tr class='band'><th colspan='{ncols}'>{_text_to_html(starts[name])}</th></tr>")
        tds = []
        for col_key, _, _ in cols:
            x = row.get(col_key)
            if x is None:
                tds.append("<td class='open'><span class='meta-line'>·</span></td>")
            elif x[0] == C.NA:
                tds.append(f"<td class='na'>—<span class='src'>{tag_html(x[1])}</span></td>")
            else:
                tds.append(f"<td>{cell_to_html(x[0])}<span class='src'>{tag_html(x[1])}</span></td>")
        if ties:
            tds.append(f"<td><span class='meta-line'>{html.escape(', '.join(row['ties']))}</span></td>")
        out.append(f"<tr><th class='rowhead'>{cell_to_html(name)}</th>{''.join(tds)}</tr>")
    return f"<div class='sheet-scroll'><table class='sheet'>{''.join(out)}</table></div>"


def build_cheatsheet_html() -> str:
    parts = [
        "<div class='title-row'><h1>Holon theory: the A3 cheat sheets</h1>"
        "<a class='page-action' href='cheatsheet.pdf'>PDF of this page</a></div>",
        section_line("sheets", "cheatsheet", prefix="../"),
        "<p>Four tables generated directly from <code>physics.cheatsheet</code>.</p>",
        "<h2>1. The E series (E0–E16)</h2>",
        render_series_html(),
        "<h2>2. Concepts by layer</h2>",
        render_layer_table_html(C.ROWS, groups=C.ROW_GROUPS),
        "<h2>3. Things by layer</h2>",
        render_layer_table_html(C.THINGS),
        "<h2>4. Constants and rates</h2>",
        render_layer_table_html(C.CONSTANTS, groups=C.CONSTANT_GROUPS, ties=True),
    ]
    return render_page(f"Cheat sheets — {SITE_TITLE}", "\n".join(parts))


def _pop_html(col_key: str, consts: str) -> str:
    if not consts:
        return ""
    items = []
    for p in consts.split(", "):
        rendered = cell_to_html(p)
        if (col_key, p) in C.pops():
            items.append(f"<strong>{rendered}</strong>")
        else:
            items.append(rendered)
    return ", ".join(items)


def build_big_html() -> str:
    top_headers = []
    for n in range(17):
        k = len(C.LAYERS_AT.get(n, (0,)))
        top_headers.append(f"<th colspan='{k}'>$E_{{{n}}}$</th>")
    top_headers.append(f"<th colspan='{len(C.VIEWS)}'>standard physics</th>")

    sub_headers = [f"<th><em>{html.escape(lab)}</em></th>" for _, _, lab in C.BIG_COLUMNS]
    rows_html = [
        f"<tr><th class='rowhead'>Storey</th>{''.join(top_headers)}</tr>",
        f"<tr><th class='rowhead'>Layer</th>{''.join(sub_headers)}</tr>",
    ]
    ncols = len(C.BIG_COLUMNS) + 1
    for title, names in C.BIG_GROUPS:
        rows_html.append(f"<tr class='band'><th colspan='{ncols}'>{_text_to_html(title)}</th></tr>")
        for name in names:
            tds = []
            for k, n, _ in C.BIG_COLUMNS:
                c = C.big_cell(name, k, n)
                if c is None:
                    tds.append("<td class='open'></td>")
                elif c[0] == "---" and not c[1]:
                    tds.append("<td class='na'>—</td>")
                else:
                    math_h = cell_to_html(c[0]) if c[0] else ""
                    const_h = f"<span class='consts'>{_pop_html(k, c[1])}</span>" if c[1] else ""
                    tds.append(f"<td>{math_h}{const_h}</td>")
            label = C.BIG_LABEL.get(name, name)
            rows_html.append(f"<tr><th class='rowhead'>{cell_to_html(label)}</th>{''.join(tds)}</tr>")

    body = (
        "<div class='title-row'><h1>The big sheet: E<sub>0</sub> to E<sub>16</sub> and standard physics</h1>"
        "<a class='page-action' href='cheatsheet-big.pdf'>PDF of this page</a></div>"
        + section_line("sheets", "cheatsheet-big", prefix="../")
        + "<p>Black: the mathematics. Blue: the constants (bold where one is born or storeys meet). "
        "Grey: open. — cannot be. <sup>†</sup> put in.</p>"
        f"<div class='sheet-scroll'><table class='sheet'>{''.join(rows_html)}</table></div>"
    )
    return render_page(f"The big sheet (E0–E16) — {SITE_TITLE}", body)


def collect_sheet_stats() -> dict:
    tables = {}
    for name, rows in (("series", C.SERIES), ("concepts", C.ROWS), ("things", C.THINGS), ("constants", C.CONSTANTS)):
        cells = [c for r in rows.values() for k, c in r.items() if k != "ties"]
        na = sum(c is not None and c[0] == C.NA for c in cells)
        filled = sum(c is not None for c in cells) - na
        open_c = sum(c is None for c in cells)
        tables[name] = {"rows": len(rows), "filled": filled, "open": open_c, "na": na}

    big_rows = [r for _, rs in C.BIG_GROUPS for r in rs]
    big_filled = sum(C.big_cell(r, k, n) is not None for r in big_rows for k, n, _ in C.BIG_COLUMNS)
    big_total = len(big_rows) * len(C.BIG_COLUMNS)
    return {
        "tables": tables,
        "big": {"rows": len(big_rows), "columns": len(C.BIG_COLUMNS), "filled": big_filled, "total": big_total},
    }


def copy_or_compile_pdfs(root: str, out_dir: str) -> dict[str, bool]:
    src_dir = os.path.join(root, "sheets")
    avail = {}
    need_compile = []
    for name in ("cheatsheet.pdf", "cheatsheet-big.pdf", "cheatsheet-unskewed.pdf",
                 "machine.pdf", "views.pdf", "rotation.pdf"):
        src = os.path.join(src_dir, name)
        dst = os.path.join(out_dir, name)
        if os.path.isfile(src):
            shutil.copy2(src, dst)
            avail[name] = True
        else:
            if name in ("cheatsheet.pdf", "cheatsheet-big.pdf"):
                need_compile.append(name)
            avail[name] = False

    if need_compile and shutil.which("tectonic"):
        with tempfile.TemporaryDirectory() as td:
            if "cheatsheet.pdf" in need_compile:
                tex = os.path.join(td, "cheatsheet.tex")
                open(tex, "w", encoding="utf-8").write(C.render())
                subprocess.run(["tectonic", "-X", "compile", "cheatsheet.tex"], cwd=td, check=True, capture_output=True)
                shutil.copy2(os.path.join(td, "cheatsheet.pdf"), os.path.join(out_dir, "cheatsheet.pdf"))
                avail["cheatsheet.pdf"] = True
            if "cheatsheet-big.pdf" in need_compile:
                tex = os.path.join(td, "cheatsheet-big.tex")
                open(tex, "w", encoding="utf-8").write(C.render_big())
                subprocess.run(["tectonic", "-X", "compile", "cheatsheet-big.tex"], cwd=td, check=True, capture_output=True)
                shutil.copy2(os.path.join(td, "cheatsheet-big.pdf"), os.path.join(out_dir, "cheatsheet-big.pdf"))
                avail["cheatsheet-big.pdf"] = True
    return avail


def build_pdg_placeholder_html(has_pdg_json: bool = False) -> str:
    data_note = " (<a href='pdg.json'>pdg.json</a>)" if has_pdg_json else ""
    body = (
        "<header class='hero'>"
        "<h1>PDG particles sheet</h1>"
        f"{section_line('sheets', 'pdg-sheet', prefix='../')}"
        "<p class='lead'>Summary table slot for Particle Data Group comparisons, linked from the <a href='nist.html'>Periodic sheet</a>.</p>"
        "</header>"
        "<section class='panel'>"
        "<p>Live PDG comparisons and coverage live on the <a href='../status/pdg.html'>PDG status page</a>"
        f"{data_note}. Also see the <a href='nist.html'>Periodic sheet</a>, "
        "the <a href='cheatsheet.html'>A3 sheets</a>, and <a href='index.html'>Overview</a>.</p>"
        "</section>"
    )
    return render_page(f"PDG sheet — {SITE_TITLE}", body, mathjax=False)


HYPERCUBE_BLURB = ("The cube of physics: the units' four directions as a tesseract; "
                   "turn it to see each law on its edge or face.")
def _follow_site_theme(raw: str) -> str:
    """A page whose palette follows only the system theme (@media (prefers-color-scheme: dark) { :root { ... } }) made
    to follow the site's theme button as well: data-theme on <html> wins over the system."""
    m = re.search(r"@media \(prefers-color-scheme: dark\) \{\s*:root \{(.*?)\}\s*\}", raw, re.S)
    if not m:
        return raw
    dark = m.group(1)
    rule = ("@media (prefers-color-scheme: dark) {\n  :root:not([data-theme=\"light\"]) {" + dark + "}\n}\n"
            ":root[data-theme=\"dark\"] {" + dark + "}")
    return raw[:m.start()] + rule + raw[m.end():]


def publish_hypercube_html(raw: str) -> str:
    """sheets/hypercube.html (written by tools/hypercube.py, self-contained) with the site's title and menu put in, and
    its palette following the menu's theme button; the page's own content is not touched."""
    if SITE_TITLE not in raw:
        raw = re.sub(
            r"<title>(.*?)</title>",
            lambda m: f"<title>{m.group(1)} — {html.escape(SITE_TITLE)}</title>",
            raw,
            count=1,
        )
    raw = raw.replace("</h1>", "</h1>\n" + section_line("sheets", "hypercube", prefix="../"), 1)
    return insert_site_nav(_follow_site_theme(raw), active="sheets", prefix="../")


# The NIST sheet is a light page (its colours are fixed in its SVG): it sits on the site's background under the site's
# menu and Status section line, using the house typography and hairline rules with the wide SVG inside .sheet-scroll.
NIST_FRAME_CSS = (
    "body{margin:0;padding:0 1.2rem 3rem;background:var(--sn-bg);color:var(--sn-fg);font:16px/1.55 var(--font-body,'Latin Modern Roman',Georgia,serif)}"
    ".nistwrap{margin:1.5rem auto;max-width:72rem;padding:1rem 1.25rem;color:#1b1b1b;background:#fbfbf8;"
    "border-top:1px solid var(--sn-line);border-bottom:1px solid var(--sn-line)}"
    ".nistwrap h1{font-family:var(--font-head,'Latin Modern Roman',Georgia,serif);margin:.2rem 0 .35rem}"
    ".nistwrap .sheet-scroll{overflow-x:auto;max-width:100%;border:1px solid #dcd8cf;background:#fbfbf8;margin-top:.75rem}"
    ".nistwrap .sheet-scroll svg{display:block}"
)


def publish_nist_html(raw: str) -> str:
    """sheets/nist.html with the site's title, menu, and Status section line put in."""
    if SITE_TITLE not in raw:
        raw = re.sub(
            r"<title>(.*?)</title>",
            lambda m: f"<title>{m.group(1)} — {html.escape(SITE_TITLE)}</title>",
            raw,
            count=1,
        )
    # its own body rule becomes the container's; drop its fixed font override
    raw = re.sub(r"(?m)^body\{[^\n]*\}", ".nistwrap{}", raw, count=1)
    # remove its old custom link line and place Status's section line under the title
    raw = re.sub(r"<p style=\"font-size:13px\">.*?</p>\s*", "", raw, count=1, flags=re.S)
    raw = raw.replace("</h1>", "</h1>\n" + section_line("status", "nist-sheet", prefix="../"), 1)
    raw = re.sub(r'(<svg width="1058".*?</svg>)', r"<div class='sheet-scroll'>\1</div>", raw, count=1, flags=re.S)
    if not re.search(r"<body[^>]*>", raw):
        k = raw.index("</style>") + len("</style>")
        raw = raw[:k] + "\n<body>\n<div class='nistwrap'>" + raw[k:] + "\n</div>\n</body>\n"
    else:
        raw = re.sub(r"<body[^>]*>", lambda mm: mm.group(0) + "\n<div class='nistwrap'>", raw, count=1)
        raw = raw.replace("</body>", "</div>\n</body>", 1)
    return insert_site_nav(raw, active="status", prefix="../", extra_css=NIST_FRAME_CSS)


def build_index(stats: dict, pdfs: dict[str, bool], has_nist: bool, has_pdg: bool, ver: str,
                has_hypercube: bool = False, has_pdg_json: bool = False, has_nist_json: bool = False) -> str:
    t = stats["tables"]
    big = stats["big"]
    nist_card = (
        "<article class='door'><h2>NIST elements sheet</h2>"
        "<p>Periodic-table comparison of NIST ionization energies and ground configurations against <code>atoms.valence</code> and Hartree–Fock.</p>"
        "<div class='links'><a href='nist.html'>Open NIST sheet</a> · <a href='../status/nist.html'>NIST status chart</a></div></article>"
        if has_nist
        else "<article class='door'><h2>NIST elements sheet</h2>"
        "<p><span class='badge'>Slot</span> Plugs in automatically when <code>sheets/nist.html</code> is present in the tree.</p>"
        "<div class='links'><a href='../status/nist.html'>NIST status chart</a></div></article>"
    )
    pdg_json_link = " · <a href='pdg.json'>pdg.json</a>" if has_pdg_json else ""
    pdg_card = (
        "<article class='door'><h2>PDG particles sheet</h2>"
        "<p>Particle Data Group summary table linked from the NIST sheet.</p>"
        f"<div class='links'><a href='pdg.html'>Open PDG sheet</a> · <a href='../status/pdg.html'>PDG status page</a>{pdg_json_link}</div></article>"
        if has_pdg
        else "<article class='door'><h2>PDG particles sheet</h2>"
        "<p>Particle Data Group comparisons against <code>physics.particles.pdg_views</code>, linked from the NIST sheet.</p>"
        f"<div class='links'><a href='../status/pdg.html'>PDG status page</a> · <a href='pdg.html'>PDG sheet</a>{pdg_json_link}</div></article>"
    )
    hypercube_card = (
        "<article class='door'><h2>The hypercube</h2>"
        f"<p>{html.escape(HYPERCUBE_BLURB)}</p>"
        "<div class='links'><a href='hypercube.html'>Open the hypercube</a></div></article>"
        if has_hypercube else ""
    )
    unskew_links = []
    if pdfs.get("cheatsheet-unskewed.pdf"):
        unskew_links.append("<a href='cheatsheet-unskewed.pdf'>Bound PDF</a>")
    for part_pdf, part_label in (("machine.pdf", "Machine (2 pp.)"), ("views.pdf", "Views"), ("rotation.pdf", "Rotation")):
        if pdfs.get(part_pdf):
            unskew_links.append(f"<a href='{part_pdf}'>{part_label}</a>")
    unskew_links_html = " · ".join(unskew_links) if unskew_links else "<span class='meta-line'>PDFs not yet built</span>"
    p1 = " · <a href='cheatsheet.pdf'>Download PDF</a>" if pdfs.get("cheatsheet.pdf") else ""
    p2 = " · <a href='cheatsheet-big.pdf'>Download PDF</a>" if pdfs.get("cheatsheet-big.pdf") else ""
    data_links = ["<a href='sheets.json'>sheets.json</a>"]
    if has_nist_json:
        data_links.append("<a href='nist.json'>nist.json</a>")
    if has_pdg_json:
        data_links.append("<a href='pdg.json'>pdg.json</a>")
    body = f"""
<header class="hero">
  <h1>Sheets</h1>
  {section_line("sheets", "sheets-index", prefix="../")}
  <p class="lead">The unskewed cheat sheet drawn from the machine out, beside the textbook-facing tables from <code>physics.cheatsheet</code>.</p>
  <p class="meta-line">Version <code>{html.escape(ver)}</code> · <a href="{SITE_BASE_URL}/sheets/"><code>{SITE_BASE_URL}/sheets/</code></a> · Data: {' · '.join(data_links)}</p>
</header>

<section class="doors">
  <article class="door">
    <h2>The unskewed cheat sheet</h2>
    <p>The machine, the views, the rotation — drawn from the machine out: the storeys E<sub>0</sub>–E<sub>16</sub> without units (2 pages), the cube of theories, and the rotation into SI.</p>
    <div class="links">{unskew_links_html}</div>
  </article>

  <article class="door">
    <h2>A3 cheat sheets</h2>
    <p>The textbook-facing view — four tables: the E series ({t['series']['filled']} filled), concepts ({t['concepts']['filled']} filled, {t['concepts']['open']} open),
      things ({t['things']['filled']} filled, {t['things']['open']} open), and constants ({t['constants']['filled']} filled, {t['constants']['open']} open).</p>
    <div class="links"><a href="cheatsheet.html">View HTML</a>{p1}</div>
  </article>

  <article class="door">
    <h2>The big sheet (E<sub>0</sub>–E<sub>16</sub>)</h2>
    <p>The textbook-facing view from E<sub>0</sub> through E<sub>16</sub> into standard physics: {big['filled']} of {big['total']} cells filled.</p>
    <div class="links"><a href="cheatsheet-big.html">View HTML</a>{p2}</div>
  </article>

  {hypercube_card}

  {nist_card}

  {pdg_card}
</section>
"""
    return render_page(f"Sheets — {SITE_TITLE}", body, mathjax=False)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--root", default=ROOT)
    ap.add_argument("--out", default=None)
    a = ap.parse_args(argv)

    root = os.path.abspath(a.root)
    out_dir = os.path.abspath(a.out or os.path.join(root, "site", "sheets"))
    os.makedirs(out_dir, exist_ok=True)

    pdfs = copy_or_compile_pdfs(root, out_dir)

    nist_html = os.path.join(root, "sheets", "nist.html")
    has_nist = os.path.isfile(nist_html)
    if has_nist:
        raw_nist = open(nist_html, encoding="utf-8").read()
        with open(os.path.join(out_dir, "nist.html"), "w", encoding="utf-8") as f:
            f.write(publish_nist_html(raw_nist))
        for extra in ("nist.json", "nist.pdf"):
            ep = os.path.join(root, "sheets", extra)
            if os.path.isfile(ep):
                shutil.copy2(ep, os.path.join(out_dir, extra))

    hc_html = os.path.join(root, "sheets", "hypercube.html")
    has_hypercube = os.path.isfile(hc_html)
    if has_hypercube:
        with open(hc_html, encoding="utf-8") as f:
            raw_hc = f.read()
        with open(os.path.join(out_dir, "hypercube.html"), "w", encoding="utf-8") as f:
            f.write(publish_hypercube_html(raw_hc))

    pdg_json = os.path.join(root, "sheets", "pdg.json")
    has_pdg_json = os.path.isfile(pdg_json)
    if has_pdg_json:
        shutil.copy2(pdg_json, os.path.join(out_dir, "pdg.json"))

    pdg_html = os.path.join(root, "sheets", "pdg.html")
    has_pdg = os.path.isfile(pdg_html)
    if has_pdg:
        shutil.copy2(pdg_html, os.path.join(out_dir, "pdg.html"))
    else:
        with open(os.path.join(out_dir, "pdg.html"), "w", encoding="utf-8") as f:
            f.write(build_pdg_placeholder_html(has_pdg_json=has_pdg_json))

    with open(os.path.join(out_dir, "cheatsheet.html"), "w", encoding="utf-8") as f:
        f.write(build_cheatsheet_html())
    with open(os.path.join(out_dir, "cheatsheet-big.html"), "w", encoding="utf-8") as f:
        f.write(build_big_html())

    has_nist_json = os.path.isfile(os.path.join(out_dir, "nist.json"))
    stats = collect_sheet_stats()
    stats["pdfs"] = pdfs
    stats["has_nist"] = has_nist
    stats["has_nist_json"] = has_nist_json
    stats["has_pdg"] = has_pdg
    stats["has_pdg_json"] = has_pdg_json
    stats["has_hypercube"] = has_hypercube
    with open(os.path.join(out_dir, "sheets.json"), "w", encoding="utf-8") as f:
        json.dump(stats, f, indent=2, sort_keys=True)
        f.write("\n")

    with open(os.path.join(out_dir, "index.html"), "w", encoding="utf-8") as f:
        f.write(build_index(stats, pdfs, has_nist, has_pdg, site_version(root), has_hypercube,
                            has_pdg_json=has_pdg_json, has_nist_json=has_nist_json))

    print(
        f"build_sheets: wrote {out_dir} "
        f"(big {stats['big']['filled']}/{stats['big']['total']}, has_nist={has_nist})"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
