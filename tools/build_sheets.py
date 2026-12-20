#!/usr/bin/env python3
"""Build site/tables/ from physics.observer.sheets.cheatsheet (read-only) and copy built PDFs / sheets/nist.html.

Never modifies physics/observer/sheets/cheatsheet.py, tools/cheatsheet.py, or sheets/nist.html.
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

from physics.observer.sheets import cheatsheet as C  # noqa: E402
from site_common import (  # noqa: E402
    REPO_URL,
    SITE_TITLE,
    breadcrumb,
    insert_site_nav,
    section_line,
    site_head_scripts,
    site_nav,
    site_version,
    tex_text,
    theme_toggle_script,
)
from site_words import sw, sw_html  # noqa: E402

from site_common import MATHJAX_HEAD  # noqa: E402  (one setup of MathJax for every page)
RECORD_LINK_RE = re.compile(r"^(CRY-\d+)$")


def _text_to_html(part: str) -> str:
    return html.escape(tex_text(part))


def cell_to_html(latex: str) -> str:
    """Convert cell text with $...$ math to HTML while preserving math for MathJax 3 & 4 (a pointer \fn{...} filled)."""
    latex = C.fill(latex)
    out: list[str] = []
    pos = 0
    for m in re.finditer(r"(?<!\\)\$[^$]+?(?<!\\)\$", latex):
        if m.start() > pos:
            out.append(_text_to_html(latex[pos:m.start()]))
        inner = m.group(0)[1:-1]
        out.append(f"<span class='math inline'>\\({html.escape(inner)}\\)</span>")
        pos = m.end()
    if pos < len(latex):
        out.append(_text_to_html(latex[pos:]))
    return "".join(out)


def tag_html(src: str, claims_prefix: str = "../") -> str:
    tag = C._tag(src).replace(r"\_", "_")  # noqa: SLF001
    if RECORD_LINK_RE.fullmatch(tag):
        return f"<a href='{claims_prefix}claims/{tag}.html'>{tag}</a>"
    if tag == "established":
        return "observation"
    return html.escape(tag)


def tables_crumb(current: str) -> str:
    """An item page under Tables (the three sheets, the PDG sheet): Tools › Tables › this page (16 Dec)."""
    return breadcrumb([(sw("nav.tools"), "../visuals/index.html"), (sw("nav.tables"), "index.html")], current)


def render_page(title: str, body: str, mathjax: bool = True, subbar: str = "") -> str:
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
        "<link rel='stylesheet' href='../site.css'>\n"
        f"{mj}"
        "</head>\n"
        "<body>\n"
        f"{site_nav(active='tools', prefix='../')}\n"
        f"{sb}"
        "<div class='site-wrap'>\n"
        f"{body}\n"
        f"<footer class='site-foot'>{sw_html('sh.footer')} · <a href='{REPO_URL}'>{sw_html('nav.footer_repo')}</a></footer>\n"
        "</div>\n"
        f"{theme_toggle_script()}\n"
        "</body>\n"
        "</html>\n"
    )


def render_series_html(claims_prefix: str = "../") -> str:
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
                    tds.append(f"<td class='na'>—<span class='src'>{tag_html(x[1], claims_prefix)}</span></td>")
                elif c == "name":
                    tds.append(f"<td><em>{_text_to_html(x[0])}</em></td>")
                else:
                    tds.append(f"<td>{cell_to_html(x[0])}<span class='src'>{tag_html(x[1], claims_prefix)}</span></td>")
            rows_html.append(f"<tr><th class='rowhead'>{cell_to_html(f'$E_{{{n}}}$')}</th>{''.join(tds)}</tr>")
    return f"<div class='sheet-scroll'><table class='sheet'>{''.join(rows_html)}</table></div>"


def render_layer_table_html(rows: dict, groups: tuple = (), ties: bool = False, claims_prefix: str = "../") -> str:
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
                tds.append(f"<td class='na'>—<span class='src'>{tag_html(x[1], claims_prefix)}</span></td>")
            else:
                tds.append(f"<td>{cell_to_html(x[0])}<span class='src'>{tag_html(x[1], claims_prefix)}</span></td>")
        if ties:
            tds.append(f"<td><span class='meta-line'>{html.escape(', '.join(row['ties']))}</span></td>")
        out.append(f"<tr><th class='rowhead'>{cell_to_html(name)}</th>{''.join(tds)}</tr>")
    return f"<div class='sheet-scroll'><table class='sheet'>{''.join(out)}</table></div>"


def build_cheatsheet_html() -> str:
    parts = [
        f"<div class='title-row'><h1>{sw_html('sh.a3_page_title')}</h1>"
        f"<a class='page-action' href='cheatsheet.pdf'>{sw_html('nav.pdf_action')}</a></div>",
        tables_crumb(sw("nav.by_subject")),
        f"<p>{sw_html('sh.a3_page_lead')}</p>",
        f"<h2><span class='num'>1</span> {sw_html('sh.a3_s1')}</h2>",
        render_series_html(),
        f"<h2><span class='num'>2</span> {sw_html('sh.a3_s2')}</h2>",
        render_layer_table_html(C.ROWS, groups=C.ROW_GROUPS),
        f"<h2><span class='num'>3</span> {sw_html('sh.a3_s3')}</h2>",
        render_layer_table_html(C.THINGS),
        f"<h2><span class='num'>4</span> {sw_html('sh.a3_s4')}</h2>",
        render_layer_table_html(C.CONSTANTS, groups=C.CONSTANT_GROUPS, ties=True),
    ]
    return render_page(f"{sw('sh.a3_title')} — {SITE_TITLE}", "\n".join(parts), subbar="")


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


def render_big_sheet_table_html() -> str:
    top_headers = []
    for n in range(17):
        k = len(C.LAYERS_AT.get(n, (0,)))
        top_headers.append(f"<th colspan='{k}'>{cell_to_html(f'$E_{{{n}}}$')}</th>")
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
    return f"<table class='sheet'>{''.join(rows_html)}</table>"


def render_big_sheet_panzoom_html() -> str:
    """Wrap the wide Big Sheet in an interactive pan-and-zoom viewport with buttons, wheel zoom, and drag."""
    return (
        '<div class="big-sheet-pz">'
        '<div class="big-sheet-toolbar">'
        f'<button type="button" class="big-pz-out">{sw_html("sh.pz_zoom_out")}</button>'
        f'<button type="button" class="big-pz-in">{sw_html("sh.pz_zoom_in")}</button>'
        f'<button type="button" class="big-pz-reset">{sw_html("sh.pz_reset")}</button>'
        f'<button type="button" class="big-pz-fit">{sw_html("sh.pz_fit")}</button>'
        '<span class="big-pz-zoom">100%</span>'
        f'<span class="meta-line">{sw_html("sh.pz_hint")}</span>'
        '</div>'
        f'<div class="big-sheet-viewport" tabindex="0" aria-label="{sw_html("sh.pz_aria")}">'
        f'<div class="big-sheet-stage">{render_big_sheet_table_html()}</div>'
        '</div>'
        "<script>(function(){"
        "if(window.__euBigSheetPzInit)return;window.__euBigSheetPzInit=1;"
        "document.querySelectorAll('.big-sheet-pz').forEach(function(root){"
        "var vp=root.querySelector('.big-sheet-viewport'),st=root.querySelector('.big-sheet-stage'),zLbl=root.querySelector('.big-pz-zoom');"
        "if(!vp||!st)return;"
        "var s=1,tx=0,ty=0,drag=false,sx=0,sy=0,stx=0,sty=0;"
        "function clamp(){s=Math.max(0.18,Math.min(2.5,s));}"
        "function apply(){clamp();st.style.transform='translate('+tx+'px,'+ty+'px) scale('+s+')';if(zLbl)zLbl.textContent=Math.round(s*100)+'%';}"
        "function zoomAt(f,cx,cy){var ns=Math.max(0.18,Math.min(2.5,s*f));var r=ns/s;tx=cx-(cx-tx)*r;ty=cy-(cy-ty)*r;s=ns;apply();}"
        "function fitW(){var tw=st.scrollWidth||st.offsetWidth||1;var vw=vp.clientWidth||tw;s=Math.max(0.18,Math.min(1,vw/tw));tx=0;ty=0;apply();}"
        "root.querySelector('.big-pz-in').addEventListener('click',function(){zoomAt(1.25,vp.clientWidth*0.5,vp.clientHeight*0.5);});"
        "root.querySelector('.big-pz-out').addEventListener('click',function(){zoomAt(0.8,vp.clientWidth*0.5,vp.clientHeight*0.5);});"
        "root.querySelector('.big-pz-reset').addEventListener('click',function(){s=1;tx=0;ty=0;apply();});"
        "root.querySelector('.big-pz-fit').addEventListener('click',fitW);"
        "vp.addEventListener('pointerdown',function(ev){if(ev.target.closest('a,button'))return;drag=true;sx=ev.clientX;sy=ev.clientY;stx=tx;sty=ty;vp.classList.add('is-dragging');try{vp.setPointerCapture(ev.pointerId);}catch(e){}});"
        "vp.addEventListener('pointermove',function(ev){if(!drag)return;tx=stx+(ev.clientX-sx);ty=sty+(ev.clientY-sy);apply();});"
        "function endDrag(){drag=false;vp.classList.remove('is-dragging');}"
        "vp.addEventListener('pointerup',endDrag);vp.addEventListener('pointercancel',endDrag);"
        "vp.addEventListener('wheel',function(ev){if(!ev.ctrlKey&&!ev.metaKey)return;ev.preventDefault();var rc=vp.getBoundingClientRect();zoomAt(ev.deltaY<0?1.12:0.89,ev.clientX-rc.left,ev.clientY-rc.top);},{passive:false});"
        "vp.addEventListener('keydown',function(ev){if(ev.key==='+'||ev.key==='='){ev.preventDefault();zoomAt(1.2,vp.clientWidth*0.5,vp.clientHeight*0.5);}else if(ev.key==='-'){ev.preventDefault();zoomAt(0.83,vp.clientWidth*0.5,vp.clientHeight*0.5);}else if(ev.key==='0'){ev.preventDefault();s=1;tx=0;ty=0;apply();}else if(ev.key==='ArrowLeft'){tx+=40;apply();}else if(ev.key==='ArrowRight'){tx-=40;apply();}else if(ev.key==='ArrowUp'){ty+=40;apply();}else if(ev.key==='ArrowDown'){ty-=40;apply();}});"
        'apply();'
        "});})();</script>"
        "</div>"
    )


def render_article_sheets_html(prefix: str = "") -> str:
    """Render 'The sheets' body for article.html: pan-zoom Big Sheet, A3 tables, and sheet links."""
    links = (
        '<p class="paper-sheets-links">'
        f'<a href="{prefix}tables/cheatsheet.html">{sw_html("sh.paper_open_a3")}</a> · '
        f'<a href="{prefix}tables/cheatsheet-big.html">{sw_html("sh.paper_open_big")}</a> · '
        f'<a href="{prefix}tables/cheatsheet-big.pdf">{sw_html("sh.paper_open_big_pdf")}</a></p>'
    )
    parts = [
        '<section class="paper-sheets">',
        f"<p>{sw_html('sh.paper_article_lead')}</p>",
        links,
        f"<h3>{sw_html('sh.big_title')}</h3>",
        render_big_sheet_panzoom_html(),
        f"<h3>{sw_html('sh.a3_s1')}</h3>",
        render_series_html(claims_prefix=prefix),
        f"<h3>{sw_html('sh.a3_s2')}</h3>",
        render_layer_table_html(C.ROWS, groups=C.ROW_GROUPS, claims_prefix=prefix),
        f"<h3>{sw_html('sh.a3_s3')}</h3>",
        render_layer_table_html(C.THINGS, claims_prefix=prefix),
        f"<h3>{sw_html('sh.a3_s4')}</h3>",
        render_layer_table_html(C.CONSTANTS, groups=C.CONSTANT_GROUPS, ties=True, claims_prefix=prefix),
        "</section>",
    ]
    return "\n".join(parts)


def render_condensed_sheets_html(prefix: str = "") -> str:
    """Render 'The sheets' body for letter.html from physics.observer.sheets.cheatsheet condensed definitions."""
    # Sheet 1: Subjects by storeys
    head_cols = "".join(f"<th>{cell_to_html(lab)}</th>" for _, lab, _ in C.CONDENSED_COLUMNS)
    rows1 = [f"<tr><th class='rowhead'>Storey</th>{head_cols}</tr>"]
    for field, label in C.CONDENSED_SERIES:
        tds = []
        for ck, _, _ in C.CONDENSED_COLUMNS:
            ns = C.condensed_series(ck)
            if not ns:
                tds.append("<td></td>")
            elif any(C.SERIES[n].get(field) is None for n in ns):
                tds.append("<td class='open'></td>")
            elif len(ns) == 1:
                tds.append(f"<td>{cell_to_html(C.SERIES[ns[0]][field][0])}</td>")
            else:
                txt = "<br>".join(f"<em>{cell_to_html(f'$E_{{{n}}}$')}:</em> {cell_to_html(C.SERIES[n][field][0])}" for n in ns)
                tds.append(f"<td>{txt}</td>")
        rows1.append(f"<tr><th class='rowhead'>{_text_to_html(label)}</th>{''.join(tds)}</tr>")

    ncols1 = len(C.CONDENSED_COLUMNS) + 1
    for title, names in C.BIG_GROUPS:
        rows1.append(f"<tr class='band'><th colspan='{ncols1}'>{_text_to_html(title)}</th></tr>")
        for rname in names:
            tds = []
            for ck, _, _ in C.CONDENSED_COLUMNS:
                c = C.condensed_cell(rname, ck)
                if c is None:
                    tds.append("<td class='open'></td>")
                elif c == ("---", ""):
                    tds.append("<td class='na'>—</td>")
                else:
                    src = C.condensed_source(rname, ck)
                    maths = c[0]
                    if ck == "E1-E7" and src is not None:
                        maths = rf"$E_{{{C._N_OF[src]}}}$: " + maths  # noqa: SLF001
                    elif src is not None and src != C._MEMBERS[ck][0]:  # noqa: SLF001
                        maths = rf"{C._LABEL[src]}: " + maths  # noqa: SLF001
                    mh = cell_to_html(maths) if maths else ""
                    ch = f"<span class='consts'>{_pop_html(src or ck, c[1])}</span>" if c[1] else ""
                    tds.append(f"<td>{mh}{ch}</td>")
            lbl = C.BIG_LABEL.get(rname, rname)
            rows1.append(f"<tr><th class='rowhead'>{cell_to_html(lbl)}</th>{''.join(tds)}</tr>")

    # Sheet 2: The four columns
    star_hdr = "".join(f"<th>{_text_to_html(lab)}</th>" for _, lab in C.STAR_COLUMNS)
    rows2 = [f"<tr><th class='rowhead'></th>{star_hdr}</tr>"]
    for q, row in C.STAR.items():
        tds = []
        for sk, _ in C.STAR_COLUMNS:
            v = row[sk]
            if v is None:
                tds.append("<td class='open'></td>")
            else:
                tds.append(f"<td>{cell_to_html(v[0])}<span class='src'>{tag_html(v[1], prefix)}</span></td>")
        rows2.append(f"<tr><th class='rowhead'>{cell_to_html(q)}</th>{''.join(tds)}</tr>")

    # the condensed sheet's PDF is build output: linked only where this build has it (built already, or tectonic is
    # here and copy_or_compile_pdfs makes it), never a dead link (CI's site job has neither)
    cond_pdf = bool(shutil.which("tectonic")) or any(
        os.path.isfile(os.path.join(ROOT, d, "sheet-condensed.pdf")) for d in ("sheets", os.path.join("paper", "sheets")))
    links = (
        '<p class="paper-sheets-links">'
        f'<a href="{prefix}tables/cheatsheet-big.html">{sw_html("sh.paper_open_big")}</a>'
        + (f' · <a href="{prefix}tables/sheet-condensed.pdf">{sw_html("sh.paper_open_cond_pdf")}</a>' if cond_pdf else "")
        + "</p>"
    )
    parts = [
        '<section class="paper-sheets">',
        f"<p>{sw_html('sh.paper_letter_lead')}</p>",
        links,
        f"<h3>{sw_html('sh.paper_cond_series')}</h3>",
        f'<div class="sheet-scroll" id="cond-series"><table class="sheet">{"".join(rows1)}</table></div>',
        f"<h3>{sw_html('sh.paper_cond_star')}</h3>",
        f'<div class="sheet-scroll" id="cond-star"><table class="sheet">{"".join(rows2)}</table></div>',
        "</section>",
    ]
    return "\n".join(parts)


def _replace_val_macro(latex: str) -> str:
    """Replace balanced \\val{...} macros from machine_sheet with \\mathbf{...} for MathJax."""
    out: list[str] = []
    i = 0
    tok = r"\val{"
    while True:
        j = latex.find(tok, i)
        if j < 0:
            out.append(latex[i:])
            break
        out.append(latex[i:j])
        k = j + len(tok)
        depth = 1
        while k < len(latex) and depth > 0:
            if latex[k] == "{":
                depth += 1
            elif latex[k] == "}":
                depth -= 1
            k += 1
        inner = latex[j + len(tok) : k - 1]
        out.append(r"\mathbf{" + inner + "}")
        i = k
    return "".join(out)


def _render_machine_table_html(storeys: tuple[int, ...], entries_by_key: dict[tuple[int, str], list[tuple[str, tuple[str, ...]]]]) -> str:
    from physics.observer.sheets import machine_sheet as M  # noqa: E402
    hdr = "".join(
        f"<th>{cell_to_html(f'$E_{{{n}}}$')}"
        + (f"<br><span class='meta-line'>{html.escape(M.NAMES[n])}</span>" if n in M.NAMES else "")
        + "</th>"
        for n in storeys
    )
    rows_html = [f"<tr><th class='rowhead'>Concept</th>{hdr}</tr>"]
    for concept, birth in M.CONCEPTS:
        tds = []
        for n in storeys:
            items = entries_by_key.get((n, concept), [])
            if not items:
                cls = " class='open'" if n >= birth else ""
                tds.append(f"<td{cls}></td>")
                continue
            parts = []
            for txt, ptrs in items:
                rendered = cell_to_html(_replace_val_macro(txt))
                tags = " · ".join(tag_html(p) for p in ptrs[:2])
                parts.append(f"{rendered}<span class='src'>{tags}</span>")
            tds.append(f"<td>{'<br>'.join(parts)}</td>")
        rows_html.append(f"<tr><th class='rowhead'>{cell_to_html(concept)}</th>{''.join(tds)}</tr>")
    return f"<div class='sheet-scroll'><table class='sheet'>{''.join(rows_html)}</table></div>"


def _render_f4_svg() -> str:
    from physics.observer.sheets import rotation_sheet as R  # noqa: E402
    pts = R.points()
    w, h = 420, 420
    cx, cy = w / 2.0, h / 2.0
    max_r = max((max(abs(p.xy[0]), abs(p.xy[1])) for p in pts), default=1.0) or 1.0
    sc = 165.0 / max_r
    col_map = {
        "root": "var(--muted)",
        "axis": "var(--acc)",
        "even": "var(--ok)",
        "odd": "var(--warn)",
    }
    elems = [
        f"<svg viewBox='0 0 {w} {h}' width='{w}' height='{h}' role='img' aria-label='F4' style='max-width:100%;height:auto;display:block;margin:0.6rem 0'>",
        f"<line x1='16' y1='{cy}' x2='{w - 16}' y2='{cy}' stroke='var(--line)'/>",
        f"<line x1='{cx}' y1='16' x2='{cx}' y2='{h - 16}' stroke='var(--line)'/>",
    ]
    for p in pts:
        px = cx + p.xy[0] * sc
        py = cy - p.xy[1] * sc
        col = col_map.get(p.kind, "var(--fg)")
        r = 4.2 if p.kind == "axis" else 3.2
        elems.append(f"<circle cx='{px:.1f}' cy='{py:.1f}' r='{r}' fill='{col}'/>")
        if p.label:
            elems.append(f"<text x='{px + 6:.1f}' y='{py - 4:.1f}' font-size='11' fill='var(--fg)'>{html.escape(p.label)}</text>")
    elems.append("</svg>")
    return "".join(elems)


def build_unskewed_html(pdfs: dict[str, bool]) -> str:
    from physics.observer.sheets import machine_sheet as M, rotation_sheet as R, views_sheet as V  # noqa: E402

    entries_by_key: dict[tuple[int, str], list[tuple[str, tuple[str, ...]]]] = {}
    for st, concept, txt, ptrs in M.entries():
        entries_by_key.setdefault((st, concept), []).append((txt, ptrs))

    # Section 2: 4x4 views cube (outer 1/c, hbar vs inner G, k_B)
    corners_map = {c.u: c for c in V.corners()}
    outer_vals = ((-1, -1), (0, -1), (-1, 0), (0, 0))
    inner_vals = ((-1, -1), (-1, 0), (0, -1), (0, 0))

    def _axis_tag(pair: tuple[int, int], names: tuple[str, str]) -> str:
        a = f"{names[0]}=0" if pair[0] == -1 else f"{names[0]}=1"
        b = f"{names[1]}=0" if pair[1] == -1 else f"{names[1]}=1"
        return f"{a}, {b}"

    view_rows = ["<tr><th class='rowhead'>(1/c, hbar) \\ (G, k_B)</th>" + "".join(f"<th>{_axis_tag(inn, ('G', 'k_B'))}</th>" for inn in inner_vals) + "</tr>"]
    for out_p in outer_vals:
        tds = []
        for inn_p in inner_vals:
            u = (out_p[0], out_p[1], inn_p[0], inn_p[1])
            c = corners_map[u]
            bits = []
            if c.names:
                bits.append(f"<strong>{html.escape(', '.join(c.names))}</strong>")
            for lw in c.laws:
                ftex = V.FORM_TEX.get(lw, "")
                bits.append(f"{html.escape(lw)}: {cell_to_html(ftex)}" if ftex else html.escape(lw))
            lit = V.LITERATURE.get(u)
            if lit and not c.laws:
                bits.append(f"<span class='meta-line'>{html.escape(lit.name)}</span>")
            tds.append(f"<td>{'<br>'.join(bits) if bits else '·'}</td>")
        view_rows.append(f"<tr><th class='rowhead'>{_axis_tag(out_p, ('1/c', 'hbar'))}</th>{''.join(tds)}</tr>")
    views_table = f"<div class='sheet-scroll'><table class='sheet'>{''.join(view_rows)}</table></div>"

    inb_rows = "".join(
        f"<tr><td>{html.escape(b.law)}</td><td>{cell_to_html(V.FORM_TEX.get(b.law, ''))}</td>"
        f"<td><code>{html.escape(str(b.u))}</code></td><td>{html.escape(b.axis)}</td></tr>"
        for b in V.in_between()
    )
    inb_table = (
        "<div class='table-scroll'><table class='data'>"
        "<thead><tr><th>Law</th><th>Formula</th><th>u</th><th>Edge</th></tr></thead>"
        f"<tbody>{inb_rows}</tbody></table></div>"
    )

    # Section 3: rotation quantities and universe in Planck units
    q_rows = "".join(
        f"<tr><td>{html.escape(q.name)}</td><td>{html.escape(q.group)}</td>"
        f"<td><code>{html.escape(str(q.si_exp))}</code></td><td>{html.escape(q.unit or '1')}</td>"
        f"<td class='meta-line'>{html.escape(q.note)}</td></tr>"
        for q in R.quantities()
    )
    q_table = (
        "<div class='table-scroll'><table class='data'>"
        "<thead><tr><th>Quantity</th><th>Group</th><th>SI</th><th>Unit</th><th>Note</th></tr></thead>"
        f"<tbody>{q_rows}</tbody></table></div>"
    )
    w_rows = "".join(
        f"<tr><td>{html.escape(w.name)}</td><td>{cell_to_html(w.formula)}</td>"
        f"<td class='num'><code>{w.value:.4g}</code></td>"
        f"<td>{cell_to_html(w.machine) if w.machine else '—'}</td></tr>"
        for w in R.universe()
    )
    w_table = (
        "<div class='table-scroll'><table class='data'>"
        "<thead><tr><th>Quantity</th><th>Formula</th><th class='num'>Measured</th><th>Package</th></tr></thead>"
        f"<tbody>{w_rows}</tbody></table></div>"
    )

    part_links = [
        f"<a href='{fn}'>{sw_html(key)}</a>"
        for fn, key in (("machine.pdf", "sh.machine_pdf"), ("views.pdf", "sh.views_pdf"), ("rotation.pdf", "sh.rotation_pdf"))
        if pdfs.get(fn)
    ]
    parts_meta = (
        f"<p class='meta-line'>{sw_html('sh.unskewed_parts')} {' · '.join(part_links)} · "
        f"<a href='../hypercube/index.html'>{sw_html('sh.cube_title')}</a></p>"
        if part_links else f"<p class='meta-line'><a href='../hypercube/index.html'>{sw_html('sh.cube_title')}</a></p>"
    )
    pdf_act = f"<a class='page-action' href='cheatsheet-unskewed.pdf'>{sw_html('nav.pdf_action')}</a>" if pdfs.get("cheatsheet-unskewed.pdf") else ""

    body = "\n".join([
        f"<div class='title-row'><h1>{sw_html('sh.unskewed_page_title')}</h1>{pdf_act}</div>",
        tables_crumb(sw("nav.machine_view")),
        f"<p>{sw_html('sh.unskewed_page_lead')}</p>",
        parts_meta,
        f"<h2><span class='num'>1</span> {sw_html('sh.unskewed_s1')}</h2>",
        f"<h3><span class='num'>1.1</span> {sw_html('sh.unskewed_core')}</h3>",
        _render_machine_table_html(M.CORE, entries_by_key),
        f"<h3><span class='num'>1.2</span> {sw_html('sh.unskewed_ext')}</h3>",
        _render_machine_table_html(M.EXTENDED, entries_by_key),
        f"<h2><span class='num'>2</span> {sw_html('sh.unskewed_s2')}</h2>",
        views_table,
        f"<h3><span class='num'>2.1</span> {sw_html('sh.unskewed_inbetween')}</h3>",
        inb_table,
        f"<h2><span class='num'>3</span> {sw_html('sh.unskewed_s3')}</h2>",
        _render_f4_svg(),
        q_table,
        f"<h3><span class='num'>3.1</span> {sw_html('sh.unskewed_chronons')}</h3>",
        w_table,
    ])
    return render_page(f"{sw('sh.unskewed_title')} — {SITE_TITLE}", body, subbar="")


def build_big_html() -> str:
    body = (
        f"<div class='title-row'><h1>{sw_html('sh.big_page_title')}</h1>"
        f"<a class='page-action' href='cheatsheet-big.pdf'>{sw_html('nav.pdf_action')}</a></div>"
        + tables_crumb(sw("nav.one_page_table"))
        + f"<p>{sw_html('sh.big_legend')}</p>"
        + render_big_sheet_panzoom_html()
    )
    return render_page(f"{sw('sh.big_title')} — {SITE_TITLE}", body, subbar="")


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


def copy_or_compile_pdfs(root: str, out_dir: str, tex: bool = True) -> dict[str, bool]:
    """The sheets' PDFs into out_dir: copied when built, else compiled with tectonic; with tex=False (the site's fast
    build) nothing is compiled and a PDF already in out_dir from an earlier build stays."""
    src_dir = os.path.join(root, "sheets")
    avail = {}
    need_compile = []
    for name in ("cheatsheet.pdf", "cheatsheet-big.pdf", "cheatsheet-unskewed.pdf",
                 "machine.pdf", "views.pdf", "rotation.pdf", "sheet-condensed.pdf"):
        src = os.path.join(src_dir, name)
        if not os.path.isfile(src):
            src = os.path.join(root, "paper", "sheets", name)
        dst = os.path.join(out_dir, name)
        if os.path.isfile(src):
            shutil.copy2(src, dst)
            avail[name] = True
        else:
            if not tex and os.path.isfile(dst):
                avail[name] = True
                continue
            if name in ("cheatsheet.pdf", "cheatsheet-big.pdf", "sheet-condensed.pdf"):
                need_compile.append(name)
            avail[name] = False

    if need_compile and tex and shutil.which("tectonic"):
        with tempfile.TemporaryDirectory() as td:
            for nm, gen_fn in (
                ("cheatsheet.pdf", C.render),
                ("cheatsheet-big.pdf", C.render_big),
                ("sheet-condensed.pdf", C.render_condensed),
            ):
                if nm not in need_compile:
                    continue
                tex = os.path.join(td, nm.replace(".pdf", ".tex"))
                open(tex, "w", encoding="utf-8").write(gen_fn())
                try:
                    subprocess.run(["tectonic", "-X", "compile", os.path.basename(tex)], cwd=td, check=True, capture_output=True)
                    shutil.copy2(os.path.join(td, nm), os.path.join(out_dir, nm))
                    avail[nm] = True
                except subprocess.CalledProcessError:
                    pass
    return avail


def build_pdg_placeholder_html(has_pdg_json: bool = False) -> str:
    data_note = " (<a href='pdg.json'>pdg.json</a>)" if has_pdg_json else ""
    body = (
        "<header class='hero'>"
        f"<h1>{sw_html('sh.pdg_title')}</h1>"
        f"{tables_crumb('PDG sheet')}"
        f"<p class='lead'>{sw_html('sh.pdg_slot_lead')}</p>"
        "</header>"
        "<section class='panel'>"
        f"<p>{sw_html('sh.pdg_slot_body')}{data_note} · "
        "<a href='../status/pdg.html'>PDG</a> · <a href='nist.html'>NIST</a> · "
        f"<a href='cheatsheet.html'>{sw_html('nav.by_subject')}</a> · <a href='index.html'>{sw_html('nav.tables')}</a>.</p>"
        "</section>"
    )
    return render_page(f"PDG sheet — {SITE_TITLE}", body, mathjax=False)


# The NIST sheet is a light page (its colours are fixed in its SVG): it sits on the site's background under the site's
# menu and Status breadcrumb, using the house typography and hairline rules with the wide SVG inside .sheet-scroll.
NIST_FRAME_CSS = (
    "body{margin:0;padding:0 1.2rem 3rem;background:var(--sn-bg);color:var(--sn-fg);font:16px/1.55 var(--font-body,'Latin Modern Roman',Georgia,serif)}"
    ".nistwrap{margin:1.5rem auto;max-width:72rem;padding:1rem 1.25rem;color:#1b1b1b;background:#fbfbf8;"
    "border-top:1px solid var(--sn-line);border-bottom:1px solid var(--sn-line)}"
    ".nistwrap h1{font-family:var(--font-head,'Latin Modern Roman',Georgia,serif);margin:.2rem 0 .35rem}"
    ".nistwrap .breadcrumb{margin:.3rem 0 1rem;color:#5c5e66}"
    ".nistwrap .breadcrumb a,.nistwrap .breadcrumb a:visited{color:#1e4b82}"
    ".nistwrap .breadcrumb span{color:#1b1b1b}"
    ".nistwrap .sheet-scroll{overflow-x:auto;max-width:100%;border:1px solid #dcd8cf;background:#fbfbf8;margin-top:.75rem}"
    ".nistwrap .sheet-scroll svg{display:block}"
)


def publish_nist_html(raw: str) -> str:
    """sheets/nist.html with the site's title, menu, and Status breadcrumb put in."""
    if SITE_TITLE not in raw:
        raw = re.sub(
            r"<title>(.*?)</title>",
            lambda m: f"<title>{m.group(1)} — {html.escape(SITE_TITLE)}</title>",
            raw,
            count=1,
        )
    # its own body rule becomes the container's; drop its fixed font override
    raw = re.sub(r"(?m)^body\{[^\n]*\}", ".nistwrap{}", raw, count=1)
    # remove its old custom link line and place Status breadcrumb under the title
    raw = re.sub(r"<p style=\"font-size:13px\">.*?</p>\s*", "", raw, count=1, flags=re.S)
    raw = raw.replace("</h1>", "</h1>\n" + breadcrumb([("Status", "../status/index.html"), ("NIST", "../status/nist.html")], "Periodic sheet"), 1)
    raw = re.sub(r'(<svg width="1058".*?</svg>)', r"<div class='sheet-scroll'>\1</div>", raw, count=1, flags=re.S)
    if not re.search(r"<body[^>]*>", raw):
        k = raw.index("</style>") + len("</style>")
        raw = raw[:k] + "\n<body>\n<div class='nistwrap'>" + raw[k:] + "\n</div>\n</body>\n"
    else:
        raw = re.sub(r"<body[^>]*>", lambda mm: mm.group(0) + "\n<div class='nistwrap'>", raw, count=1)
        raw = raw.replace("</body>", "</div>\n</body>", 1)
    return insert_site_nav(raw, active="status", prefix="../", extra_css=NIST_FRAME_CSS)


# ---- the book's three-sides tables on the Tables page (the owner, 16 Dec: "the good tables that we gathered for the book ...
# with the 3 columns. This could be the meat of the tables page") ---------------------------------------------------
# Read from the book's own .tex, row by row, every time the site is built: no copy of a cell lives anywhere else.
# A table qualifies when its header names the machine, the modem and the observer; they come in the book's order.
_THREE_COLS = ("the machine", "the modem", "the observer")


def _balanced(s: str, i: int) -> int:
    """The index after the {...} group that opens at s[i]."""
    depth = 0
    for j in range(i, len(s)):
        if s[j] == "{":
            depth += 1
        elif s[j] == "}":
            depth -= 1
            if depth == 0:
                return j + 1
    raise ValueError("unbalanced braces")


def _book_tex_files(root: str) -> list[str]:
    """The book's section files in the book's order (paper/book.tex's \\input lines, followed one level down)."""
    out: list[str] = []

    def walk(path: str) -> None:
        txt = open(path, encoding="utf-8").read()
        for m in re.finditer(r"^[ \t]*\\input\{([^}]+)\}", txt, flags=re.M):
            name = m.group(1) if m.group(1).endswith(".tex") else m.group(1) + ".tex"
            p = os.path.join(root, "paper", name)
            if os.path.isfile(p) and p not in out:
                if p.startswith(os.path.join(root, "paper", "book") + os.sep):
                    out.append(p)
                walk(p)

    walk(os.path.join(root, "paper", "book.tex"))
    return out


def three_sides_tables(root: str) -> list[dict]:
    """Every longtable/tabular in the book whose header names the machine, the modem and the observer, as rows of raw
    TeX: {'file', 'title', 'label', 'header': [4 cells], 'rows': [('block', text, mark) | ('row', [4 cells])]}."""
    found = []
    for path in _book_tex_files(root):
        tex = open(path, encoding="utf-8").read()
        for m in re.finditer(r"\\begin\{(longtable|tabular\*?)\}", tex):
            env = m.group(1)
            end = tex.find("\\end{" + env + "}", m.end())
            body = tex[m.end():end]
            head_m = re.search(r"\\toprule(.*?)\\midrule", body, re.S)
            if not head_m or not all(("\\textbf{" + c + "}") in head_m.group(1) for c in _THREE_COLS):
                continue
            header = [c.strip() for c in head_m.group(1).replace("\\\\", "").split("&")]
            rest = body[head_m.end():]
            rest = re.sub(r"\\end(?:first)?(?:head|foot)|\\(?:top|mid|bottom)rule", "", rest)
            rows: list[tuple] = []
            for raw in re.split(r"\\\\[ \t]*(?:\n|$)", rest):
                line = raw.strip()
                if not line or line.startswith("%"):
                    continue
                if line.startswith("\\multicolumn"):
                    j = line.index("{")                                             # the third argument, by balanced braces:
                    for _ in range(2):                                              # the column spec may hold braces (p{...})
                        j = line.index("{", _balanced(line, j))
                    inner = line[j + 1:_balanced(line, j) - 1].replace("\\itshape", "").strip()
                    mark = ""
                    k = inner.find("\\mk{")
                    if k >= 0:
                        mark = inner[k + 4:_balanced(inner, k + 3) - 1]
                        inner = inner[:k].strip()
                    rows.append(("block", inner, mark))
                else:
                    cells = [c.strip() for c in line.split("&")]
                    if len(cells) == 4:
                        rows.append(("row", cells))
            title_m = re.search(r"\\chapter\*?\{([^}]*)\}", tex[:m.start()]) or re.search(r"\\(?:sub)*section\*?\{([^}]*)\}", tex[:m.start()])
            found.append({
                "file": os.path.relpath(path, root),
                "title": title_m.group(1) if title_m else os.path.basename(path)[:-4],
                "header": header,
                "rows": rows,
            })
    return found


def _cite_html(keys: str, prefix: str) -> str:
    out = []
    for k in [x.strip() for x in keys.split(",") if x.strip()]:
        m = re.match(r"([a-z]+)(\d{4})", k)
        lab = f"{m.group(1).capitalize()} {m.group(2)}" if m else k
        out.append(f"<a href='{prefix}book/references.html#ref-{html.escape(k)}'>{html.escape(lab)}</a>")
    return "[" + ", ".join(out) + "]"


def _mark_html(mark: str, prefix: str) -> str:
    """A mark, as the book's web pages draw it (scripts/webbook.lua): [L CRY-..., ...; C CRY-...], each id a link."""
    body = re.sub(
        r"[A-Z]{2,4}-(?:NEW-)?\d+",
        lambda m: f"<a href='{prefix}claims/{m.group(0)}.html' title='claim {m.group(0)}'>{m.group(0)}</a>",
        html.escape(mark),
    )
    cls = (re.match(r"\s*([A-Za-z]+)", mark) or [None, ""])[1]
    return f"<span class='wbmk wbmk-{cls}'>[{body}]</span>"


def _cells_to_html(cells: list[str], prefix: str) -> list[str]:
    """TeX cells to HTML in one pandoc call (formulas as MathML, as the book's pages); cites and marks as links."""
    subs: list[str] = []

    def stash(h: str) -> str:
        subs.append(h)
        return f"WBSUB{len(subs) - 1}Z"

    prepped = []
    for c in cells:
        c = re.sub(r"~?\\cite\{([^}]*)\}", lambda m: " " + stash(_cite_html(m.group(1), prefix)), c)
        c = re.sub(r"\\mk\{([^}]*)\}", lambda m: " " + stash(_mark_html(m.group(1), prefix)), c)
        c = c.replace("\\newline", " ").replace("\\dots\\", "…").replace("\\dots", "…")
        prepped.append(c)
    if shutil.which("pandoc"):
        src = "\n\n".join(f"WBC{i}: {c}" for i, c in enumerate(prepped))
        r = subprocess.run(["pandoc", "-f", "latex", "-t", "html5", "--math-method=mathml", "--wrap=none"],
                           input=src, capture_output=True, text=True, check=True)
        got = {int(m.group(1)): m.group(2).strip() for m in re.finditer(r"<p>WBC(\d+):\s*(.*?)</p>", r.stdout, re.S)}
        out = [got.get(i, html.escape(c)) for i, c in enumerate(prepped)]
        out = [re.sub(r"<annotation\b.*?</annotation>|</?semantics>| xmlns=\"[^\"]*\"", "", h, flags=re.S) for h in out]
    else:
        out = [html.escape(c) for c in prepped]
    return [re.sub(r"WBSUB(\d+)Z", lambda m: subs[int(m.group(1))], h) for h in out]


def _book_page_for(site_dir: str, title: str) -> str:
    """The book's web page that holds a chapter (site/book/<page>.html, its heading's id the title's slug)."""
    slug = re.sub(r"[^a-z0-9]+", "-", title.lower()).strip("-")
    book_dir = os.path.join(site_dir, "book")
    if os.path.isdir(book_dir):
        for name in sorted(os.listdir(book_dir)):
            if name.endswith(".html") and f'id="{slug}"' in open(os.path.join(book_dir, name), encoding="utf-8").read():
                return f"book/{name}"
    return "book.html"


THREE_SIDES_CSS = (
    "<style>"
    "table.three-sides{border-collapse:collapse;width:100%;font-size:.92rem;line-height:1.4}"
    "table.three-sides th,table.three-sides td{vertical-align:top;text-align:left;padding:.35rem .5rem;"
    "border-bottom:1px solid var(--sn-line)}"
    "table.three-sides thead th{font-weight:normal;border-bottom:2px solid var(--sn-fg)}"
    "table.three-sides tbody th[scope=row]{font-weight:600;white-space:nowrap}"
    "table.three-sides tr.ts-block th{font-style:italic;font-weight:normal;padding-top:1rem;color:var(--sn-fg)}"
    "table.three-sides .wbmk{font-size:.8em;color:var(--sn-muted,#777);font-style:normal}"
    "table.three-sides td p,table.three-sides th p{margin:0}"
    "@media (max-width:700px){table.three-sides{min-width:44rem}}"
    "table.small{border-collapse:collapse;width:100%;font-size:.92rem;line-height:1.4}"
    "table.small th,table.small td{vertical-align:top;text-align:left;padding:.3rem .5rem;border-bottom:1px solid var(--sn-line)}"
    "table.small thead th{font-weight:normal;border-bottom:2px solid var(--sn-fg)}"
    "table.small tbody th[scope=row]{font-weight:600}"
    "table.small td p,table.small th p{margin:0}"
    ".small-table{margin:1.6rem 0 .4rem}.small-table h3{margin:0 0 .4rem;font-size:1.05rem}"
    ".three-sides-sec>h3{margin-top:2rem}"
    ".tables-doors{display:grid;grid-template-columns:repeat(auto-fit,minmax(15rem,1fr));gap:.8rem;margin:.6rem 0 1.2rem}"
    ".tables-doors .door{margin:0}"
    "</style>"
)


def build_index(stats: dict, pdfs: dict[str, bool], has_nist: bool, has_pdg: bool, ver: str,
                has_pdg_json: bool = False, has_nist_json: bool = False, site_dir: str = "") -> str:
    t = stats["tables"]
    big = stats["big"]
    unskew_pdfs = []
    if pdfs.get("cheatsheet-unskewed.pdf"):
        unskew_pdfs.append(f"<a href='cheatsheet-unskewed.pdf'>{sw_html('sh.bound_pdf')}</a>")
    for part_pdf, part_key in (("machine.pdf", "sh.machine_pdf"), ("views.pdf", "sh.views_pdf"), ("rotation.pdf", "sh.rotation_pdf")):
        if pdfs.get(part_pdf):
            unskew_pdfs.append(f"<a href='{part_pdf}'>{sw_html(part_key)}</a>")
    unskew_tail = (" · " + " · ".join(unskew_pdfs)) if unskew_pdfs else ""
    p1 = f" · <a href='cheatsheet.pdf'>{sw_html('sh.download_pdf')}</a>" if pdfs.get("cheatsheet.pdf") else ""
    p2 = f" · <a href='cheatsheet-big.pdf'>{sw_html('sh.download_pdf')}</a>" if pdfs.get("cheatsheet-big.pdf") else ""
    data_links = ["<a href='sheets.json'>sheets.json</a>"]
    if has_nist_json:
        data_links.append("<a href='nist.json'>nist.json</a>")
    if has_pdg_json:
        data_links.append("<a href='pdg.json'>pdg.json</a>")
    related = [
        f"<a href='../hypercube/index.html'>{sw_html('sh.cube_title')}</a> ({sw_html('sh.cube_desc')})",
        f"<a href='pdg.html'>{sw_html('sh.pdg_title')}</a>",
    ]
    if has_nist:
        related.append(f"<a href='nist.html'>{sw_html('sh.nist_title')}</a>")
    related_html = f"<p class='sec-note'>{sw_html('sh.related_lbl')} " + " · ".join(related) + ".</p>"
    import small_tables as ST
    tbls = ST.tables(ROOT, site_dir)
    groups_html = []
    for g in ST.GROUPS:
        sec = ST.render([t for t in tbls if t.group == g])
        if g == "three-sides":
            book = next(iter(three_sides_tables(ROOT)), None)
            src = (f"<p class='meta-line'>{sw_html('sh.ts_from')} <a href='../{_book_page_for(site_dir, book['title'])}'>"
                   f"{html.escape(book['title'])}</a> (<code>{html.escape(book['file'])}</code>)</p>") if book else ""
            sec = (f"<div id='three-sides' class='three-sides-sec'><h3>{sw_html('sh.ts_heading')}</h3>"
                   f"<p>{sw_html('sh.ts_lead')}</p>{src}{sec}</div>")
        groups_html.append(sec)
    body = f"""
<header class="hero">
  <h1>{sw_html('sh.title')}</h1>
  <p class="lead">{sw_html('sh.lead')}</p>
  <p class="meta-line">Version <code>{html.escape(ver)}</code> · Data: {' · '.join(data_links)}</p>
</header>
{THREE_SIDES_CSS}
<h2 id="small-tables">{sw_html('tb.heading')}</h2>
<p>{sw_html('tb.lead')}</p>
<p>{sw_html('sh.ts_cube')} <a href="../hypercube/index.html#hc-explain">{sw_html('sh.cube_open')}</a>.</p>
{''.join(groups_html)}

<h2 id="sheets">{sw_html('sh.sheets_heading')}</h2>
<p>{sw_html('sh.sheets_lead')}</p>
<section class="doors">
  <article class="door">
    <h2>{sw_html('sh.unskewed_title')}</h2>
    <p>{sw_html('sh.unskewed_desc')}</p>
    <div class="links"><a href="cheatsheet-unskewed.html">{sw_html('sh.view_html')}</a>{unskew_tail}</div>
  </article>

  <article class="door">
    <h2>{sw_html('sh.a3_title')}</h2>
    <p>{sw_html('sh.a3_desc', s_filled=t['series']['filled'], c_filled=t['concepts']['filled'], c_open=t['concepts']['open'], t_filled=t['things']['filled'], t_open=t['things']['open'], k_filled=t['constants']['filled'], k_open=t['constants']['open'])}</p>
    <div class="links"><a href="cheatsheet.html">{sw_html('sh.view_html')}</a>{p1}</div>
  </article>

  <article class="door">
    <h2>{sw_html('sh.big_title')}</h2>
    <p>{sw_html('sh.big_desc', filled=big['filled'], total=big['total'])}</p>
    <div class="links"><a href="cheatsheet-big.html">{sw_html('sh.view_html')}</a>{p2}</div>
  </article>
</section>
{related_html}
"""
    return render_page(f"{sw('sh.title')} — {SITE_TITLE}", body, mathjax=False, subbar=section_line("tools", "tables", prefix="../"))


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--root", default=ROOT)
    ap.add_argument("--out", default=None)
    ap.add_argument("--no-tex", action="store_true", help="compile no PDF (the site's fast build): one built before stays")
    a = ap.parse_args(argv)

    root = os.path.abspath(a.root)
    out_dir = os.path.abspath(a.out or os.path.join(root, "site", "tables"))
    os.makedirs(out_dir, exist_ok=True)

    pdfs = copy_or_compile_pdfs(root, out_dir, tex=not a.no_tex)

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

    stale_hc = os.path.join(out_dir, "hypercube.html")
    if os.path.exists(stale_hc):
        os.remove(stale_hc)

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

    with open(os.path.join(out_dir, "cheatsheet-unskewed.html"), "w", encoding="utf-8") as f:
        f.write(build_unskewed_html(pdfs))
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
    with open(os.path.join(out_dir, "sheets.json"), "w", encoding="utf-8") as f:
        json.dump(stats, f, indent=2, sort_keys=True)
        f.write("\n")

    with open(os.path.join(out_dir, "index.html"), "w", encoding="utf-8") as f:
        f.write(build_index(stats, pdfs, has_nist, has_pdg, site_version(root),
                            has_pdg_json=has_pdg_json, has_nist_json=has_nist_json, site_dir=os.path.dirname(out_dir)))

    print(
        f"build_sheets: wrote {out_dir} "
        f"(big {stats['big']['filled']}/{stats['big']['total']}, has_nist={has_nist})"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
