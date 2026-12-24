#!/usr/bin/env python3
"""Verify that generated site/tables/ and site/status/ JSON data matches the physics package and registry."""
from __future__ import annotations

import collections
import glob
import html
import json
import math
import os
import re
import statistics
import sys

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

from physics.observer.sheets import cheatsheet as C
from physics import config  # noqa: E402
from physics.observer.atoms import valence as AV  # noqa: E402
from physics.data import nist as AM  # noqa: E402
from physics.observer.atoms.field import hartree_fock as HF  # noqa: E402
from physics.modem.projection import lens  # noqa: E402
from physics.observer.nuclei import chart as NC  # noqa: E402
from physics.data import iaea as NM  # noqa: E402
from physics.tests.targets import expected_failure  # noqa: E402
from site_common import SITE_SUBTITLE, SITE_TITLE  # noqa: E402


def check_sheets(site_dir: str) -> None:
    from site_common import SITE_SECTIONS
    data = json.load(open(os.path.join(site_dir, "tables", "sheets.json"), encoding="utf-8"))
    big_rows = [r for _, rs in C.BIG_GROUPS for r in rs]
    big_filled = sum(C.big_cell(r, k, n) is not None for r in big_rows for k, n, _ in C.BIG_COLUMNS)
    assert data["big"]["rows"] == len(big_rows), data["big"]
    assert data["big"]["columns"] == len(C.BIG_COLUMNS), data["big"]
    assert data["big"]["filled"] == big_filled, data["big"]
    assert data["tables"]["series"]["rows"] == len(C.SERIES)
    assert data["tables"]["concepts"]["rows"] == len(C.ROWS)
    assert data["tables"]["things"]["rows"] == len(C.THINGS)
    assert data["tables"]["constants"]["rows"] == len(C.CONSTANTS)
    assert os.path.isfile(os.path.join(site_dir, "tables", "pdg.html"))
    pdg_html = open(os.path.join(site_dir, "tables", "pdg.html"), encoding="utf-8").read()
    assert "<h1>PDG particles sheet</h1>" in pdg_html
    assert "class='breadcrumb'" in pdg_html
    # The three sheets (One-page table, By subject, Machine view) are item pages under Tables (16 Dec): not in the
    # Tools bar, each reached from the Tables page, each with both HTML and PDF
    tools_sec = dict((s[0], s[3]) for s in SITE_SECTIONS)["tools"]
    assert not [h for _k, _, h in tools_sec if h.startswith("tables/") and h != "tables/index.html"], tools_sec
    menu_sheet_hrefs = ["cheatsheet-unskewed.html", "cheatsheet.html", "cheatsheet-big.html"]
    for html_name in menu_sheet_hrefs:
        assert os.path.isfile(os.path.join(site_dir, "tables", html_name)), html_name
        pdf_name = html_name.replace(".html", ".pdf")
        if os.path.isfile(os.path.join(ROOT, "sheets", pdf_name)):
            assert os.path.isfile(os.path.join(site_dir, "tables", pdf_name)), pdf_name
    unskew_html = open(os.path.join(site_dir, "tables", "cheatsheet-unskewed.html"), encoding="utf-8").read()
    for n in ("1", "2", "3"):
        assert f"<span class='num'>{n}</span>" in unskew_html, f"unskewed sheet missing section {n}"
    sheets_idx = open(os.path.join(site_dir, "tables", "index.html"), encoding="utf-8").read()
    doors_html = sheets_idx.split('<section class="doors">', 1)[1].split("</section>", 1)[0]
    door_html_links = re.findall(r'<div class="links"><a href="([^"]+\.html)">', doors_html)
    assert set(door_html_links) == set(menu_sheet_hrefs), (door_html_links, menu_sheet_hrefs)
    for name in ("cheatsheet-unskewed.pdf", "machine.pdf", "views.pdf", "rotation.pdf"):
        if os.path.isfile(os.path.join(ROOT, "sheets", name)):
            assert os.path.isfile(os.path.join(site_dir, "tables", name)), name
            assert f"href='{name}'" in sheets_idx, name
    assert "the machine, the views, the rotation" in sheets_idx.lower()
    assert "textbook-facing" in sheets_idx
    if os.path.isfile(os.path.join(ROOT, "sheets", "cheatsheet-unskewed.pdf")):
        assert doors_html.index("cheatsheet-unskewed.pdf") < doors_html.index("cheatsheet.html")
    if os.path.isfile(os.path.join(ROOT, "sheets", "pdg.json")):
        assert os.path.isfile(os.path.join(site_dir, "tables", "pdg.json"))
        assert json.load(open(os.path.join(site_dir, "tables", "pdg.json"), encoding="utf-8")) == json.load(
            open(os.path.join(ROOT, "sheets", "pdg.json"), encoding="utf-8")
        )
        assert "href='pdg.json'" in sheets_idx
    nist_html_path = os.path.join(site_dir, "tables", "nist.html")
    if os.path.isfile(nist_html_path):
        nist_sheet = open(nist_html_path, encoding="utf-8").read()
        assert "href='../status/nist.html'" in nist_sheet
        assert "class='breadcrumb'" in nist_sheet and "Periodic sheet" in nist_sheet
        assert SITE_TITLE in nist_sheet.split("</title>", 1)[0]
        assert "<nav class='sitenav'" in nist_sheet and "href='../index.html'" in nist_sheet
        status_nist = open(os.path.join(site_dir, "status", "nist.html"), encoding="utf-8").read()
        assert "href='../tables/nist.html'" in status_nist
    assert not os.path.exists(os.path.join(site_dir, "tables", "hypercube.html"))
    assert "has_hypercube" not in data
    hc_path = os.path.join(site_dir, "hypercube", "index.html")
    assert os.path.isfile(hc_path), f"missing {hc_path}"
    hc = open(hc_path, encoding="utf-8").read()
    assert SITE_TITLE in hc.split("</title>", 1)[0]
    assert "<nav class='sitenav'" in hc and "href='../index.html'" in hc
    assert "class='breadcrumb'" not in hc
    assert "hypercube.html" not in [href.removeprefix("tables/") for _, _, href in tools_sec]
    sheets_body = sheets_idx.split('<section class="doors">', 1)[1]
    assert sheets_body.count("href='../hypercube/index.html'") + sheets_body.count('href="../hypercube/index.html"') == 1


def check_iaea(site_dir: str) -> None:
    data = json.load(open(os.path.join(site_dir, "status", "iaea.json"), encoding="utf-8"))
    gs = NM.ground_states()
    assert data["measured_count"] == len(gs) == 2540
    assert data["covered_count"] == len(gs)
    assert abs(data["coverage"] - 1.0) < 1e-12

    rels = []
    abs_diffs = []
    for (z, n), meas in gs.items():
        comp = float(NC.binding(z, n))
        ad = abs(comp - meas)
        abs_diffs.append(ad)
        rels.append(ad / meas)
    assert abs(data["median_rel_err"] - statistics.median(rels)) < 1e-12
    assert abs(data["mean_abs_err_MeV"] - statistics.mean(abs_diffs)) < 1e-12
    rms_expected = math.sqrt(sum(d * d for d in abs_diffs) / len(abs_diffs))
    w1_expected = sum(1 for r in rels if r <= 0.01)
    assert abs(data["rms_MeV"] - rms_expected) < 1e-12
    assert data["within_1pct_count"] == w1_expected
    assert abs(data["within_1pct_frac"] - w1_expected / len(rels)) < 1e-12

    by_zn = {(p[0], p[1]): p for p in data["points"]}
    for z, n in ((2, 2), (26, 30), (82, 126), (92, 146)):
        p = by_zn[(z, n)]
        assert abs(p[2] - gs[(z, n)]) < 1e-3
        assert abs(p[3] - float(NC.binding(z, n))) < 1e-3

    expected_names = {
        name for name, s in config.SETTINGS.items()
        if any(u.startswith("observer.nuclei.chart.") for u in s.used_by)
    }
    by_name = {s["name"]: s for s in data["settings"]}
    assert set(by_name) == expected_names, (set(by_name), expected_names)
    for name in expected_names:
        s = config.SETTINGS[name]
        pr = config.PRICES.get(name)
        expected_src = pr.form if (pr is not None and pr.form) else s.meaning
        assert by_name[name]["kind"] == s.kind
        assert by_name[name]["source"] == expected_src
    iaea_html = open(os.path.join(site_dir, "status", "iaea.html"), encoding="utf-8").read()
    status_html = open(os.path.join(site_dir, "status", "index.html"), encoding="utf-8").read()
    for name in ("helium4_binding", "deuteron_binding", "chart_pair", "chart_count"):
        assert name in iaea_html, name
    for name in ("helium4_binding", "deuteron_binding"):
        val_str = f"{float(config.get(name)):g}"
        expected_note = f"<code>{name}</code> = <code>{val_str}</code> MeV ({config.PRICES[name].form})"
        assert expected_note in iaea_html, expected_note
        assert f"<code>{val_str}</code>" in iaea_html
    fit_rec = config.PRICES["chart_pair"].record
    assert fit_rec in iaea_html and str(w1_expected) in iaea_html and str(len(gs)) in iaea_html and "2457" in iaea_html and "2540" in iaea_html
    assert fit_rec in status_html and str(w1_expected) in status_html and str(len(gs)) in status_html and "2457" in status_html and "2540" in status_html


def check_nist(site_dir: str) -> None:
    data = json.load(open(os.path.join(site_dir, "status", "nist.json"), encoding="utf-8"))
    ie = AM.ionization_energies(0)
    assert data["measured_count"] == len(ie)
    assert data["closures_measured"] == AM.closed_shells()

    exact = sum(
        1 for z in ie
        if {k: v for k, v in AV.built_configuration(z).items() if v}
        == {k: v for k, v in AV.measured_configuration(z).items() if v}
    )
    assert data["config_exact_count"] == exact
    assert data["config_covered_count"] == len(ie)

    by_z = {e["z"]: e for e in data["elements"]}
    for z in (1, 2, 3):
        hf = float(HF.first_ionization(z))
        assert abs(by_z[z]["hf_eV"] - hf) < 1e-9

    alpha = float(config.get("alpha_em"))
    lim = AM.limit("H I").x
    b1_meas = lim - AM.level("H I", "1s", "1/2").x
    b1_lens = lens.seen_binding(1.0, math.atanh(lens.level_speed(1, 0.5, alpha)))
    by_n = {row["n"]: row for row in data["hydrogen_shells"]}
    for n, cfg in ((1, "1s"), (2, "2p"), (3, "3p"), (4, "4p"), (5, "5p"), (6, "6p")):
        bn_meas = lim - AM.level("H I", cfg, "1/2").x
        bn_lens = lens.seen_binding(1.0, math.atanh(lens.level_speed(n, 0.5, alpha)))
        assert by_n[n]["config"] == cfg and by_n[n]["J"] == "1/2"
        assert abs(by_n[n]["ratio_to_B1"] - bn_meas / b1_meas) < 1e-12
        assert abs(by_n[n]["package_ratio"] - bn_lens / b1_lens) < 1e-12
    nist_html = open(os.path.join(site_dir, "status", "nist.html"), encoding="utf-8").read()
    assert "Dirac lens, j = 1/2" in nist_html


def check_pdg_open_history(site_dir: str) -> None:
    pdg_disk = json.load(open(os.path.join(ROOT, "sheets", "pdg.json"), encoding="utf-8"))
    pdg = json.load(open(os.path.join(site_dir, "status", "pdg.json"), encoding="utf-8"))
    assert pdg == pdg_disk
    assert pdg["chart"] == "pdg" and pdg["status"] == "computed"
    pdg_html = open(os.path.join(site_dir, "status", "pdg.html"), encoding="utf-8").read()
    assert f"<td>Rows</td><td class=\"num\">{pdg['row_count']}</td>" in pdg_html
    assert f"<td>Within error</td><td class=\"num\">{pdg['within_error_count']}</td>" in pdg_html
    assert f"<td>Within 1%</td><td class=\"num\">{pdg['within_1pct_count']}</td>" in pdg_html
    assert f"<td>Within limit</td><td class=\"num\">{pdg['within_limit_count']}</td>" in pdg_html
    assert f"<td>Off</td><td class=\"num\">{pdg['off_count']}</td>" in pdg_html
    assert f"{pdg['covered_count']} / {pdg['measured_count']}" in pdg_html
    assert f"{pdg['covered_not_off_count']} / {pdg['measured_count']} not off" in pdg_html
    assert "Figure 1." in pdg_html
    pdg_rows_section = pdg_html.split('<div id="pdg-rows">', 1)[1].split("<h2>", 1)[0]
    assert "test_every_row_holds_its_tolerance_or_is_off_on_purpose" not in pdg_rows_section
    assert 'class="kpi"' not in pdg_html and "class='kpi'" not in pdg_html
    assert f'<h2><span class="num">4</span> Not yet predicted ({len(pdg["missing"])})</h2>' in pdg_html
    assert f'<h2><span class="num">5</span> Predicted, no PDG value ({len(pdg["no_pdg_value"])})</h2>' in pdg_html
    assert "(pending)" not in pdg_html

    op = json.load(open(os.path.join(site_dir, "status", "open.json"), encoding="utf-8"))
    est = json.load(open(os.path.join(ROOT, "registry", "established.json"), encoding="utf-8"))
    headlines = json.load(open(os.path.join(ROOT, "registry", "headlines.json"), encoding="utf-8"))
    cited_in_spine = set()
    for h in headlines:
        for k in ("records", "putins", "names"):
            cited_in_spine.update(h.get(k) or [])
        for p in h.get("parts") or []:
            cited_in_spine.update(p.get("records") or [])
    assert op["established_total"] == len(est)
    assert op["open_debts_count"] > 0
    assert op["open_debts_all"] >= op["open_debts_count"]
    crystal_ids = {
        json.loads(line)["id"]
        for line in open(os.path.join(ROOT, "registry", "results", "crystal.jsonl"), encoding="utf-8")
        if line.strip()
    }
    allowed_states = {"hollow", "undecided", "not_evaded", "broken", "different", "evaded"}   # not reached, as Status counts it (19 Dec)
    seen_debt_ids: set[str] = set()
    for sec in op["sections"]:
        assert "open_other" not in sec
        for d in sec["open_debts"]:
            assert d["kind"] == "debt", d
            assert d["id"] in crystal_ids or d["id"] in cited_in_spine, d
            seen_debt_ids.add(d["id"])
        for e in sec["established_unreached"]:
            assert e["state"] in allowed_states, e
    assert "CRY-025" not in seen_debt_ids
    status_html = open(os.path.join(site_dir, "status", "index.html"), encoding="utf-8").read()
    open_json_raw = open(os.path.join(site_dir, "status", "open.json"), encoding="utf-8").read()
    bad_words_re = re.compile(
        r"\btower\b|\bNOR\b|\bgates?\b|ones and noughts"
        r"|\ba\s+reading,\s*not\s+proven\b|\bnot\s+shown\b|\blooks\s+like\b|\bnot\s+derived\b",
        re.I,
    )
    assert not bad_words_re.search(status_html), "status/index.html contains forbidden words"
    assert not bad_words_re.search(open_json_raw), "status/open.json contains forbidden words"
    assert not bad_words_re.search(pdg_html), "status/pdg.html contains forbidden words"
    assert "(pending)" not in status_html
    assert "Diamonds" not in status_html
    assert "not_evaded" not in status_html
    assert "(CRY or spine-cited)" not in status_html
    assert "Observations not yet reached" in status_html
    assert "Open debts, progress" in status_html
    assert "across all sections" in status_html
    assert "no-go holds" in status_html

    hist = json.load(open(os.path.join(site_dir, "status", "history.json"), encoding="utf-8"))
    iaea = json.load(open(os.path.join(site_dir, "status", "iaea.json"), encoding="utf-8"))
    assert len(hist) >= 2
    assert not any("(seed)" in str(e.get("version", "")) for e in hist), hist
    assert hist[0]["version"] == "v0.1", hist[0]
    assert hist[0]["registry"]["records_total"] > 0
    assert abs(hist[0]["charts"]["iaea"]["coverage"] - 1.0) < 1e-12
    assert hist[0]["charts"]["nist"]["coverage"] == 0.0
    assert abs(hist[-1]["charts"]["iaea"]["coverage"] - iaea["coverage"]) < 1e-12
    assert abs(hist[-1]["charts"]["pdg"]["coverage"] - pdg["coverage"]) < 1e-12
    assert not os.path.exists(os.path.join(ROOT, "registry", "status-history.json"))


def check_every_pdf_link_opens(site_dir: str) -> None:
    """Every link to a PDF of the site's own, on the pages at the site's top, leads to a file of the built site. (On
    the day of v0.2 the six links under the papers' titles and the letter's sheet were dead on the live site: CI's
    site job has the PDFs under their download names only. Only where the PDFs were built: a fast local build has none.)"""
    import glob
    if not glob.glob(os.path.join(site_dir, "paper", "*.pdf")):
        return
    bad = []
    for fp in sorted(glob.glob(os.path.join(site_dir, "*.html"))):
        txt = open(fp, encoding="utf-8").read()
        for m in re.finditer(r"""href=["']([^"'#?]+\.pdf)["']""", txt):
            href = m.group(1)
            if "://" in href:
                continue
            if not os.path.isfile(os.path.join(site_dir, href)):
                bad.append(f"{os.path.basename(fp)}: {href}")
    assert not bad, f"links to PDFs that are not in the site: {bad}"


def check_titles(site_dir: str) -> None:
    pages = [
        "index.html",
        os.path.join("s", "index.html"),
        os.path.join("s", "bell.html"),
        "method.html",
        os.path.join("status", "index.html"),
        os.path.join("status", "iaea.html"),
        os.path.join("status", "nist.html"),
        os.path.join("status", "pdg.html"),
        os.path.join("status", "codata.html"),
        os.path.join("status", "planck.html"),
        os.path.join("status", "laws.html"),
        os.path.join("status", "observations.html"),
        os.path.join("tables", "index.html"),
        os.path.join("tables", "cheatsheet.html"),
        os.path.join("tables", "cheatsheet-big.html"),
        os.path.join("tables", "nist.html"),
        os.path.join("tables", "pdg.html"),
        os.path.join("paper", "index.html"),
    ]
    for rel in pages:
        fp = os.path.join(site_dir, rel)
        txt = open(fp, encoding="utf-8").read()
        assert SITE_TITLE in txt, f"{rel} missing SITE_TITLE"
        masked = txt
        assert "Exceptional" not in masked, f"{rel} still contains 'Exceptional'"
    idx_txt = open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
    assert SITE_SUBTITLE in idx_txt, "index.html missing SITE_SUBTITLE"


def _parse_title_tex_macros() -> tuple[str, str]:
    raw = open(os.path.join(ROOT, "paper", "title.tex"), encoding="utf-8").read()
    accents = {r'\"o': "ö", r'\"{o}': "ö", r'\"a': "ä", r'\"u': "ü", r"\'e": "é"}

    def _clean(val: str) -> str:
        for k, v in accents.items():
            val = val.replace(k, v)
        return re.sub(r"\s+", " ", val).strip()

    m_t = re.search(r"\\newcommand\{\\worktitle\}\{(.*?)\}\s*$", raw, re.M)
    m_s = re.search(r"\\newcommand\{\\worksubtitle\}\{(.*?)\}\s*$", raw, re.M)
    assert m_t and m_s, "paper/title.tex missing \\worktitle or \\worksubtitle"
    return _clean(m_t.group(1)), _clean(m_s.group(1))


def check_a_jump_lands_on_its_target(site_dir: str) -> None:
    """A link from another page into a long paper lands on its passage at the first click (the owner, 19 Dec: the
    summary's links into the article "don't scroll ... always to the correct section, only when you then refresh").
    The page lays a section out only when it is on screen, so the landing script (a) lays out the target's own
    section before it measures, (b) tries again on a timer while the jump is fresh, not only when a scroll ends, and
    (c) still stops at the reader's first wheel, touch or key."""
    import site_common
    js = site_common.anchor_landing_script()
    assert "contentVisibility" in js and "wbsec" in js, "the landing script does not lay out the target's section"
    assert "setInterval" in js and "clearInterval" in js, "the landing script does not try again on a timer"
    assert "'wheel'" in js and "'keydown'" in js, "the landing script does not stop for the reader"
    art = open(os.path.join(site_dir, "article.html"), encoding="utf-8").read()
    assert "contentVisibility" in art, "article.html does not carry the landing script"
    print("ok  a jump into a long paper lays out its target's section and tries again until it has landed")


def check_abstract_and_title_from_latex(site_dir: str) -> None:
    """Items 1 & 2: title, subtitle and abstract come from paper/title.tex and paper/abstract.tex only."""
    import build_site_pages as bsp

    tex_title, tex_subtitle = _parse_title_tex_macros()
    assert SITE_TITLE == tex_title, (SITE_TITLE, tex_title)
    assert SITE_SUBTITLE == tex_subtitle, (SITE_SUBTITLE, tex_subtitle)

    sc_src = re.sub(r"\s+", " ", open(os.path.join(ROOT, "tools", "site_common.py"), encoding="utf-8").read())
    om_tpl = re.sub(r"\s+", " ", open(os.path.join(ROOT, "scripts", "one_map_template.html"), encoding="utf-8").read())
    assert tex_title not in sc_src and tex_subtitle not in sc_src, "tools/site_common.py still types title/subtitle"
    assert tex_title not in om_tpl and tex_subtitle not in om_tpl, "scripts/one_map_template.html still types title/subtitle"

    abs_raw = open(os.path.join(ROOT, "paper", "abstract.tex"), encoding="utf-8").read()
    abs_lines = [ln for ln in abs_raw.splitlines() if not ln.lstrip().startswith("%")]
    abs_paras = [p.strip() for p in re.split(r"\n\s*\n", "\n".join(abs_lines).strip()) if p.strip()]
    assert len(abs_paras) >= 3, f"expected multiple paragraphs in paper/abstract.tex, got {len(abs_paras)}"

    rendered_abs = bsp._note_opening_html(ROOT)
    assert rendered_abs.strip(), "homepage abstract rendered empty"
    assert "% claim:" not in rendered_abs and "% number:" not in rendered_abs and "% not yet:" not in rendered_abs
    assert "\\input{abstract}" not in rendered_abs
    for p_tex in abs_paras:
        p_html = bsp._tex_prose_to_html(p_tex)
        assert p_html in rendered_abs, f"missing abstract paragraph in rendered HTML: {p_html[:60]}"

    idx_txt = open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
    m_lead = re.search(r"<div class=[\"']home-lead[\"']>(.*?)</div>", idx_txt, re.S)
    assert m_lead, "index.html missing <div class='home-lead'>...</div> for rendered abstract"
    # on the home page the abstract's promises are links to the pages that keep them (the owner, 19 Dec: "the name
    # ledger could be underlined and linked to the ledger"): the words are the abstract's, unchanged, each linked
    # phrase stands in it, and each page exists
    lead = m_lead.group(1).strip()
    assert re.sub(r"<a class='lead-link' href='[^']*'>(.*?)</a>", r"\1", lead) == rendered_abs.strip(), \
        "index.html intro, its links taken out, does not equal rendered paper/abstract.tex"
    want = {"target": "status/index.html", "the modem": "visuals/index.html", "66 hydrogen levels": "status/nist.html",
            "2539 nuclear bindings": "status/iaea.html", "ledger": "ledger.html",
            "swapped to see what breaks": "dependence.html", "not yet reached": "status/observations.html",
            "the history": bsp.REPO_URL + "/commits/main"}
    assert dict(bsp.home_abstract_links(ROOT)) == want, dict(bsp.home_abstract_links(ROOT))
    for phrase, href in want.items():
        assert lead.count(f"<a class='lead-link' href='{href}'>{phrase}</a>") == 1, f"home abstract: no link on '{phrase}'"
        if href.startswith("https://"):      # the history is the repository's own, on GitHub
            continue
        page, _, anchor = href.partition("#")
        assert os.path.isfile(os.path.join(site_dir, page)), f"home abstract links a missing page: {page}"
        if anchor:
            assert f'id="{anchor}"' in open(os.path.join(site_dir, page), encoding="utf-8").read(), href

    # on the note's page the summary carries no number, like the abstract: it stands before the argument, and the
    # numbering starts at the first paragraph of the body (the owner, 19 Dec: "we start then with 1, the sky")
    note_txt = open(os.path.join(site_dir, "note.html"), encoding="utf-8").read()
    m_s = re.search(r'<span id="summary\."[^>]*>(.*?)</span>\s', note_txt, re.S)
    assert m_s and 'class="num"' not in m_s.group(1), "note.html: the summary is numbered"
    assert re.search(r'<span id="the-sky\."[^>]*><span class="num">1</span>', note_txt), "note.html: the sky is not 1"
    m_toc = re.search(r'<details class="wbtoc" id="wbtoc">(.*?)</details>', note_txt, re.S)
    assert m_toc and '<a href="#summary.">Summary</a>' in m_toc.group(1), "note.html contents: the summary is numbered"
    # the contents beside a paper end with its references, so a reader sees at a glance that it has them (19 Dec)
    for lvl in ("note", "letter", "article"):
        t = open(os.path.join(site_dir, f"{lvl}.html"), encoding="utf-8").read()
        toc_l = re.search(r'<details class="wbtoc" id="wbtoc">(.*?)</details>', t, re.S).group(1)
        assert re.findall(r'<a href="#([^"]+)"', toc_l)[-1] == "bibliography", f"{lvl}.html contents do not end with the references"

    # the home page shows the pyramid's top in order: title, subtitle, abstract, summary, then the rest (19 Dec)
    rendered_sum = bsp._summary_html(ROOT)
    assert rendered_sum.strip() and "% claim:" not in rendered_sum, "homepage summary rendered empty or with ties"
    m_sum = re.search(r"<div class=[\"']home-summary[\"']>(.*?)</div>", idx_txt, re.S)
    assert m_sum, "index.html missing <div class='home-summary'>...</div> for rendered paper/summary.tex"
    # the summary's results are links too, each to its passage of the article (not the book, which is the long form) or its data page (19 Dec): the words are
    # the summary's, every '% link:' line of paper/summary.tex is on the page once, and its page exists
    summ = m_sum.group(1).strip()
    assert re.sub(r"<a class='lead-link' href='[^']*'>(.*?)</a>", r"\1", summ) == rendered_sum.strip(), \
        "index.html summary, its links taken out, does not equal rendered paper/summary.tex"
    sum_links = bsp.home_links(ROOT, "summary.tex")
    assert len(sum_links) >= 20, f"the summary has {len(sum_links)} link lines"
    for must in ("Schwarzschild's metric", "Einstein's equations", "Born's rule", "Bell's inequality", "Koide's formula",
                 "one ledger", "proven in Lean 4"):
        assert must in dict(sum_links), f"the summary's links lack: {must}"
    for phrase, href in sum_links:
        assert summ.count(f"<a class='lead-link' href='{href}'>{html.escape(phrase)}</a>") == 1, f"home summary: no link on '{phrase}'"
        page, _, anchor = href.partition("#")
        assert os.path.isfile(os.path.join(site_dir, page)), f"home summary links a missing page: {href}"
        if anchor:
            assert f'id="{anchor}"' in open(os.path.join(site_dir, page), encoding="utf-8").read(), f"home summary: no anchor {href}"
    order = [idx_txt.index(html.escape(tex_title)), idx_txt.index("hero-subtitle"), m_lead.start(), m_sum.start(),
             idx_txt.index("start-card")]
    assert order == sorted(order), f"home page order (title, subtitle, abstract, summary, rest): {order}"

    first_title = re.compile(r"exceptional[ _-]?universe", re.I)   # retired 10 Dec: no built page names it (16 Dec)
    stale = []
    for dirpath, _dirs, names in os.walk(site_dir):
        for nm in names:
            if nm.endswith((".html", ".json", ".js", ".txt", ".xml")):
                fp = os.path.join(dirpath, nm)
                if first_title.search(open(fp, encoding="utf-8", errors="replace").read()):
                    stale.append(os.path.relpath(fp, site_dir))
    assert not stale, f"the first title on {len(stale)} built page(s): {stale[:20]}"
    for lvl in ("note", "letter", "article", "book"):
        fp = os.path.join(site_dir, f"{lvl}.html")
        txt = open(fp, encoding="utf-8").read()
        head_title = txt.split("</title>", 1)[0]
        assert tex_title in head_title, f"{lvl}.html <title> missing worktitle"
        assert "The Exceptional Universe" not in head_title, f"{lvl}.html <title> still has old title"
        assert "\\worktitle" not in txt and "\\worksubtitle" not in txt, f"{lvl}.html has unexpanded title macros"
        assert f'<h1 class="title">{html.escape(tex_title)}</h1>' in txt or tex_title in txt.split("</article>", 1)[0], f"{lvl}.html missing worktitle h1"
        assert tex_subtitle in txt.split("</article>", 1)[0], f"{lvl}.html missing worksubtitle"
        m_q = re.search(r"<blockquote>(.*?)</blockquote>", txt, re.S)
        assert m_q, f"{lvl}.html missing blockquote abstract"
        q_body = m_q.group(1)
        assert "\\input{abstract}" not in q_body, f"{lvl}.html has unresolved \\input{{abstract}}"
        assert "% claim:" not in q_body and "% number:" not in q_body and "% not yet:" not in q_body
        plain_q = re.sub(r"\s+", " ", re.sub(r"<[^>]+>", "", q_body))
        assert "How much of established physics" in plain_q and "They are the roadmap" in plain_q, f"{lvl}.html abstract incomplete"


def check_front_page(site_dir: str) -> None:
    idx_txt = open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
    assert f'<p class="hero-subtitle">{html.escape(SITE_SUBTITLE)}</p>' in idx_txt, "index.html missing .hero-subtitle"
    putin_count = sum(1 for s in config.SETTINGS.values() if s.kind == "put in")
    assert f"{putin_count} put in" in idx_txt, putin_count
    assert "Put in / adopted" not in idx_txt

    latest: dict[str, dict] = {}
    for fp in sorted(glob.glob(os.path.join(ROOT, "registry", "results", "*.jsonl"))):
        with open(fp, encoding="utf-8") as f:
            for line in f:
                if line.strip():
                    r = json.loads(line)
                    latest[r["id"]] = r
    open_by_kind = collections.Counter(r.get("kind") for r in latest.values() if r.get("status") == "open")
    expected_sub = f"all sections: debts {open_by_kind['debt']}, questions {open_by_kind['question']}, leads {open_by_kind['lead']}"
    assert "open items" in idx_txt
    assert expected_sub in idx_txt, expected_sub
    for sec_id in ('id="where-it-stands"', 'id="questions-and-answers"', 'id="counts"'):
        assert sec_id in idx_txt, sec_id
    site_css = open(os.path.join(site_dir, "site.css"), encoding="utf-8").read()
    assert ".hero .hero-subtitle" in site_css
    m_sub = re.search(r"\.hero \.hero-subtitle\s*\{([^}]*)\}", site_css)
    assert m_sub, "site.css missing .hero .hero-subtitle rule"
    sub_rule = m_sub.group(1)
    assert "font-style: italic" in sub_rule and "var(--muted)" in sub_rule, sub_rule
    assert ".result-list" in site_css and ".result-entry" in site_css
    assert ".table-scroll" in site_css
    assert "grid-template-columns: minmax(0, 1fr)" in site_css
    assert "overflow-wrap: anywhere" in site_css
    assert "test_every_row_holds_its_tolerance_or_is_off_on_purpose" not in idx_txt
    assert 'class="kpi"' not in idx_txt and "class='kpi'" not in idx_txt
    s_idx = open(os.path.join(site_dir, "s", "index.html"), encoding="utf-8").read()
    assert "<th>Title</th><th>Says</th>" in s_idx
    assert "<th>Open</th>" not in s_idx


def check_homepage_no_doubling(site_dir: str) -> None:
    """Step 00.5: homepage shows each dataset (plus Laws & Observations) once as a glance; details live on status pages."""
    idx_txt = open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
    # up to the section's script: the bars by field are a section inside it (19 Dec)
    stands = idx_txt.split('id="where-it-stands"', 1)[1].split("<script", 1)[0]
    names = [html.unescape(n).strip() for n in re.findall(r"class=['\"]sb-glance-name['\"]>([^<]+)<", stands)]
    expected_names = ["Laws", "Observations", "PDG", "IAEA", "NIST", "CODATA", "Planck"]
    assert names == expected_names, f"expected glances once in order {expected_names}, got {names}"
    assert 'id="reaches"' not in idx_txt and 'id="misses"' not in idx_txt, "index.html still has doubled #reaches/#misses"
    assert "<th>Data set</th>" not in idx_txt, "index.html still repeats dataset summary table"

    # Detail from removed homepage cards lives on the status pages (PDG off reasons + missing, laws/obs notes & proofs)
    pdg_html = open(os.path.join(site_dir, "status", "pdg.html"), encoding="utf-8").read()
    pdg = json.load(open(os.path.join(ROOT, "sheets", "pdg.json"), encoding="utf-8"))
    for r in pdg.get("rows") or []:
        if r.get("off"):
            assert f"id='pdg-{r['key']}'" in pdg_html, r["key"]
            assert html.escape(r.get("off_reason") or "off") in pdg_html, r["key"]
    for m in pdg.get("missing") or []:
        assert html.escape(m["pdgid"]) in pdg_html, m["pdgid"]

    obs_html = open(os.path.join(site_dir, "status", "observations.html"), encoding="utf-8").read()
    obs_data = json.load(open(os.path.join(site_dir, "status", "observations.json"), encoding="utf-8"))
    for ent in obs_data["entries"][:10]:
        if ent.get("summary_text"):
            assert html.escape(ent["summary_text"]) in obs_html, ent["id"]

    laws_html = open(os.path.join(site_dir, "status", "laws.html"), encoding="utf-8").read()
    laws_data = json.load(open(os.path.join(site_dir, "status", "laws.json"), encoding="utf-8"))
    for ent in laws_data["entries"][:10]:
        if ent.get("summary_text"):
            assert html.escape(ent["summary_text"]) in laws_html, ent["id"]


def check_claims_theme(site_dir: str) -> None:
    claims_css = open(os.path.join(site_dir, "claims", "claims.css"), encoding="utf-8").read()
    assert "prefers-color-scheme: dark" in claims_css
    assert '[data-theme="dark"]' in claims_css
    assert ".cite-box" in claims_css
    sample = open(os.path.join(site_dir, "claims", "CRY-2094.html"), encoding="utf-8").read()
    assert "class='cite-box'" in sample
    assert "background:#f6f6f2" not in sample
    assert "id='wbtheme'" in sample
    assert os.path.isfile(os.path.join(site_dir, "claims", "H-001.html"))
    # old-map records get no page; their published address forwards to the record on the map
    for old_id in ("BOD-001", "CRY-025"):
        stub = open(os.path.join(site_dir, "claims", f"{old_id}.html"), encoding="utf-8").read()
        assert f"url=../progress.html#{old_id}" in stub, old_id
        assert "cite-box" not in stub and len(stub) < 1000, old_id


def check_the_bar_links_the_source() -> None:
    """The top bar links the source code on GitHub, visibly external (rule 11)."""
    from site_common import REPO_URL, SITE_NAV_EXTERNAL, site_nav
    assert SITE_NAV_EXTERNAL == (("repo", "GitHub", REPO_URL),), f"the top bar's link to the source: {SITE_NAV_EXTERNAL}"
    bar = site_nav("read")
    m = re.search(rf"<a\b([^>]*href=['\"]{re.escape(REPO_URL)}['\"][^>]*)>", bar)
    assert m, f"the top bar does not link the source code: {bar}"
    m_cls = re.search(r"class=['\"]([^'\"]*)['\"]", m.group(1))
    cls = set((m_cls.group(1) if m_cls else "").split())
    assert {"repo", "external", "iconlink"}.issubset(cls), f"GitHub bar link classes {cls!r} missing required classes"


def check_nav(site_dir: str) -> None:
    """Every page carries the one site menu: same items, same order, its section marked, every link resolving
    (tools/check_site_nav.py)."""
    import tempfile
    from build_site_pages import render_shell
    from check_site_nav import check_page, check_site_nav
    from site_common import SITE_NAV_ITEMS, SITE_SECTIONS
    # 6 top-level sections beside Home (Read, Method, Tools, Status, Claims, About); no working words in menu labels
    sec_keys = [s[0] for s in SITE_SECTIONS]
    assert sec_keys == ["read", "method", "tools", "status", "claims", "about"], sec_keys
    sec_labels = {s[0]: s[1] for s in SITE_SECTIONS}
    assert sec_labels == {
        "read": "Read",
        "method": "Method",
        "tools": "Tools",
        "status": "Status",
        "claims": "Claims",
        "about": "About",
    }, sec_labels
    about_row = dict((s[0], s) for s in SITE_SECTIONS)["about"]
    assert about_row[2] == "how-it-was-made.html" and about_row[3] == (), about_row
    nav_keys = [k for k, _lab, _href in SITE_NAV_ITEMS]
    assert nav_keys == ["home", "read", "method", "tools", "status", "claims", "about"], nav_keys
    sec_pages = {s[0]: [lab for _, lab, _ in s[3]] for s in SITE_SECTIONS}
    assert sec_pages["read"] == ["Note", "Letter", "Article", "Book", "Questions", "Answers"], sec_pages["read"]
    assert sec_pages["method"] == ["Method", "Ledger", "Proofs", "Progress"], sec_pages["method"]
    # Tools submenu order is owned by check_tools_section; Status submenu order is owned by check_status_menu_order
    assert sec_pages["claims"] == [], sec_pages["claims"]
    assert sec_pages["about"] == [], sec_pages["about"]

    working_menu_re = re.compile(r"\b(?:sheet|sheets|unskewed|big sheet|a3|crystal|one map)\b", re.I)
    for sk, slab, _href, pages in SITE_SECTIONS:
        assert not working_menu_re.search(slab), f"working word in section label {slab!r}"
        for _pk, plab, _phref in pages:
            assert not working_menu_re.search(plab), f"working word in page label {plab!r}"
            if sk == "tools":
                assert plab.lower() != "overview", "Tools landing page must be named Tables, not Overview"

    # Every section's one-line purpose lives in site-words.tex and docs/SITE-NAV.md
    from site_words import sw
    for sk in sec_keys:
        purpose = sw(f"nav.purpose_{sk}")
        assert len(purpose.split()) >= 3, (sk, purpose)
    nav_doc = open(os.path.join(ROOT, "docs", "SITE-NAV.md"), encoding="utf-8").read()
    assert "how the framework is built and checked" in nav_doc.lower()
    assert "how to use it" in nav_doc.lower()
    assert "who made it and why" in nav_doc.lower()
    # the sections' purposes stand in SITE-NAV.md (above); the method page holds the method only (17 Dec)
    made_p = os.path.join(site_dir, "how-it-was-made.html")
    assert os.path.isfile(made_p), "missing site/how-it-was-made.html"
    made_html = open(made_p, encoding="utf-8").read()
    assert "How this was made" in made_html.split("</title>", 1)[0], "how-it-was-made.html <title> missing 'How this was made'"
    assert re.search(r"<h1\b[^>]*>How this was made</h1>", made_html), "how-it-was-made.html missing <h1>How this was made</h1>"
    m_made_bar = re.search(r"<header class=['\"]sitebar(?: fixed)?['\"]><nav\b[^>]*>(.*?)</nav></header>", made_html, re.S)
    assert m_made_bar and re.search(r"<a\b[^>]*aria-current=['\"]page['\"][^>]*>About</a>", m_made_bar.group(1)), (
        "how-it-was-made.html top bar must mark About as aria-current='page'"
    )
    assert "class='subnav'" not in made_html and 'class="subnav"' not in made_html and "<div class='subbar" not in made_html, (
        "how-it-was-made.html must have no .subnav second bar"
    )

    for old_map_red in (os.path.join(site_dir, "map", "index.html"), os.path.join(site_dir, "map.html")):
        assert not os.path.exists(old_map_red), f"stale redirect stub {old_map_red} should not exist (Rule 11)"
    # Claims index: the contents at the side, as the papers have them (the owner, 18 Dec: "a sidebar with the contents
    # ... then we don't need the jump to part thing anymore"): at most 6 parts on top (not the 100+ section wall), each
    # part's sections folded under it, every link landing on a heading of the page
    claims_idx = open(os.path.join(site_dir, "claims", "index.html"), encoding="utf-8").read()
    assert "claims-jump" not in claims_idx, "claims/index.html still carries the jump-to-part line"
    m_toc = re.search(r"<details class='wbtoc' id='wbtoc'[^>]*>(.*?)</details>\s*<div class='claims-body'>", claims_idx, re.S)
    assert m_toc, "claims/index.html has no contents at the side (details.wbtoc before .claims-body)"
    part_links = re.findall(r"<li class='t1'>(?:<details class='wbch'><summary>)?<a href='#([^']+)'>", m_toc.group(1))
    assert 4 <= len(part_links) <= 6, part_links
    toc_links = re.findall(r"<a href='#([^']+)'>", m_toc.group(1))
    assert len(toc_links) > len(part_links), "the parts' sections are not under them"
    missing = [t for t in toc_links if f"id='{t}'" not in claims_idx]
    assert not missing, f"contents links with no heading: {missing[:5]}"
    # Every built Tools section page carries the exact Tools second bar in order (the holodeck is parked, 16 Dec)
    expected_tools_labels = ["Visuals", "Tables", "Hypercube", "Feynman diagrams", "Dependence"]
    for rel in ("tables/index.html", "hypercube/index.html", "feynman.html", "dependence.html", "visuals/index.html"):
        tpage = open(os.path.join(site_dir, rel), encoding="utf-8").read()
        m_sub = re.search(r"<div class=['\"]subbar(?: fixed)?['\"]><div class=['\"]subbar-in['\"]><p class=['\"]subnav['\"]>(.*?)</p>", tpage, re.S)
        assert m_sub, f"{rel}: missing Tools .subbar/.subnav"
        got_labels = [html.unescape(re.sub(r"<[^>]+>", "", x)).strip() for x in re.findall(r"<a\b[^>]*>(.*?)</a>", m_sub.group(1), re.S)]
        assert got_labels == expected_tools_labels, f"{rel}: Tools bar {got_labels} != {expected_tools_labels}"

    # Every section page puts the section line in a .subbar right after </header>, before the page title
    for rel in (
        "note.html", "book.html", "method.html", "progress.html", "proofs.html",
        "feynman.html", "dependence.html", "tables/index.html", "visuals/index.html", "hypercube/index.html",
        "status/index.html", "status/iaea.html", "status/nist.html", "status/pdg.html",
        "status/codata.html", "status/planck.html", "status/laws.html", "status/observations.html",
    ):
        page = open(os.path.join(site_dir, rel), encoding="utf-8").read()
        assert page.count("<p class='subnav'>") == 1, rel
        h1_m = re.search(r"<h1[\s>]", page)
        assert h1_m, f"{rel}: missing <h1>"
        assert page.index("</header>") < page.index("<div class='subbar") < page.index("<p class='subnav'>") < h1_m.start(), rel
    site_css = open(os.path.join(site_dir, "site.css"), encoding="utf-8").read()
    for token in ("max-width: 480px", ".gh-ico", ".gh-lbl", ".wbtheme .wbt"):
        assert token in site_css, token
    idx = open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
    assert 'class="quick-links"' not in idx
    n, probs = check_site_nav(site_dir)
    assert n > 0, "no pages in site/"
    assert not probs, f"{len(probs)} menu problem(s), e.g. " + "; ".join(probs[:5])

    # Rule 1 repeated-nav checks: 5+ top-bar/section-line links in <p> or <ul> fail; single body links pass
    with tempfile.TemporaryDirectory() as td:
        for rel in ("index.html", "note.html", "letter.html", "article.html", "book.html", "questions.html",
                    "method.html", "feynman.html", "how-it-was-made.html", "progress.html",
                    "proofs.html", "proofs-old.html", "visuals/index.html", "tables/index.html",
                    "tables/cheatsheet-unskewed.html", "tables/cheatsheet.html", "tables/cheatsheet-big.html",
                    "hypercube/index.html", "tables/pdg.html", "tables/nist.html",
                    "status/index.html", "status/pdg.html", "status/nist.html", "status/iaea.html",
                    "status/codata.html", "status/planck.html", "claims/index.html"):
            p = os.path.join(td, rel)
            os.makedirs(os.path.dirname(p), exist_ok=True)
            open(p, "w", encoding="utf-8").write("<html></html>")
        open(os.path.join(td, "site.css"), "w", encoding="utf-8").write(site_css)
        cache: dict[str, str] = {}
        bad_p = render_shell("Test", active="home", body=(
            "<p><a href='note.html'>Note</a> · <a href='letter.html'>Letter</a> · "
            "<a href='article.html'>Article</a> · <a href='book.html'>Book</a> · <a href='progress.html'>Progress</a></p>"
        ))
        assert any("Rule 1" in pr for pr in check_page(td, "index.html", bad_p, cache)), "expected <p> repeated nav to fail"
        bad_ul = render_shell("Test", active="home", body=(
            "<ul><li><a href='note.html'>Note</a></li><li><a href='letter.html'>Letter</a></li>"
            "<li><a href='article.html'>Article</a></li><li><a href='book.html'>Book</a></li>"
            "<li><a href='progress.html'>Progress</a></li></ul>"
        ))
        assert any("Rule 1" in pr for pr in check_page(td, "index.html", bad_ul, cache)), "expected <ul> repeated nav to fail"
        good_body = render_shell("Test", active="home", body=(
            "<p>Read <a href='note.html'>the note</a> or <a href='method.html'>the method</a> in full.</p>"
        ))
        assert check_page(td, "index.html", good_body, cache) == []
        from site_common import ANALYTICS_HEAD
        assert "location.hostname === 'physics.misera.org'" in ANALYTICS_HEAD, "ANALYTICS_HEAD must guard on physics.misera.org"
        assert not re.search(
            r"<script\b[^>]*\bsrc\s*=\s*['\"]https://static\.cloudflareinsights\.com/beacon\.min\.js['\"]",
            ANALYTICS_HEAD,
            re.I,
        ), "ANALYTICS_HEAD must not emit an unguarded <script src=...beacon.min.js>"
        assert any("analytics beacon" in pr for pr in check_page(td, "index.html", good_body.replace(ANALYTICS_HEAD, ""), cache))
        assert any("analytics beacon" in pr for pr in check_page(td, "index.html", good_body.replace(ANALYTICS_HEAD, ANALYTICS_HEAD + ANALYTICS_HEAD), cache))
        unguarded = "<script type='module' src='https://static.cloudflareinsights.com/beacon.min.js' data-cf-beacon='{\"token\": \"x\"}'></script>"
        assert any("analytics beacon" in pr for pr in check_page(td, "index.html", good_body.replace(ANALYTICS_HEAD, unguarded), cache))


SHEET_ITEM_PAGES = (
    ("tables/cheatsheet-big.html", "One-page table"),
    ("tables/cheatsheet.html", "By subject"),
    ("tables/cheatsheet-unskewed.html", "Machine view"),
)


def three_sides_from_tex() -> tuple[list[str], list[str]]:
    """The book's three-sides table (paper/book/three-sides.tex): its column headings and its block headings."""
    tex = open(os.path.join(ROOT, "paper", "book", "three-sides.tex"), encoding="utf-8").read()
    body = tex.split("\\begin{longtable}", 1)[1].split("\\end{longtable}", 1)[0]
    cols = re.findall(r"\\textbf\{(the (?:machine|modem|observer))\}", body)
    blocks = [b.strip() for b in re.findall(r"\\multicolumn\{4\}\{@\{\}(?:l|p\{[^{}]*\}@\{\})\}\{\\itshape ([^\\]+?)\s*\\mk", body)]
    return cols, blocks


def check_tools_section(site_dir: str) -> None:
    """Clicking Tools opens Visuals (18 Dec; Tables until then); its bar is Visuals (first since 18 Dec), Tables, Hypercube, Feynman diagrams; the
    Tables page's meat is the book's three-sides table; the holodeck is parked (not built, not on the menu)."""
    from site_common import SITE_NAV_ITEMS, SITE_SECTIONS
    tools_row = dict((s[0], s) for s in SITE_SECTIONS)["tools"]
    assert [lab for _k, lab, _h in tools_row[3]] == ["Visuals", "Tables", "Hypercube", "Feynman diagrams", "Dependence"], tools_row[3]
    assert "Two stars" not in [lab for _k, lab, _h in tools_row[3]] and "Atom" not in [lab for _k, lab, _h in tools_row[3]], tools_row[3]
    assert tools_row[3][1][2] == "tables/index.html" and tools_row[3][0][2] == "visuals/index.html", tools_row[3]
    assert dict((k, h) for k, _l, h in SITE_NAV_ITEMS)["tools"] == "visuals/index.html"   # Tools opens Visuals (18 Dec)
    idx = open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
    m_bar = re.search(r"<nav class='sitenav'[^>]*>(.*?)</nav>", idx, re.S)
    assert m_bar and re.search(r"<a href='visuals/index.html'[^>]*>Tools</a>", m_bar.group(1)), "Tools in the top bar must open Visuals"
    nav_doc = open(os.path.join(ROOT, "docs", "SITE-NAV.md"), encoding="utf-8").read()
    assert "| `Tools` | `Visuals · Tables · Hypercube · Feynman diagrams · Dependence`" in nav_doc
    # the three sheets: item pages under Tables, a breadcrumb back to Tables, no second bar
    tables = open(os.path.join(site_dir, "tables", "index.html"), encoding="utf-8").read()
    for rel, label in SHEET_ITEM_PAGES:
        page = open(os.path.join(site_dir, rel), encoding="utf-8").read()
        assert "class='subnav'" not in page, f"{rel}: an item page under Tables carries no second bar"
        m_crumb = re.search(r"<p class='breadcrumb'[^>]*>(.*?)</p>", page, re.S)
        assert m_crumb and "href='index.html'>Tables</a>" in m_crumb.group(1) and label in m_crumb.group(1), rel
        name = rel.removeprefix("tables/")
        assert f"href='{name}'" in tables or f'href="{name}"' in tables, rel
    # the Tables page's meat: the book's three-sides table, its three columns and every block heading
    cols, blocks = three_sides_from_tex()
    assert cols == ["the machine", "the modem", "the observer"], cols
    assert len(blocks) >= 5, blocks
    # the three sides come as small tables, one a block (16 Dec), between id='three-sides' and the storeys' table
    m_ts = re.search(r"id=['\"]three-sides['\"](.*?)id=['\"]t-storeys['\"]", tables, re.S)
    assert m_ts, "tables/index.html: no id='three-sides' before the storeys (the book's three-sides table)"
    ts = m_ts.group(1)
    assert "<table" in ts, "the three-sides section has no table"
    ts_text = " ".join(html.unescape(re.sub(r"<[^>]+>", " ", ts)).split())
    for c in cols:
        assert c in ts_text, f"three-sides table on Tables lacks column {c!r}"
    for b in blocks:   # a block's heading is its question, capitalised
        assert b.lower() in ts_text.lower(), f"three-sides table on Tables lacks block heading {b!r}"
    assert "../claims/" in ts, "the three-sides table keeps its marks (links to the claims)"
    assert "../book/" in ts, "the three-sides table links its book section"
    assert "../hypercube/index.html" in tables
    # the holodeck is parked (16 Dec): not built, not on the menu
    assert not os.path.exists(os.path.join(site_dir, "holodeck", "index.html")), "the holodeck is parked: site/holodeck/ is not built"


def check_book_chapters_nav(site_dir: str) -> None:
    """Every book chapter page (site/book/*.html) carries Read's second bar (Book marked aria-current='page') and no breadcrumb."""
    from check_site_nav import check_page

    book_dir = os.path.join(site_dir, "book")
    chapters = sorted(fn for fn in os.listdir(book_dir) if fn.endswith(".html")) if os.path.isdir(book_dir) else []
    assert chapters, f"no book chapter pages found in {book_dir}"
    assert "references.html" in chapters, "missing book/references.html"
    expected_read_labels = ["Note", "Letter", "Article", "Book", "Questions", "Answers"]
    css_cache: dict[str, str] = {}
    for fn in chapters:
        rel = f"book/{fn}"
        txt = open(os.path.join(book_dir, fn), encoding="utf-8").read()
        m_sub = re.search(
            r"</header>\s*<div class=['\"]subbar(?: fixed)?['\"]><div class=['\"]subbar-in['\"]><p class=['\"]subnav['\"]>(.*?)</p></div></div>",
            txt,
            re.S,
        )
        assert m_sub, f"{rel}: missing Read's .subbar/.subnav directly after </header>"
        links = re.findall(r"<a\b([^>]*)>(.*?)</a>", m_sub.group(1), re.S)
        got_labels = [html.unescape(re.sub(r"<[^>]+>", "", inner)).strip() for _attrs, inner in links]
        assert got_labels == expected_read_labels, f"{rel}: Read bar {got_labels} != {expected_read_labels}"
        cur = [
            html.unescape(re.sub(r"<[^>]+>", "", inner)).strip()
            for attrs, inner in links
            if re.search(r"aria-current=['\"]page['\"]", attrs)
        ]
        assert cur == ["Book"], f"{rel}: expected Book marked aria-current='page', got {cur}"
        assert "class='breadcrumb'" not in txt and 'class="breadcrumb"' not in txt, (
            f"{rel}: book chapter page must not carry a .breadcrumb"
        )
        probs = check_page(site_dir, rel, txt, css_cache)
        assert not probs, f"{rel}: check_page problems: {probs}"


def check_method(site_dir: str) -> None:
    if not os.path.isfile(os.path.join(ROOT, "METHOD.md")):
        return
    txt = open(os.path.join(site_dir, "method.html"), encoding="utf-8").read()
    note_txt = open(os.path.join(site_dir, "note.html"), encoding="utf-8").read()
    idx_txt = open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
    from site_common import section_by_key
    assert "href='method.html'" in note_txt
    assert "<a href='method.html' aria-current='page'>Method</a> · <a href='ledger.html'>Ledger</a> · <a href='proofs.html'>Proofs</a> · <a href='progress.html'>Progress</a></p>" in txt
    assert "how-it-was-made.html" not in txt.split("<div class='subbar", 1)[1].split("</div></div>", 1)[0]
    method_sec = section_by_key("method")
    assert method_sec is not None and [lab for _, lab, _ in method_sec[3]] == ["Method", "Ledger", "Proofs", "Progress"], method_sec
    about_sec = section_by_key("about")
    assert about_sec is not None and about_sec[1] == "About" and about_sec[2] == "how-it-was-made.html" and about_sec[3] == (), about_sec
    answers_sec = idx_txt.split('id="questions-and-answers"', 1)[1].split("</section>", 1)[0]
    assert 'href="method.html"' in answers_sec, "home: the line to the Method page"
    # the method page is an essay (17 Dec): its principles and the closing table of checks, no layout of the code
    assert '<section id="code"' not in txt, "method.html: the code's layout is CONTRIBUTING.md's"
    for token in ("test_config", "test_numbers", "test_sides", "test_targets"):
        assert token in txt, token
    for kind, rel in re.findall(r"https://github\.com/modemuser/physics/(blob|tree)/main/([^'\"#?]+)", txt):
        target = os.path.join(ROOT, rel)
        if kind == "blob":
            assert os.path.isfile(target), f"method.html broken GitHub blob link: {rel}"
        else:
            assert os.path.isdir(target), f"method.html broken GitHub tree link: {rel}"
    check_method_titles(site_dir, txt)


def check_method_titles(site_dir: str, txt: str) -> None:
    """The method page's headings are short titles (17 Dec: "the titles of the method sections are whole sentences,
    and it doesn't look good in the contents sidebar"): every heading at most ten words after its number, the
    contents sidebar lists "n. title" for each section of the essay and the closing table, each section's full
    sentence still stands in it, every rule-n anchor stands, and every link to #rule-n anywhere in the built site
    resolves."""
    import tomllib
    with open(os.path.join(ROOT, "procedure", "rules.toml"), "rb") as f:
        d = tomllib.load(f)
    rules = d["section"]          # the essay's sections (17 Dec), each a principle under "n. title"
    plain = lambda h: " ".join(html.unescape(re.sub(r"<[^>]+>", "", h)).replace("\u2019", "'").split())   # noqa: E731
    art = txt.split('<article class="wb">', 1)[1].split("</article>", 1)[0]
    heads = [plain(h) for h in re.findall(r"<h[1-6]\b[^>]*>(.*?)</h[1-6]>", art, re.S)]
    # ten words since 19 Dec: the owner approved the essay's headings, the longest of ten words (five before)
    long = [h for h in heads if len(re.sub(r"^\d+\.\s+", "", h).split()) > 10]
    assert long == [], f"method.html headings over ten words: {long}"
    toc = re.search(r'<details class="wbtoc" id="wbtoc">(.*?)</details>', txt, re.S)
    assert toc, "method.html has no contents sidebar"
    listed = [plain(a) for a in re.findall(r"<a\b[^>]*>(.*?)</a>", toc.group(1), re.S)]
    want = [f"{r['number']}. {r['title']}" for r in rules] + ["What holds each principle"]
    missing = [w for w in want if w not in listed]
    assert missing == [], f"method.html's contents sidebar lacks the short titles {missing}; it lists {listed}"
    for k, r in enumerate(rules):
        start = txt.find(f'id="rule-{r["number"]}"')
        assert start >= 0, f"method.html: no anchor rule-{r['number']}"
        nxt = txt.find(f'id="rule-{rules[k + 1]["number"]}"', start) if k + 1 < len(rules) else txt.find("What holds each principle", start)
        sec = plain(txt[start:nxt])
        sentence = " ".join(str(r["short"]).replace("`", "").split())
        assert sentence in sec, f"method.html: rule {r['number']}'s full sentence is not in its section: {sentence!r}"
        assert re.search(r"<strong>", txt[start:nxt]), f"method.html: rule {r['number']}'s sentence is not bold"
    ids: dict[str, set[str]] = {}
    bad: list[str] = []
    for path in glob.glob(os.path.join(site_dir, "**", "*.html"), recursive=True):
        page = open(path, encoding="utf-8", errors="replace").read()
        for href in re.findall(r"href=[\"']([^\"']*#rule-\d+)[\"']", page):
            base, anchor = href.split("#", 1)
            target = os.path.normpath(os.path.join(os.path.dirname(path), base)) if base else path
            if target not in ids:
                ids[target] = set(re.findall(r"\bid=[\"']([^\"']+)[\"']", open(target, encoding="utf-8").read())) \
                    if os.path.isfile(target) else set()
            if anchor not in ids[target]:
                bad.append(f"{os.path.relpath(path, site_dir)} -> {href}")
    assert bad == [], f"links to #rule-n that do not resolve: {bad}"


def check_method_citations(site_dir: str) -> None:
    """Target (the owner, 18 Dec: "there are citations that are just links to DOIs ... We have standards!"): the
    method page cites published work as the papers do: a numbered mark at the citation, linked to the page's list of
    references; one entry a work, whole and with its DOI, numbered in order of first citation; every entry cited, every
    citation with its entry; and no link to doi.org anywhere but in that list."""
    import tomllib
    txt = open(os.path.join(site_dir, "method.html"), encoding="utf-8").read()
    with open(os.path.join(ROOT, "procedure", "rules.toml"), "rb") as f:
        rules = tomllib.load(f)
    prose = [rules["preface"]] + [s["body"] for s in rules["section"]] + [rules["closing"]]
    keys: list[str] = []
    for k in re.findall(r"\[@([A-Za-z0-9:_-]+)\]", "\n".join(prose)):
        if k not in keys:
            keys.append(k)
    assert keys, "the method cites no published work by key (procedure/rules.toml, [@key])"
    assert 'id="refs"' in txt, "method.html has no list of references"
    body, refs = txt.split('id="refs"', 1)
    refs = refs.split("</article>", 1)[0]
    assert "doi.org" not in body, "method.html links to doi.org outside its list of references"
    assert "[@" not in body, "method.html shows a raw citation key"
    assert re.search(r'<h[1-3][^>]*>References</h[1-3]>\s*<div $', body), "the list of references has no heading References"
    cited: list[str] = []
    for k, n in re.findall(r'<a href="#ref-([^"]+)"[^>]*>(\d+)</a>', body):
        if k not in cited:
            cited.append(k)
        assert int(n) == cited.index(k) + 1, f"method.html: {k} is marked [{n}], not in order of first citation"
    listed = re.findall(r'<div id="ref-([^"]+)" class="csl-entry"', refs)
    assert cited == keys, f"method.html cites {cited}; rules.toml cites {keys}"
    assert listed == keys, f"method.html lists {listed}; cited, in order of first citation: {keys}"
    bib = open(os.path.join(ROOT, "paper", "refs.bib"), encoding="utf-8").read()
    for k in keys:
        m = re.search(r"(?ms)^@\w+\{" + re.escape(k) + r",(.*?)^\}", bib)
        assert m, f"{k}: no entry in paper/refs.bib"
        doi = re.search(r"(?m)^\s*doi\s*=\s*\{(.*)\},?\s*$", m.group(1))
        entry = refs.split(f'<div id="ref-{k}"', 1)[1].split('<div id="ref-', 1)[0]
        if doi:
            assert f'href="https://doi.org/{doi.group(1)}"' in entry, f"method.html: {k}'s entry does not link its DOI"
    print(f"ok  the method page cites {len(keys)} works by key, each listed once with its DOI")


def check_cited(site_dir: str) -> None:
    """The rule of addresses (a section by its key, a result by its id; no list of sent links): every key stands in
    book.html and every record has its claims page; book.html#bell and claims/CRY-2094.html are instances."""
    import tempfile
    import check_urls as CU
    from check_site_nav import check_promised_addresses, promised_keys_and_ids

    keys, ids = promised_keys_and_ids()
    rule = CU.AddressRule.read()
    assert "bell" in keys and rule.kind("https://physics.misera.org/book.html#bell") == "section"
    assert "CRY-2094" in ids and rule.kind("https://physics.misera.org/claims/CRY-2094.html") == "result"
    assert check_promised_addresses(site_dir) == []

    with tempfile.TemporaryDirectory() as td:
        os.makedirs(os.path.join(td, "claims"), exist_ok=True)
        open(os.path.join(td, "book.html"), "w", encoding="utf-8").write("<html><body><h3 id='bell'>Bell</h3></body></html>")
        open(os.path.join(td, "claims", "CRY-2094.html"), "w", encoding="utf-8").write("<html><body>CRY-2094</body></html>")
        assert check_promised_addresses(td, ["bell"], ["CRY-2094"]) == []

        os.remove(os.path.join(td, "claims", "CRY-2094.html"))
        assert any("claims/CRY-2094.html" in p for p in check_promised_addresses(td, ["bell"], ["CRY-2094"]))

        open(os.path.join(td, "claims", "CRY-2094.html"), "w", encoding="utf-8").write("<html><body>CRY-2094</body></html>")
        open(os.path.join(td, "book.html"), "w", encoding="utf-8").write("<html><body><h3>Bell</h3></body></html>")
        assert any("book.html#bell" in p for p in check_promised_addresses(td, ["bell"], ["CRY-2094"]))


def check_scoreboard_contract(site_dir: str) -> None:
    """Item 4 contract tests: five glances, categorical classes, editions from package, drill-down and anchors."""
    import build_scoreboard as bs
    from site_common import SITE_CSS, SITE_SECTIONS

    class _MockScoreboard:
        @staticmethod
        def table():
            return [
                {"data set": "iaea", "entry": "He-4", "Z": 2, "N": 2, "group": "Z=2 (He)",
                 "measured": 28.2957, "uncertainty": 0.0001, "ours": 28.2957, "class": "input",
                 "sigma": 0.0, "relative": 0.0, "test": "observer/nuclei/test_chart.py::test_helium4", "unit": "MeV", "section": "nuclei"},
                {"data set": "iaea", "entry": "Fe-56", "Z": 26, "N": 30, "group": "Z=26 (Fe)",
                 "measured": 492.2595, "uncertainty": 0.002, "ours": 492.41, "class": "close",
                 "sigma": 75.0, "relative": 0.0003, "test": "observer/nuclei/test_chart.py::test_chart", "unit": "MeV", "section": "nuclei"},
                {"data set": "nist", "entry": "H (Z=1)", "Z": 1, "group": "Elements",
                 "measured": 13.5984, "uncertainty": 1e-11, "ours": 13.598, "class": "within error",
                 "sigma": 0.5, "relative": 3e-5, "test": "test_site_status.py::test_nist_status_matches_package", "unit": "eV", "section": "atom"},
                {"data set": "nist", "entry": "H I n=2 (2p 1/2)", "group": "Hydrogen levels",
                 "measured": 0.25, "uncertainty": 1e-7, "ours": 0.250003, "class": "close",
                 "sigma": 30.0, "relative": 1.2e-5, "test": "observer/light/test_kernel.py::test_hydrogen_levels_and_lines_from_light_kernel", "unit": "B1", "section": "atom"},
                {"data set": "pdg", "entry": "m_mu/m_e", "group": "leptons",
                 "measured": 206.76828, "uncertainty": 5e-6, "ours": 206.76926, "class": "close",
                 "sigma": 196.0, "relative": 4.7e-6, "test": "observer/particles/test_koide_table.py::test_T3_the_lepton_mass_ratios", "unit": "", "section": "masses"},
                {"data set": "pdg", "entry": "m_u", "group": "quarks",
                 "measured": 2.16, "uncertainty": 0.07, "ours": None, "class": "not yet",
                 "sigma": None, "relative": None, "test": "observer/particles/test_colour_table.py::test_T2_the_up_quark_ratios", "unit": "MeV", "section": "masses"},
                {"data set": "codata", "entry": "fine-structure constant", "group": "universal",
                 "measured": 0.0072973525643, "uncertainty": 1.1e-12, "ours": 0.00729735256, "class": "input",
                 "sigma": 0.0, "relative": 0.0, "test": "test_config.py::test_put_ins_and_constants_live_in_config", "unit": "", "section": "alpha"},
                {"data set": "codata", "entry": "proton-electron mass ratio", "group": "atomic",
                 "measured": 1836.152673426, "uncertainty": 3.2e-8, "ours": 1840.0, "class": "missed",
                 "sigma": 1.2e8, "relative": 0.0021, "test": "test_one_text.py::test_title_file_defines_title_and_subtitle", "unit": "", "section": "nuclei"},
                {"data set": "planck", "entry": "H0", "group": "Base LCDM",
                 "measured": 67.66, "uncertainty": 0.42, "ours": None, "class": "not yet",
                 "sigma": None, "relative": None, "test": "observer/spacetime/test_jacobson.py::test_einstein_from_horizons", "unit": "km/(Mpc s)", "section": "gravity"},
            ]

        @staticmethod
        def summary():
            return {
                "iaea": {"within error": 0, "close": 1, "missed": 0, "input": 1, "not yet": 0, "total": 2},
                "nist": {"within error": 1, "close": 1, "missed": 0, "input": 0, "not yet": 0, "total": 2},
                "pdg": {"within error": 0, "close": 1, "missed": 0, "input": 0, "not yet": 1, "total": 2},
                "codata": {"within error": 0, "close": 0, "missed": 1, "input": 1, "not yet": 0, "total": 2},
                "planck": {"within error": 0, "close": 0, "missed": 0, "input": 0, "not yet": 1, "total": 1},
            }

    sb_data = bs.build_scoreboard_data(ROOT, scoreboard_mod=_MockScoreboard)
    assert sb_data["available"] is True
    assert tuple(sb_data["classes"]) == bs.CLASSES
    assert tuple(sb_data["order"]) == bs.DATASETS
    mock_rows = _MockScoreboard.table()
    mock_sum = _MockScoreboard.summary()
    for ds in bs.DATASETS:
        ds_obj = sb_data["datasets"][ds]
        assert len(ds_obj["entries"]) == mock_sum[ds]["total"]
        assert ds_obj["summary"] == mock_sum[ds]
        assert "spread" in ds_obj, f"missing spread on {ds}"
        for sp_k in ("compared", "median", "within_1pct", "within_01pct", "p95", "scale_max", "scale_mid"):
            assert sp_k in ds_obj["spread"], (ds, sp_k)
        raw_ds = [r for r in mock_rows if r["data set"] == ds]
        for ent, raw in zip(ds_obj["entries"], raw_ds):
            assert ent["entry"] == raw["entry"]
            assert ent["class"] == raw["class"]
            assert ent["measured"] == raw["measured"]
            assert ent["uncertainty"] == raw["uncertainty"]
            assert ent["ours"] == raw["ours"]
            assert ent["sigma"] == raw["sigma"]
            assert ent["relative"] == raw["relative"]
            assert ent["test"] == raw["test"]

    glances_html = bs.render_glances_section(sb_data)
    assert 'id="where-it-stands"' in glances_html
    assert 'id="sb-ladder"' not in glances_html and 'id="sb-ladder-cv"' not in glances_html, (
        "Ladder of scales must be dropped in favour of the five glances"
    )
    assert glances_html.count('class="sb-legend"') == 1
    leg_block = glances_html.split('class="sb-legend"', 1)[1].split('<div class="sb-glances"', 1)[0]
    for tok in ("sb-ramp", "below measured", "exact", "above measured", "within error", "input", "not yet", "−p95", "+p95"):
        assert tok in leg_block, f"diverging legend missing {tok!r}"
    for ds in bs.DATASETS:
        assert f'href="status/{ds}.html"' in glances_html
        panel_html = bs.render_dataset_scoreboard_panel(sb_data, ds)
        sp = sb_data["datasets"][ds]["spread"]
        p95_s = bs._fmt_pct(sp["scale_max"])
        p_leg = panel_html.split('class="sb-legend"', 1)[1].split('class="sb-bar"', 1)[0]
        assert f"−{p95_s}" in p_leg and f"+{p95_s}" in p_leg, (ds, p95_s, p_leg)
        for ent in sb_data["datasets"][ds]["entries"]:
            assert f'id="{html.escape(ent["anchor"])}"' in panel_html

    # Diverging signed-log scale scaled symmetrically to each dataset's scale_max (p95)
    assert bs.diverging_t(None, 0.01) is None
    assert bs.diverging_t(0.0, 0.01) == 0.0
    assert bs.diverging_t(0.01, 0.01) == 1.0 and bs.diverging_t(-0.01, 0.01) == -1.0
    assert bs.diverging_t(0.05, 0.01) == 1.0 and bs.diverging_t(-0.05, 0.01) == -1.0
    assert 0.0 < bs.diverging_t(1e-4, 0.01) < bs.diverging_t(1e-3, 0.01) < bs.diverging_t(5e-3, 0.01) < bs.diverging_t(0.01, 0.01)
    s_test = 0.012
    mid_test = (s_test / 10.0) * (math.sqrt(11.0) - 1.0)
    assert abs(bs.diverging_t(mid_test, s_test) - 0.5) < 1e-9
    assert bs.diverging_t(-0.002, 0.01) == -bs.diverging_t(0.002, 0.01)

    # Item 1 scale order: PDG, IAEA, NIST, CODATA, Planck (SITE_SECTIONS['status'] order checked in check_status_menu_order)
    assert bs.DATASETS == ("pdg", "iaea", "nist", "codata", "planck"), bs.DATASETS
    glance_order = re.findall(r'data-sb-dataset="([a-z]+)"', glances_html.split('<div class="sb-glances">', 1)[1])
    assert glance_order == ["pdg", "iaea", "nist", "codata", "planck"], glance_order

    import csv
    from physics.data import codata
    from physics.data import iaea as NM
    from physics.data import pdg as PM
    from physics.data import planck as SM
    assert codata.edition() in glances_html
    assert str(PM.summaries()[0]["edition"]) in glances_html
    with open(os.path.join(NM.DATA, "iaea_ground_states.csv"), encoding="utf-8") as f:
        iaea_date = str((next(csv.DictReader(f), None) or {}).get("Extraction_date") or "").strip()
    planck_ref = SM.reference()
    m_py = re.search(r"Planck Collaboration\s+(\d{4})", planck_ref)
    m_tab = re.search(r"\((Paper\s+[IVX]+)\),\s*(Table\s+\d+)", planck_ref)
    assert m_py and m_tab, planck_ref
    assert "NIST" in glances_html and "IAEA" in glances_html and "Planck 2018" in glances_html
    assert "Paper VI, Table 2" in glances_html and "2023-10-18" in glances_html
    assert iaea_date and iaea_date in glances_html
    assert f"Planck {m_py.group(1)}" in glances_html
    assert f"{m_tab.group(1)}, {m_tab.group(2)}" in glances_html

    for tok in ("--sb-neg-full:", "--sb-neg-mid:", "--sb-neutral:", "--sb-pos-mid:", "--sb-pos-full:", "--sb-ring:", "--sb-hatch:", "--sb-notyet:", "--sb-notyet-stroke:"):
        assert tok in SITE_CSS, f"SITE_CSS missing {tok}"
    assert '@media (max-width: 640px)' in SITE_CSS and "grid-auto-flow: column" in SITE_CSS
    assert "view-transition-name" in glances_html

    idx_txt = open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
    assert 'id="where-it-stands"' in idx_txt
    assert idx_txt.index('id="where-it-stands"') < idx_txt.index('id="questions-and-answers"')
    for ds in bs.DATASETS:
        assert f'href="status/{ds}.html"' in idx_txt
        assert os.path.isfile(os.path.join(site_dir, "status", f"{ds}.html"))


def _eq_num(a: object, b: object) -> bool:
    if a is None and b is None:
        return True
    if isinstance(a, (int, float)) and isinstance(b, (int, float)):
        af, bf = float(a), float(b)
        if math.isnan(af) and math.isnan(bf):
            return True
        return abs(af - bf) <= 1e-12 * max(1.0, abs(af), abs(bf))
    return a == b


def check_scoreboard_live() -> None:
    """Item 1: live site/status/scoreboard.json, five glances, section 1.1, and status pages match physics.observer.scoreboard."""
    import build_scoreboard as bs
    from physics.observer import scoreboard

    site_dir = os.path.join(ROOT, "site")
    sb = json.load(open(os.path.join(site_dir, "status", "scoreboard.json"), encoding="utf-8"))
    assert sb["available"] is True, "scoreboard.json available must be True"
    live_summary = scoreboard.summary()
    live_rows = list(scoreboard.table())
    idx_txt = open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
    assert "Awaiting physics.observer.scoreboard" not in idx_txt, "homepage still says Awaiting physics.observer.scoreboard"
    stands_sec = idx_txt.split('id="where-it-stands"', 1)[1].split("</section>", 1)[0]
    assert ">slot<" not in stands_sec and "slot" not in re.findall(r"<span class=['\"]sb-glance-total['\"]>([^<]*)<", stands_sec), "stray slot label in glances"

    by_ds_live: dict[str, list] = {ds: [] for ds in bs.DATASETS}
    for r in live_rows:
        ds = str(r.dataset).strip().lower()
        assert ds in by_ds_live, ds
        by_ds_live[ds].append(r)

    for ds in bs.DATASETS:
        ds_upper = {"iaea": "IAEA", "nist": "NIST", "pdg": "PDG", "codata": "CODATA", "planck": "Planck"}[ds]
        raw_ds = by_ds_live[ds]
        if ds == "nist":
            qed_by_key = {r.key: r for r in scoreboard.nist_hydrogen_rows(with_lamb=True)}
            raw_ds = [qed_by_key.get(r.key, r) for r in raw_ds]
            exp_sum = {k: sum(1 for r in raw_ds if r.klass == k) for k in bs.CLASSES}
            exp_sum["total"] = len(raw_ds)
        else:
            exp_sum = live_summary[ds_upper]
        got_sum = sb["datasets"][ds]["summary"]
        for k in bs.CLASSES + ("total",):
            assert got_sum[k] == exp_sum[k], (ds, k, got_sum[k], exp_sum[k])
        assert f'href="status/{ds}.html"' in idx_txt or f"href='status/{ds}.html'" in idx_txt

        # Glance card matches typical-deviation main line + within-error/input/not-yet second line
        m_card = re.search(rf'data-sb-dataset="{ds}".*?</article>', stands_sec, re.S)
        assert m_card, f"missing glance card for {ds}"
        card_html = m_card.group(0)
        assert f">{exp_sum['total']}<" in card_html, (ds, exp_sum["total"])
        within = exp_sum["within error"]
        compared = within + exp_sum["close"] + exp_sum["missed"]
        inp = exp_sum["input"]
        not_yet = exp_sum["not yet"]
        assert compared + inp + not_yet == exp_sum["total"]

        comp_rels = sorted(
            abs(float(r.relative))
            for r in raw_ds
            if r.klass in ("within error", "close", "missed")
            and r.relative is not None
            and math.isfinite(float(r.relative))
        )
        nonlim_rels = sorted(
            abs(float(r.relative))
            for r in raw_ds
            if r.klass in ("within error", "close", "missed")
            and r.relative is not None
            and math.isfinite(float(r.relative))
            and not r.is_limit
        )
        got_sp = sb["datasets"][ds]["spread"]
        assert got_sp["compared"] == compared == len(comp_rels), (ds, got_sp, compared, len(comp_rels))
        exp_med = bs._percentile(comp_rels, 0.5) if comp_rels else None
        assert _eq_num(got_sp["median"], exp_med), (ds, got_sp["median"], exp_med)
        assert got_sp["within_1pct"] == sum(1 for v in comp_rels if v <= 0.01)
        assert got_sp["within_01pct"] == sum(1 for v in comp_rels if v <= 0.001)
        p95_src = nonlim_rels if nonlim_rels else comp_rels
        exp_p95 = bs._percentile(p95_src, 0.95) if p95_src else 1.0
        assert _eq_num(got_sp["p95"], exp_p95), (ds, got_sp["p95"], exp_p95)

        exp_sub = f"{within} within error · {inp} input · {not_yet} not yet"
        assert html.escape(exp_sub) in card_html, (ds, exp_sub, card_html)
        page_txt = open(os.path.join(site_dir, "status", f"{ds}.html"), encoding="utf-8").read()
        assert html.escape(exp_sub) in page_txt, (ds, "dataset panel sub counts line")
        if ds == "nist":
            hp = sb["datasets"]["nist"]["nist_parts"]["hydrogen"]
            hfp = sb["datasets"]["nist"]["nist_parts"]["hf_ionization"]
            exp_h_line = f"Hydrogen (Lamb shift): {hp['count']} · median {bs._fmt_rel(hp['median'])} rel. · {hp['within_error']}/{hp['count']} within error"
            exp_hf_line = f"Hartree–Fock ionization: {hfp['count']} · median {bs._fmt_pct(hfp['median'])}"
            assert html.escape(exp_h_line) in card_html, (exp_h_line, card_html)
            assert html.escape(exp_hf_line) in card_html, (exp_hf_line, card_html)
            assert html.escape(exp_h_line) in page_txt, (exp_h_line, page_txt)
            assert html.escape(exp_hf_line) in page_txt, (exp_hf_line, page_txt)
        else:
            if compared > 0 and exp_med is not None:
                exp_main = f"{compared} compared · median {bs._fmt_pct(exp_med)} · {got_sp['within_1pct']} within 1% · {got_sp['within_01pct']} within 0.1%"
            else:
                exp_main = f"{compared} compared"
            assert html.escape(exp_main) in card_html, (ds, exp_main, card_html)
            assert html.escape(exp_main) in page_txt, (ds, "dataset panel counts lines")

        if compared > 0:
            assert "sb-bar-compared" in card_html
        if inp > 0:
            assert "sb-bar-input" in card_html
        if not_yet > 0:
            assert "sb-bar-notyet" in card_html

        # Every normalized entry equals its physics.observer.scoreboard.table() row, unique anchors in HTML
        entries = sb["datasets"][ds]["entries"]
        assert len(entries) == len(raw_ds) == exp_sum["total"]
        anchors = [e["anchor"] for e in entries]
        assert len(anchors) == len(set(anchors)), f"duplicate anchors in {ds}"
        p95_s = bs._fmt_pct(got_sp["scale_max"])
        page_leg = page_txt.split('class="sb-legend"', 1)[1].split('class="sb-bar"', 1)[0]
        assert f"−{p95_s}" in page_leg and f"+{p95_s}" in page_leg, (ds, p95_s, page_leg)
        for ent, raw in zip(entries, raw_ds):
            assert ent["entry"] == raw.name
            assert ent["class"] == raw.klass, (ds, raw.name, ent["class"], raw.klass)
            assert _eq_num(ent["measured"], raw.measured), (ds, raw.name, ent["measured"], raw.measured)
            assert _eq_num(ent["uncertainty"], raw.uncertainty), (ds, raw.name, ent["uncertainty"], raw.uncertainty)
            assert _eq_num(ent["ours"], raw.ours), (ds, raw.name, ent["ours"], raw.ours)
            assert _eq_num(ent["sigma"], raw.sigma), (ds, raw.name, ent["sigma"], raw.sigma)
            assert _eq_num(ent["relative"], raw.relative), (ds, raw.name, ent["relative"], raw.relative)
            assert (ent["test"] or None) == (raw.test or None), (ds, raw.name, ent["test"], raw.test)
            assert ent["unit"] == raw.unit
            assert ent["quantity"] == raw.quantity
            assert _eq_num(ent["compared"], raw.compared)
            if ent["test"]:
                assert "/blob/main/src/python/physics/tests/" in ent["test_url"] and "#L" in ent["test_url"], (ds, ent["test"], ent["test_url"])
            assert f'id="{html.escape(ent["anchor"])}"' in page_txt or f"id='{html.escape(ent["anchor"])}'" in page_txt
            assert isinstance(ent.get("scale_m"), (int, float)) and math.isfinite(ent["scale_m"]) and ent["scale_m"] > 0, (
                ds, ent["entry"], ent.get("scale_m")
            )

    # Item 1 & C.1 dataset-specific picture structures & units on live scoreboard
    from physics.data import pdg as PM
    from physics.math import units as MU
    from physics.observer.particles import pdg_views as PV
    pv_units = {c.key: str(c.unit or "") for c in PV.COMPARISONS}
    for ds in bs.DATASETS:
        for ent in sb["datasets"][ds]["entries"]:
            fn_str = ent.get("function") or ""
            exp_ou = pv_units.get(fn_str.split(":", 1)[1], ent["unit"]) if fn_str.startswith("physics.observer.particles.pdg_views:") else ent["unit"]
            assert ent.get("ours_unit") == exp_ou, (ds, ent["entry"], ent.get("ours_unit"), exp_ou)

    pdg_entries_by_name = {
        e["entry"]: e
        for e in sb["datasets"]["pdg"]["entries"]
        if e["class"] != "not yet"
    }
    mu_ent = pdg_entries_by_name["mu MASS"]
    exp_mu_meas = PM.mass("S004").value / PM.mass("S003").value
    exp_mu_ours = next(c for c in PV.COMPARISONS if c.key == "muon_electron_ratio").predict()
    assert mu_ent["unit"] == "MeV" and mu_ent["ours_unit"] == "", mu_ent
    assert abs(float(mu_ent["compared"]) - 206.7682827) < 1e-4 and abs(float(mu_ent["ours"]) - 206.769) < 0.01
    assert abs(float(mu_ent["compared"]) - exp_mu_meas) < 1e-9 and abs(float(mu_ent["ours"]) - exp_mu_ours) < 1e-9
    for nm, exp_u in (
        ("tau MASS", ""),
        ("p MASS (MeV)", ""),
        ("u-QUARK MASS", ""),
        ("d-QUARK MASS", ""),
        ("t-Quark Mass (Direct Measurements)", ""),
        ("t-Quark Electric Charge", "e"),
    ):
        if nm in pdg_entries_by_name:
            assert pdg_entries_by_name[nm]["ours_unit"] == exp_u, (nm, pdg_entries_by_name[nm])

    pdg_txt = open(os.path.join(site_dir, "status", "pdg.html"), encoding="utf-8").read()
    assert "206.77 MeV" not in pdg_txt and "206.770 MeV" not in pdg_txt and "206.769 MeV" not in pdg_txt, (
        "pdg.html must not attach MeV to dimensionless m_mu/m_e ratio"
    )
    m_mu_row = re.search(r'<tr id="mu-MASS"[^>]*>(.*?)</tr>', pdg_txt, re.S)
    assert m_mu_row, "pdg.html table missing #mu-MASS row"
    mu_tds = re.findall(r"<td[^>]*>(.*?)</td>", m_mu_row.group(1), re.S)
    # tolerance: HTML table cell formats dimensionless m_mu/m_e to 5 significant digits (206.77; rounding <= 0.005)
    assert "MeV" not in mu_tds[4] and abs(float(mu_tds[4]) - exp_mu_ours) < 0.005, f"mu MASS Ours cell wrong: {mu_tds[4]}"
    assert f"{exp_mu_meas:.3f}" in mu_tds[3], f"mu MASS Measured cell should lead with compared ratio: {mu_tds[3]}"

    pdg_json_txt = open(os.path.join(site_dir, "status", "pdg.json"), encoding="utf-8").read()
    sb_json_txt = open(os.path.join(site_dir, "status", "scoreboard.json"), encoding="utf-8").read()
    assert "delta = alpha omega" not in pdg_txt and "delta = alpha omega" not in pdg_json_txt and "delta = alpha omega" not in sb_json_txt
    assert "4αω" not in pdg_txt and "4αω" not in pdg_json_txt and "4αω" not in sb_json_txt

    pdg_panels = {e.get("pdg_panel") for e in sb["datasets"]["pdg"]["entries"]}
    assert pdg_panels.issubset({"sm", "mesons-8", "baryons-8", "charm", "bottom", "other"}) and None not in pdg_panels, pdg_panels
    assert {"sm", "mesons-8", "baryons-8", "charm", "bottom"}.issubset(pdg_panels), pdg_panels
    assert all(e.get("pdg_particle") for e in sb["datasets"]["pdg"]["entries"]), "every PDG row needs pdg_particle for drawer"
    assert "id='sb-pdg-drawer'" in pdg_txt

    nist_h = [e for e in sb["datasets"]["nist"]["entries"] if e.get("strip") == "hydrogen"]
    assert len(nist_h) == len(list(scoreboard.nist_hydrogen_rows(with_lamb=True))) == 106, len(nist_h)
    for h_ent in nist_h:
        assert "h_n" in h_ent and h_ent["h_n"] is not None, h_ent
        assert "h_l" in h_ent, h_ent
    nist_txt = open(os.path.join(site_dir, "status", "nist.html"), encoding="utf-8").read()
    assert "sb-nist-h-drawer" in nist_txt

    cod_groups = sb["datasets"]["codata"]["groups"]
    assert cod_groups == ["SI defining", "universal", "electromagnetic", "atomic and nuclear", "physico-chemical"], cod_groups
    si_def = [e for e in sb["datasets"]["codata"]["entries"] if e["group"] == "SI defining"]
    assert len(si_def) == len(MU.SI_DEFINING) == 7, [e["entry"] for e in si_def]

    planck_roles = {e.get("planck_role") for e in sb["datasets"]["planck"]["entries"]}
    assert planck_roles == {"budget", "base", "derived"}, planck_roles
    assert sb["datasets"]["planck"].get("budget"), "Planck payload must include universe budget"

    # IAEA uses per-dataset p95 (~1.23%) so colour ramp spans shell closures cleanly
    iaea_sp = sb["datasets"]["iaea"]["spread"]
    # tolerance: 0.05 keeps IAEA p95 on the ~1% shell-closure scale (actual ~0.0123)
    assert iaea_sp["p95"] < 0.05, iaea_sp
    iaea_ts = sorted(
        abs(bs.diverging_t(e["relative"], iaea_sp["scale_max"]))
        for e in sb["datasets"]["iaea"]["entries"]
        if e["class"] in ("within error", "close", "missed") and isinstance(e.get("relative"), (int, float))
    )
    iaea_signed_ts = sorted(
        bs.diverging_t(e["relative"], iaea_sp["scale_max"])
        for e in sb["datasets"]["iaea"]["entries"]
        if e["class"] in ("within error", "close", "missed") and isinstance(e.get("relative"), (int, float))
    )
    # tolerance: [0.15, 0.55] and IQR >= 0.25 verify the diverging ramp [-1, 1] neither collapses nor saturates (actual median ~0.304, IQR ~0.614)
    assert 0.15 <= statistics.median(iaea_ts) <= 0.55, statistics.median(iaea_ts)
    iaea_iqr = iaea_signed_ts[int(0.75 * len(iaea_signed_ts))] - iaea_signed_ts[int(0.25 * len(iaea_signed_ts))]
    assert iaea_iqr >= 0.25, iaea_iqr

    # Ladder of scales dropped; five glances sit in scale order on both homepage and status/index.html
    assert 'id="sb-ladder"' not in stands_sec and 'id="sb-ladder-cv"' not in stands_sec
    st_idx_txt = open(os.path.join(site_dir, "status", "index.html"), encoding="utf-8").read()
    assert 'class="sb-glances"' in st_idx_txt and 'id="where-it-stands"' in st_idx_txt
    assert 'id="sb-ladder"' not in st_idx_txt
    st_glances_order = re.findall(r'data-sb-dataset="([a-z]+)"', st_idx_txt.split('class="sb-glances"', 1)[1])
    assert st_glances_order == ["pdg", "iaea", "nist", "codata", "planck"], st_glances_order
    st_card_order = re.findall(r'href="(pdg|iaea|nist|codata|planck)\.html"', st_idx_txt)
    # Remove consecutive duplicates while keeping first appearance order
    seen_st = []
    for ds_nm in st_card_order:
        if ds_nm not in seen_st:
            seen_st.append(ds_nm)
    assert seen_st[:5] == ["pdg", "iaea", "nist", "codata", "planck"], seen_st


def check_nist_lamb_shift_card(site_dir: str) -> None:
    """Item B: NIST card & chart show hydrogen with the Lamb shift (deviation_summary) apart from Hartree-Fock."""
    import build_scoreboard as bs
    from physics.observer import scoreboard

    sb = json.load(open(os.path.join(site_dir, "status", "scoreboard.json"), encoding="utf-8"))
    nist_obj = sb["datasets"]["nist"]
    assert "nist_parts" in nist_obj, "scoreboard.json nist missing nist_parts"
    parts = nist_obj["nist_parts"]

    h_qed = list(scoreboard.nist_hydrogen_rows(with_lamb=True))
    h_dev = scoreboard.deviation_summary("NIST", scoreboard.HYDROGEN_QED_LAWS, kinds=("H I",))
    h_within = sum(1 for r in h_qed if r.klass == "within error")
    hf_dev = scoreboard.deviation_summary("NIST", (bs.HF_IONIZATION_LAW,), kinds=("ionization",))

    hp = parts["hydrogen"]
    assert hp["count"] == h_dev["count"] == 66, hp
    assert _eq_num(hp["median"], h_dev["median"]), (hp["median"], h_dev["median"])
    assert hp["within_error"] == h_within, (hp["within_error"], h_within)

    hfp = parts["hf_ionization"]
    assert hfp["count"] == hf_dev["count"] == 12, hfp
    assert _eq_num(hfp["median"], hf_dev["median"]), (hfp["median"], hf_dev["median"])

    # Chart entries for hydrogen carry the Lamb-shifted values & classes
    h_entries = {e["entry"]: e for e in nist_obj["entries"] if e.get("strip") == "hydrogen"}
    for r in h_qed:
        ent = h_entries[r.name]
        assert ent["class"] == r.klass, (r.name, ent["class"], r.klass)
        assert _eq_num(ent["ours"], r.ours), (r.name, ent["ours"], r.ours)
        assert ent["function"] == r.function, (r.name, ent["function"], r.function)

    # Both status/index.html and status/nist.html show hydrogen (Lamb shift) and HF ionization separately
    h_med_s = bs._fmt_rel(h_dev["median"])
    hf_med_s = bs._fmt_pct(hf_dev["median"])
    st_idx = open(os.path.join(site_dir, "status", "index.html"), encoding="utf-8").read()
    st_nist = open(os.path.join(site_dir, "status", "nist.html"), encoding="utf-8").read()
    for rel, txt in (("status/index.html", st_idx), ("status/nist.html", st_nist)):
        assert h_med_s in txt, f"{rel} missing hydrogen Lamb-shift median {h_med_s}"
        assert f"{h_within}" in txt and f"{h_dev['count']}" in txt, f"{rel} missing hydrogen within-error count"
        assert hf_med_s in txt, f"{rel} missing HF median {hf_med_s}"
        assert "79 compared" not in txt, f"{rel} still mixes 66 hydrogen + 12 HF (+1) into 79 compared"


def check_paper_sheets_on_web(site_dir: str) -> None:
    """Item 4: article.html and letter.html render 'The sheets' from package tables, and Big Sheet pans & zooms."""
    art_p = os.path.join(site_dir, "article.html")
    let_p = os.path.join(site_dir, "letter.html")
    big_p = os.path.join(site_dir, "tables", "cheatsheet-big.html")
    assert os.path.isfile(art_p), "site/article.html missing (run scripts/webbook.py)"
    assert os.path.isfile(let_p), "site/letter.html missing (run scripts/webbook.py)"
    assert os.path.isfile(big_p), "site/tables/cheatsheet-big.html missing"

    art = open(art_p, encoding="utf-8").read()
    assert 'id="the-sheets"' in art and 'class="paper-sheets"' in art, "article.html missing .paper-sheets under #the-sheets"
    assert art.index('id="the-sheets"') < art.index('class="paper-sheets"')
    assert 'class="big-sheet-pz"' in art and "big-pz-in" in art and "big-pz-out" in art, (
        "article.html missing pan-zoom Big Sheet"
    )
    assert 'href="tables/cheatsheet.html"' in art and 'href="tables/cheatsheet-big.html"' in art

    let = open(let_p, encoding="utf-8").read()
    assert 'id="the-sheets"' in let and 'class="paper-sheets"' in let, "letter.html missing .paper-sheets under #the-sheets"
    assert let.index('id="the-sheets"') < let.index('class="paper-sheets"')
    assert "cond-series" in let and "cond-star" in let, "letter.html missing condensed sheets tables"
    assert 'href="tables/cheatsheet-big.html"' in let

    big = open(big_p, encoding="utf-8").read()
    assert 'class="big-sheet-pz"' in big and "big-pz-in" in big and "big-sheet-viewport" in big, (
        "tables/cheatsheet-big.html must wrap Big Sheet in pan-and-zoom .big-sheet-pz"
    )
    assert r"4p_+p_-" in big and r"mass <span class='math inline'>\(4\alpha\omega\)</span>" not in big and "4αω" not in big, (
        "Big sheet row header must use 4p_+p_- rather than 4\\alpha\\omega"
    )
    from site_common import SITE_CSS
    assert ".big-sheet-pz" in SITE_CSS and ".big-sheet-viewport" in SITE_CSS


def check_progress_and_proofs(site_dir: str) -> None:
    """Step X: Progress (progress.html) and Proofs (proofs.html, proofs-old.html) replace one-map/crystal pages; no retired redirect stubs remain (Rule 11)."""
    from site_common import SITE_SECTIONS

    method_sec = dict((s[0], s[3]) for s in SITE_SECTIONS)["method"]
    assert ("progress", "Progress", "progress.html") in method_sec, method_sec
    assert ("proofs", "Proofs", "proofs.html") in method_sec, method_sec
    assert not any(k in ("map", "crystal") or lab in ("Map", "Crystal") for k, lab, _ in method_sec), method_sec

    method_html = open(os.path.join(site_dir, "method.html"), encoding="utf-8").read()
    subnav = method_html.split("<p class='subnav'>", 1)[1].split("</p>", 1)[0]
    assert "href='progress.html'>Progress</a>" in subnav and "href='proofs.html'>Proofs</a>" in subnav, subnav
    assert ">Map<" not in subnav and ">Crystal<" not in subnav, subnav

    for new_name, title_word, h1_word in (
        ("progress.html", "Progress", "Progress"),
        ("proofs.html", "The Lean trees", "The Lean trees"),
        ("proofs-old.html", "Top-down proofs", "Top-down proofs"),
    ):
        p = os.path.join(site_dir, new_name)
        assert os.path.isfile(p), f"missing {p}"
        txt = open(p, encoding="utf-8").read()
        assert 'http-equiv="refresh"' not in txt and "http-equiv='refresh'" not in txt, f"{new_name} must not be a redirect"
        head_t = txt.split("</title>", 1)[0]
        assert title_word in head_t and f"<h1>{h1_word}</h1>" in txt, f"{new_name} must be titled {title_word}"

    for old_name in ("one-map.html", "crystal.html", "crystal-old.html"):
        p = os.path.join(site_dir, old_name)
        assert not os.path.exists(p), f"stale redirect stub {p} should not exist (Rule 11)"
    proofs_html = open(os.path.join(site_dir, "proofs.html"), encoding="utf-8").read()
    assert "href='proofs-old.html'" in proofs_html or 'href="proofs-old.html"' in proofs_html, "proofs.html must link to proofs-old.html"
    assert "crystal-old.html" not in proofs_html, "proofs.html still links to crystal-old.html"

    # No non-redirect page links to one-map.html, crystal.html, or crystal-old.html
    old_href_re = re.compile(r"""href\s*=\s*['"](?:[^'"]*/)?(?:one-map|crystal|crystal-old)\.html(?:#[^'"]*)?['"]""", re.I)
    for dp, _dns, fns in os.walk(site_dir):
        for fn in sorted(fns):
            if not fn.endswith(".html"):
                continue
            fp = os.path.join(dp, fn)
            rel = os.path.relpath(fp, site_dir).replace(os.sep, "/")
            if rel in ("one-map.html", "crystal.html", "crystal-old.html", "map.html", "map/index.html"):
                continue
            raw = open(fp, encoding="utf-8", errors="replace").read()
            if "http-equiv='refresh'" in raw[:512] or 'http-equiv="refresh"' in raw[:512]:
                continue
            assert not old_href_re.search(raw), f"{rel} still links to retired page name: {old_href_re.search(raw).group(0)}"

    st_idx_txt = open(os.path.join(site_dir, "status", "index.html"), encoding="utf-8").read()
    assert not re.search(r"\b(?:new|old)[-\s]+map\b", st_idx_txt, re.I), "status/index.html still says new/old map"
    claims_intro = open(os.path.join(site_dir, "claims", "index.html"), encoding="utf-8").read().split("<h2", 1)[0]
    assert not re.search(r"\b(?:new|old)[-\s]+map\b", claims_intro, re.I), "claims/index.html intro still says new/old map"


def check_progress_records_graph(site_dir: str) -> None:
    """Step W: Progress little graph excludes archived records from archive date, matches current count at end, and draws timeline yellow lines."""
    import base64
    import gzip
    import shutil
    import subprocess

    prog_path = os.path.join(site_dir, "progress.html")
    raw = open(prog_path, encoding="utf-8").read()
    m_b64 = re.search(r'const B64 = "([A-Za-z0-9+/=]+)";', raw)
    assert m_b64, "missing B64 payload in progress.html"
    D = json.loads(gzip.decompress(base64.b64decode(m_b64.group(1))).decode("utf-8"))

    crystal_count = sum(
        1 for line in open(os.path.join(ROOT, "registry", "results", "crystal.jsonl"), encoding="utf-8") if line.strip()
    )

    # Check both script structure and live execution via Node (no network/socket needed)
    m_script = re.findall(r"<script>(.*?)</script>", raw, re.S)
    assert m_script, "missing scripts in progress.html"
    app_js = max(m_script, key=len)
    node_bin = shutil.which("node")
    assert node_bin, "node is required to evaluate progress.html chart script"

    harness = r"""
const fs = require('fs');
const html = fs.readFileSync(process.argv[1], 'utf8');
const scripts = [...html.matchAll(/<script>([\s\S]*?)<\/script>/g)].map(m => m[1]);
const appJs = scripts.sort((a, b) => b.length - a.length)[0];
const els = new Map();
const drawOps = [];
function makeCtx(id) {
  return {
    fillStyle: '', strokeStyle: '', lineWidth: 1, globalAlpha: 1, font: '', textBaseline: 'top',
    setTransform() {}, clearRect() {}, beginPath() {}, moveTo() {}, lineTo() {}, closePath() {},
    rect() {}, roundRect() {}, arc() {}, clip() {}, save() {}, restore() {}, setLineDash() {},
    strokeRect() {}, stroke() {}, fill() {},
    measureText(t) { return { width: String(t).length * 6 }; },
    getImageData(x, y, w, h) { return { data: new Uint8ClampedArray(w * h * 4) }; },
    putImageData() {},
    fillRect(x, y, w, h) { if (id === 'chart') drawOps.push({ op: 'fillRect', x, y, w, h, fillStyle: this.fillStyle, alpha: this.globalAlpha }); },
    fillText(t, x, y) { if (id === 'chart') drawOps.push({ op: 'fillText', text: String(t), x, y, fillStyle: this.fillStyle }); },
  };
}
function makeEl(id) {
  const el = {
    id, style: {}, dataset: {}, children: [], value: '0', innerHTML: '', textContent: '', title: '',
    clientWidth: 1200, offsetHeight: 40, width: 300, height: 52, scrollTop: 0, clientHeight: 54,
    classList: { add(){}, remove(){}, toggle(){}, contains(){ return false; } },
    setAttribute(){}, addEventListener(){}, remove(){}, appendChild(c){ this.children.push(c); return c; },
    querySelector(){ return null; }, querySelectorAll(){ return []; },
    getBoundingClientRect(){ return { left: 0, top: 0, width: 1200, height: 500 }; },
    getContext(){ return makeCtx(id); },
  };
  return el;
}
function getEl(id) { if (!els.has(id)) els.set(id, makeEl(id)); return els.get(id); }
const fakeDoc = {
  documentElement: { getAttribute: () => 'dark' },
  body: { className: 'z0', classList: { add(){}, remove(){}, toggle(){}, contains(){ return false; } }, insertAdjacentHTML(_p, h){ console.error('ERR:', h); } },
  getElementById: getEl,
  querySelector: () => null,
  querySelectorAll: () => [],
  addEventListener() {},
  createElement: () => makeEl('dyn'),
};
global.window = global;
global.addEventListener = () => {};
global.innerWidth = 1280;
global.innerHeight = 800;
global.location = { hash: '', pathname: '/progress.html', search: '' };
global.document = fakeDoc;
global.localStorage = { getItem: () => null, setItem() {} };
global.matchMedia = () => ({ matches: false, addEventListener() {} });
global.getComputedStyle = () => ({ getPropertyValue: k => ({ '--focus': '#ffd84a', '--open': '#f0715f', '--muted': '#9aa3b2', '--ink': '#e7eaf0', '--proven': '#55b4d1', '--computed': '#3a93b0', '--putin': '#e0a13a', '--quiet': '#7f899a', '--faint': '#4a5361' }[k] || '#888888') });
global.requestAnimationFrame = () => 0;
global.cancelAnimationFrame = () => {};
global.DecompressionStream = class { constructor() {} };
global.Blob = class { constructor(parts) { this.buf = Buffer.from(parts[0]); } stream() { return { pipeThrough: () => this.buf }; } };
global.Response = class { constructor(buf) { this.buf = buf; } async text() { return require('zlib').gunzipSync(this.buf).toString('utf8'); } };
(async () => {
  eval(appJs);
  await new Promise(r => setTimeout(r, 80));
  const om = window.__onemap;
  const rulerHtml = getEl('ruler').innerHTML;
  const eraMatches = [...rulerHtml.matchAll(/<i class="era" style="left:([\d.]+)%"/g)].map(m => parseFloat(m[1]));
  console.log(JSON.stringify({
    hasChartMeta: Boolean(om && om.chart),
    chart: om && om.chart ? om.chart : null,
    rulerEraPcts: eraMatches,
    fillTexts: drawOps.filter(o => o.op === 'fillText'),
    yellowRects: drawOps.filter(o => o.op === 'fillRect' && o.fillStyle === '#ffd84a' && o.h >= 50),
  }));
})();
"""
    proc = subprocess.run([node_bin, "-e", harness, prog_path], capture_output=True, text=True, check=True)
    res = json.loads(proc.stdout.strip().splitlines()[-1])
    assert res["hasChartMeta"], (
        f"progress.html missing __onemap.chart metadata; label={res['fillTexts']!r} "
        f"(total records before archive split in COUNTS = {len([r for r in D['R'] if not r.get('dm') and not r.get('gone')])})"
    )
    chart = res["chart"]
    assert chart["lastTotal"] == crystal_count, (
        f"little graph last-date total {chart['lastTotal']} != current map count {crystal_count}"
    )
    # Before Era 3 (archive start), old records counted; at Era 3 start, only unarchived current records count
    era3_idx = next(i for i, f in enumerate(D["F"]) if f["e"] == 3)
    assert chart["totals"][era3_idx - 1] > chart["totals"][era3_idx], (
        f"archived records did not drop out at Era 3 frame {era3_idx}: "
        f"{chart['totals'][era3_idx - 1]} -> {chart['totals'][era3_idx]}"
    )
    # Yellow vertical lines in #chart match #ruler's era yellow lines (same data, not typed)
    ruler_xs = [round(p / 100.0 * 300.0, 2) for p in res["rulerEraPcts"]]
    assert len(ruler_xs) >= 2, ruler_xs
    assert len(chart["eraLines"]) == len(ruler_xs), (chart["eraLines"], ruler_xs)
    for rx in ruler_xs:
        assert any(abs(op["x"] + op["w"] / 2 - rx) <= 2.0 for op in res["yellowRects"]), (
            f"missing yellow vertical line on #chart near x={rx}; got {res['yellowRects']}"
        )


START_CHOICES = (   # (site word of the label, target): the note, the visuals, the tables (the owner, 18 Dec)
    ("home.start_note", "note.html"),
    ("home.start_visuals", "visuals/index.html"),
    ("home.start_tables", "tables/index.html"),
)
START_LONGER = (("home.start_letter", "letter.html"), ("home.start_article", "article.html"),
                ("home.start_book", "book.html"))


def check_start_here_card(site_dir: str) -> None:
    """Target (the owner, 18 Dec: "On the home page, there's this box, start here, 3 ways in. I think it should be the
    note, the visuals, and the tables. And then the longer forms maybe as an addendum"): the front page's newcomer
    card offers three ways in, in this order, each label a site word with a one-line description: the note (with its
    reading time), the visuals (visuals/index.html), the tables (tables/index.html, with the measured comparisons).
    The longer forms (the letter, the article, the book, each with its reading time) follow as one short addendum
    line under the three, not as a fourth choice. It does not send a newcomer into the book first."""
    from site_words import sw
    idx_txt = open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
    assert 'id="start-here"' in idx_txt, "index.html missing newcomer card id='start-here'"
    assert idx_txt.index('id="start-here"') < idx_txt.index('id="where-it-stands"'), (
        "newcomer card should appear before Where it stands"
    )
    start_sec = idx_txt.split('id="start-here"', 1)[1].split("</section>", 1)[0]
    assert "the-theories-on-one-map" not in start_sec, "the newcomer card still sends a newcomer into the book first"
    items = re.findall(r"<p\b[^>]*class=['\"]start-choice['\"][^>]*>(.*?)</p>", start_sec, re.S)
    assert len(items) == len(START_CHOICES), f"expected {len(START_CHOICES)} ways in, found {len(items)}"
    for item, (word, target) in zip(items, START_CHOICES):
        first = re.search(r"<a href=['\"]([^'\"]+)['\"][^>]*>(.*?)</a>", item, re.S)
        assert first, f"way in {word!r} has no link"
        assert first.group(1) == target, (word, first.group(1), target)
        assert html.unescape(re.sub(r"<[^>]+>", "", first.group(2))).strip() == sw(word), (word, first.group(2))
        desc = html.unescape(re.sub(r"<[^>]+>", "", item[first.end():])).strip(" :.")
        assert desc and sw(word + "_desc").split(";")[0].strip() in desc, f"way in {word!r} lacks its one-line description"
    assert "status/index.html" in items[2], "the tables' way in should also lead to the measured comparisons"
    assert re.search(r"<span class=['\"]start-length['\"]>[^<]*\d", items[0]), "the note's way in lacks its reading time"
    m_more = re.search(r"<p\b[^>]*class=['\"]start-more['\"][^>]*>(.*?)</p>", start_sec, re.S)
    assert m_more, "the longer forms are missing as one addendum line (class='start-more') under the three ways in"
    assert start_sec.index("start-more") > start_sec.rindex("start-choice"), "the longer forms come after the three ways in"
    longer = m_more.group(1)
    assert "start-choice" not in m_more.group(0), "the longer forms are an addendum line, not a fourth way in"
    for word, target in START_LONGER:
        m = re.search(rf"<a href=['\"]{re.escape(target)}['\"][^>]*>{re.escape(html.escape(sw(word)))}</a>"
                      r"\s*\(<span class=['\"]start-length['\"]>([^<]+)</span>\)", longer)
        assert m, f"the longer forms lack {word} -> {target} with its reading time"
        assert re.search(r"\d", m.group(1)), (word, m.group(1))
    book_txt = open(os.path.join(site_dir, "book.html"), encoding="utf-8").read()
    assert 'id="the-theories-on-one-map"' in book_txt, "book.html missing #the-theories-on-one-map anchor"


def check_book_mobile_overflow(site_dir: str) -> None:
    """Batch 19 (C): inline and display math and every book table stay scrollable within the 390 px viewport."""
    site_css = open(os.path.join(site_dir, "site.css"), encoding="utf-8").read()
    # The owner, 20 Dec: a formula with an exponent sat below the line. Every inline formula had been made a
    # scrolling box centred on the line (vertical-align: middle). Now an inline formula sits on the baseline, and only
    # one wider than its line (marked mjx-wide by the page's script once MathJax has set it) is bounded and scrolls.
    m_wide = re.search(r"(?:^|\n)mjx-container\.mjx-wide\s*\{([^}]*)\}", site_css)
    assert m_wide, "site.css missing the rule for an inline formula wider than its line (mjx-container.mjx-wide)"
    rule = m_wide.group(1)
    assert "max-width: 100%" in rule and "overflow-x: auto" in rule and "inline-block" in rule, (
        f"the mjx-wide rule must bound and horizontally scroll a wide inline equation: {rule!r}"
    )
    for m in re.finditer(r"(?:^|\n)(mjx-container[^{\n]*)\{([^}]*)\}", site_css):
        sel, body = m.group(1).strip(), m.group(2)
        if "mjx-wide" in sel or '[display="true"]' in sel and ":not" not in sel:
            continue
        assert "vertical-align" not in body and "overflow" not in body, (
            f"{sel}: an inline formula must stay on the baseline (no box that scrolls or is centred): {body!r}")
    n_mathjax = 0     # the papers' pages are MathML, drawn by the browser; the others load MathJax
    for dirpath, _dirs, files in os.walk(site_dir):
        for fn in files:
            if not fn.endswith(".html") or os.path.basename(dirpath) == "claims":
                continue
            txt = open(os.path.join(dirpath, fn), encoding="utf-8").read()
            if "MathJax-script" in txt:
                n_mathjax += 1
                assert "mjx-wide" in txt, f"{os.path.join(dirpath, fn)}: loads MathJax without the script that marks a wide inline formula"
    assert n_mathjax and "MathJax-script" in open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
    book_txt = open(os.path.join(site_dir, "book.html"), encoding="utf-8").read()
    unwrapped = [
        m.group(0)
        for m in re.finditer(r"<table\b[^>]*>", book_txt)
        if not re.search(r"""class=["'](?:table-scroll|sheet-scroll|big-sheet-stage)["']""", book_txt[max(0, m.start() - 160):m.start()])
    ]
    assert not unwrapped, f"book.html has unwrapped tables: {unwrapped[:5]}"


def check_laws_and_observations(site_dir: str) -> None:
    """Batch 21 (0): Laws and Observations block in #where-it-stands, status/laws.html, status/observations.html,
    and guard that established.json states agree with their named tests."""
    import build_scoreboard as bs

    # 1. Guard: established.json state agrees with its test's actual result
    disagreements = bs.check_established_test_agreement(ROOT, run_tests=True)
    assert not disagreements, (
        f"established.json disagrees with tests ({len(disagreements)}):\n"
        + "\n".join(f"  {d}" for d in disagreements)
    )

    # 2. Computed data files exist and match registry + test-derived states
    laws_json_p = os.path.join(site_dir, "status", "laws.json")
    obs_json_p = os.path.join(site_dir, "status", "observations.json")
    assert os.path.isfile(laws_json_p), "missing site/status/laws.json"
    assert os.path.isfile(obs_json_p), "missing site/status/observations.json"
    laws_data = json.load(open(laws_json_p, encoding="utf-8"))
    obs_data = json.load(open(obs_json_p, encoding="utf-8"))

    crystal_recs = [
        json.loads(line)
        for line in open(os.path.join(ROOT, "registry", "results", "crystal.jsonl"), encoding="utf-8")
        if line.strip()
    ]
    raw_laws = [r for r in crystal_recs if r.get("name") and not r.get("part_of")]
    assert laws_data["summary"]["total"] == len(raw_laws) > 0
    assert (
        laws_data["summary"]["whole"]
        + laws_data["summary"]["part_proven"]
        + laws_data["summary"]["computed"]
        + laws_data["summary"]["open"]
        == laws_data["summary"]["total"]
    )
    assert laws_data["summary"]["in_part"] == laws_data["summary"]["part_proven"] + laws_data["summary"]["computed"]

    est_raw = json.load(open(os.path.join(ROOT, "registry", "established.json"), encoding="utf-8"))
    assert obs_data["summary"]["total"] == len(est_raw) > 0
    assert (
        obs_data["summary"]["reached"]
        + obs_data["summary"]["in_part"]
        + obs_data["summary"]["open"]
        == obs_data["summary"]["total"]
    )

    # 3. #where-it-stands on index.html and status/index.html has Laws & Observations BEFORE the 5 dataset glances,
    #    with direct filtered count links and no nested <a> tags.
    for rel in ("index.html", os.path.join("status", "index.html")):
        txt = open(os.path.join(site_dir, rel), encoding="utf-8").read()
        stands = txt.split('id="where-it-stands"', 1)[1].split("</section>", 1)[0]
        assert 'id="laws-and-observations"' in stands, f"{rel} missing #laws-and-observations"
        assert stands.index('id="laws-and-observations"') < stands.index('<div class="sb-glances">'), f"{rel} Laws & Observations must precede dataset glances"
        assert stands.index('id="laws-and-observations"') < stands.index("sb-editions"), f"{rel} Laws & Observations must precede editions note"
        href_laws = "status/laws.html" if rel == "index.html" else "laws.html"
        href_obs = "status/observations.html" if rel == "index.html" else "observations.html"
        assert f'href="{href_laws}"' in stands and f'href="{href_obs}"' in stands, rel
        m_laws = re.search(r'<article[^>]*data-sb-overview="laws".*?</article>', stands, re.S)
        m_obs = re.search(r'<article[^>]*data-sb-overview="observations".*?</article>', stands, re.S)
        assert m_laws and m_obs, f"{rel} missing Laws/Observations glance cards"
        laws_card, obs_card = m_laws.group(0), m_obs.group(0)
        for cname, ch in (("laws", laws_card), ("obs", obs_card)):
            # Verify no nested <a> tags
            depth = 0
            for tok in re.findall(r"</?a\b[^>]*>", ch, re.I):
                if tok.startswith("</"):
                    depth -= 1
                else:
                    depth += 1
                    assert depth == 1, f"nested <a> in {rel} {cname} card"
        assert f'href="{href_laws}#state=whole"' in laws_card
        assert f'href="{href_laws}#state=in-part"' in laws_card
        assert f'href="{href_laws}#state=open"' in laws_card
        assert f'href="{href_obs}#state=reached"' in obs_card
        assert f'href="{href_obs}#state=part"' in obs_card
        assert f'href="{href_obs}#state=not-evaded"' in obs_card
        assert f">{laws_data['summary']['total']}<" in laws_card
        assert f">{obs_data['summary']['total']}<" in obs_card
        assert "sb-bar-reg" in laws_card and "sb-bar-reg" in obs_card
        assert "sb-bar-filled" in laws_card and "sb-bar-part" in laws_card and "sb-bar-open" in laws_card
        assert "sb-bar-filled" in obs_card and "sb-bar-part" in obs_card and "sb-bar-open" in obs_card
        ls = laws_data["summary"]
        assert f"{ls['whole']} whole" in laws_card and f"{ls['in_part']} in part" in laws_card and f"{ls['open']} open" in laws_card
        os_ = obs_data["summary"]
        assert f"{os_['reached']} reached" in obs_card and f"{os_['in_part']} partly reached" in obs_card and f"{os_['open']} open" in obs_card

    # 4. status/laws.html and status/observations.html grouped by book chapter with clickable state filters
    laws_html = open(os.path.join(site_dir, "status", "laws.html"), encoding="utf-8").read()
    obs_html = open(os.path.join(site_dir, "status", "observations.html"), encoding="utf-8").read()
    for name, page, data in (("laws", laws_html, laws_data), ("observations", obs_html, obs_data)):
        assert f"href='../status/{name}.html' aria-current='page'" in page or f'href="../status/{name}.html" aria-current="page"' in page, name
        assert "pdg-rows" in page and "pdg-row" in page, name
        assert 'class="chapter-group"' in page or "class='chapter-group'" in page, f"{name} missing .chapter-group wrappers"
        assert 'data-filter-state="all"' in page, f"{name} missing All filter control"
        assert 'id="filter-bar"' in page, f"{name} missing filter status bar"
        assert "location.hash" in page and "hashchange" in page, f"{name} missing inline filter script"
        assert "<script src=" not in page, f"{name} must not depend on external JS libraries"
        row_states = re.findall(r"<article\b[^>]*data-state=['\"]([^'\"]+)['\"]", page)
        row_chaps = re.findall(r"<article\b[^>]*data-chapter=['\"]([^'\"]+)['\"]", page)
        assert len(row_states) == len(data["entries"]), (name, len(row_states), len(data["entries"]))
        assert len(row_chaps) == len(data["entries"]), (name, len(row_chaps), len(data["entries"]))
        if name == "laws":
            for slug in ("whole", "part-proven", "computed", "open"):
                assert f'data-filter-state="{slug}"' in page, f"laws missing filter link for {slug}"
        else:
            for k, cnt in data["summary"]["by_state"].items():
                if cnt > 0:
                    slug = k.replace("_", "-")
                    assert f'data-filter-state="{slug}"' in page, f"observations missing filter link for {slug}"
                    assert sum(1 for st in row_states if st == slug) == cnt, (slug, cnt)
        assert len(data["chapters"]) >= 5, (name, len(data["chapters"]))
        for ch in data["chapters"]:
            assert html.escape(ch["chapter"]) in page, (name, ch["chapter"])
        for ent in data["entries"][:15]:
            assert html.escape(ent["name"]) in page, (name, ent["id"])
            assert html.escape(ent["id"]) in page, (name, ent["id"])
            if ent.get("papers"):
                assert html.escape(ent["papers"]) in page, (name, ent["id"], ent["papers"])
    # the screen's figure lives on the modem page (the owner, 17 Dec: "it should go on the modem page")
    assert "screen.svg" not in laws_html and "screen-figure" not in laws_html, "status/laws.html still carries the screen"
    modem_p = os.path.join(site_dir, "visuals", "modem.html")
    if os.path.isfile(modem_p):
        assert "id='mp-p-screen'" in open(modem_p, encoding="utf-8").read(), "the modem page lacks the screen"
    assert "not_evaded" not in obs_html and "Diamonds" not in obs_html


def check_observation_anchors(site_dir: str) -> str | None:
    """Batch 24 (AQ): every Observations entry has id='H-...' and #H-... opens/scrolls cleanly beside #state=."""
    import functools
    import shutil
    import socket
    import subprocess
    import tempfile
    import threading
    import time
    import urllib.request

    obs_json_p = os.path.join(site_dir, "status", "observations.json")
    obs_html_p = os.path.join(site_dir, "status", "observations.html")
    assert os.path.isfile(obs_json_p), "missing site/status/observations.json"
    assert os.path.isfile(obs_html_p), "missing site/status/observations.html"
    obs_data = json.load(open(obs_json_p, encoding="utf-8"))
    obs_html = open(obs_html_p, encoding="utf-8").read()

    expected_ids = [e["id"] for e in obs_data["entries"]]
    assert expected_ids, "observations.json has no entries"
    assert "id='obs-" not in obs_html and 'id="obs-' not in obs_html, (
        "observations.html still uses obs-H-... ids instead of bare H-..."
    )
    article_ids = re.findall(r"<article\b[^>]*\bid=['\"]([^'\"]+)['\"]", obs_html)
    assert len(article_ids) == len(expected_ids), (
        f"expected {len(expected_ids)} article id='H-...' anchors, got {len(article_ids)}"
    )
    assert set(article_ids) == set(expected_ids), (
        f"article ids mismatch: missing={sorted(set(expected_ids) - set(article_ids))[:5]}, "
        f"extra={sorted(set(article_ids) - set(expected_ids))[:5]}"
    )
    for eid in expected_ids:
        assert f'id="{eid}"' in obs_html or f"id='{eid}'" in obs_html, f"missing anchor id={eid!r}"

    chrome_bin = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
    if not os.path.isfile(chrome_bin):
        return "skip: Chrome not installed"

    from site_shots import _CDPClient, _QuietHandler, _ThreadingHTTPServer

    def _free_port() -> int:
        with socket.socket(socket.AF_INET, socket.SOCK_STREAM) as s:
            s.bind(("127.0.0.1", 0))
            return int(s.getsockname()[1])

    abs_site = os.path.abspath(site_dir)
    handler = functools.partial(_QuietHandler, directory=abs_site)
    srv = _ThreadingHTTPServer(("127.0.0.1", 0), handler)
    http_port = srv.server_address[1]
    threading.Thread(target=srv.serve_forever, daemon=True).start()

    debug_port = _free_port()
    user_dir = tempfile.mkdtemp(prefix="obs-anchors-cdp-")
    cmd = [
        chrome_bin, "--headless=new", "--disable-gpu", "--no-sandbox", "--no-first-run",
        "--no-default-browser-check", f"--remote-debugging-port={debug_port}",
        f"--user-data-dir={user_dir}", "about:blank",
    ]
    proc = subprocess.Popen(cmd, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    cdp = None
    try:
        deadline = time.time() + 15.0
        ws_url = ""
        while time.time() < deadline:
            try:
                with urllib.request.urlopen(f"http://127.0.0.1:{debug_port}/json", timeout=1) as resp:
                    targets = json.loads(resp.read().decode("utf-8"))
                    page_targets = [t for t in targets if t.get("type") == "page" and t.get("webSocketDebuggerUrl")]
                    if page_targets:
                        ws_url = page_targets[0]["webSocketDebuggerUrl"]
                        break
            except Exception:
                time.sleep(0.1)
        assert ws_url, "timed out connecting to headless Chrome CDP"
        cdp = _CDPClient(ws_url)
        cdp.call("Page.enable")
        cdp.call("Emulation.setDeviceMetricsOverride", {"width": 1280, "height": 800, "deviceScaleFactor": 2, "mobile": False})

        def _wait_ready() -> None:
            t_end = time.time() + 8.0
            while time.time() < t_end:
                st = cdp.call("Runtime.evaluate", {"expression": "document.readyState", "returnByValue": True}).get("result", {}).get("value")
                if st == "complete":
                    break
                time.sleep(0.05)
            cdp.call(
                "Runtime.evaluate",
                {
                    "expression": "new Promise(function(r){ requestAnimationFrame(function(){ requestAnimationFrame(r); }); })",
                    "awaitPromise": True,
                    "returnByValue": True,
                },
            )

        def _inspect_entry(eid: str) -> dict:
            js = (
                f"(function(){{"
                f"var el = document.getElementById({json.dumps(eid)});"
                f"if (!el) return {{exists: false}};"
                f"var r = el.getBoundingClientRect();"
                f"var hiddenAncestor = false;"
                f"var cur = el;"
                f"while (cur && cur.nodeType === 1) {{"
                f"  if (cur.hidden || getComputedStyle(cur).display === 'none') {{ hiddenAncestor = true; break; }}"
                f"  cur = cur.parentElement;"
                f"}}"
                f"var sec = el.closest('section.chapter-group');"
                f"var btn = sec ? sec.querySelector('button.sec-toggle') : null;"
                f"var bar = document.getElementById('filter-bar');"
                f"var det = el.querySelector('details');"
                f"return {{"
                f"  exists: true,"
                f"  hidden: Boolean(el.hidden),"
                f"  hiddenAncestor: hiddenAncestor,"
                f"  ariaExpanded: btn ? btn.getAttribute('aria-expanded') : null,"
                f"  isOpenClass: el.classList.contains('is-open'),"
                f"  dataOpen: el.dataset.open || null,"
                f"  detailsOpen: det ? Boolean(det.open) : null,"
                f"  filterBarHidden: bar ? Boolean(bar.hidden) : null,"
                f"  visibleRows: document.querySelectorAll('#filter-list article.pdg-row:not([hidden])').length,"
                f"  rect: {{top: r.top, bottom: r.bottom, height: r.height, left: r.left, width: r.width}},"
                f"  innerHeight: window.innerHeight,"
                f"  scrollY: window.scrollY"
                f"}};"
                f"}})()"
            )
            return cdp.call("Runtime.evaluate", {"expression": js, "returnByValue": True}).get("result", {}).get("value", {})

        def _assert_open_and_in_view(eid: str, label: str) -> dict:
            st = _inspect_entry(eid)
            assert st.get("exists"), f"{label}: #{eid} missing"
            assert not st["hidden"] and not st["hiddenAncestor"] and st["rect"]["height"] > 0, (label, st)
            assert st["ariaExpanded"] == "true", (label, st)
            assert st["isOpenClass"] or st["dataOpen"] == "true" or st["detailsOpen"] is True, (label, st)
            assert st["rect"]["top"] >= 0 and st["rect"]["top"] < st["innerHeight"], (label, st)
            return st

        # 1. Direct load at #H-135
        cdp.call("Page.navigate", {"url": f"http://127.0.0.1:{http_port}/status/observations.html#H-135"})
        _wait_ready()
        st_direct = _assert_open_and_in_view("H-135", "direct #H-135")
        assert st_direct["filterBarHidden"] is True, st_direct

        # 2. Collapsed chapter in localStorage still expands and scrolls to #H-135 on load
        cdp.call(
            "Runtime.evaluate",
            {
                "expression": "var b=document.querySelector('[data-sec-action=\"collapse\"]'); if(b) b.click(); true;",
                "returnByValue": True,
            },
        )
        cdp.call("Page.navigate", {"url": "about:blank"})
        _wait_ready()
        cdp.call("Page.navigate", {"url": f"http://127.0.0.1:{http_port}/status/observations.html#H-135"})
        _wait_ready()
        _assert_open_and_in_view("H-135", "collapsed-chapter #H-135")
        cdp.call("Runtime.evaluate", {"expression": "try{localStorage.clear();}catch(e){} true;", "returnByValue": True})

        # 3. #state=not-evaded filtering still works cleanly beside #H-...
        cdp.call("Page.navigate", {"url": f"http://127.0.0.1:{http_port}/status/observations.html#state=not-evaded"})
        _wait_ready()
        filt_info = cdp.call(
            "Runtime.evaluate",
            {
                "expression": (
                    "(function(){"
                    "var bar=document.getElementById('filter-bar');"
                    "var vis=Array.prototype.slice.call(document.querySelectorAll('#filter-list article.pdg-row:not([hidden])'));"
                    "var h1=document.getElementById('H-001');"
                    "return {barHidden: bar ? bar.hidden : null, count: vis.length, "
                    "states: vis.map(function(e){return e.getAttribute('data-state');}), "
                    "h001Hidden: h1 ? h1.hidden : null};"
                    "})()"
                ),
                "returnByValue": True,
            },
        ).get("result", {}).get("value", {})
        exp_ne = int(obs_data["summary"]["by_state"]["not_evaded"])
        assert filt_info["barHidden"] is False, filt_info
        assert filt_info["count"] == exp_ne, (filt_info, exp_ne)
        assert all(s == "not-evaded" for s in filt_info["states"]), filt_info
        assert filt_info["h001Hidden"] is True, filt_info

        # 4. Hashchange from #state=not-evaded to #H-001 resets state filter, expands chapter, opens and scrolls #H-001
        cdp.call(
            "Runtime.evaluate",
            {
                "expression": "location.hash = '#H-001'; new Promise(function(r){ requestAnimationFrame(function(){ requestAnimationFrame(r); }); })",
                "awaitPromise": True,
                "returnByValue": True,
            },
        )
        st_h001 = _assert_open_and_in_view("H-001", "hashchange from #state=not-evaded to #H-001")
        assert st_h001["filterBarHidden"] is True and st_h001["visibleRows"] == len(expected_ids), st_h001

        # 5. Hashchange to #H-135 clears previous open entry (#H-001) and opens/scrolls #H-135
        cdp.call(
            "Runtime.evaluate",
            {
                "expression": "location.hash = '#H-135'; new Promise(function(r){ requestAnimationFrame(function(){ requestAnimationFrame(r); }); })",
                "awaitPromise": True,
                "returnByValue": True,
            },
        )
        st_h135 = _assert_open_and_in_view("H-135", "hashchange to #H-135")
        st_h001_after = _inspect_entry("H-001")
        assert not st_h001_after["isOpenClass"] and st_h001_after["dataOpen"] != "true", st_h001_after
        assert st_h135["filterBarHidden"] is True and st_h135["visibleRows"] == len(expected_ids), st_h135
    finally:
        if cdp is not None:
            cdp.close()
        proc.terminate()
        try:
            proc.wait(timeout=5)
        except subprocess.TimeoutExpired:
            proc.kill()
        srv.shutdown()
        srv.server_close()
        shutil.rmtree(user_dir, ignore_errors=True)


def check_claim_pages_and_marks(site_dir: str) -> None:
    """Step P: every \\mk and .wbmk id has a non-redirect /claims/<ID>.html page, .wbmk links there,
    and claim pages include statement, public status, runs/tests, and rests-on / rested-on-by."""
    mk_re = re.compile(r"\\mk\{([^{}]*)\}")
    id_re = re.compile(r"\b([A-Z]{2,4}-NEW-\d+|H-\d{3}|[A-Z]{2,4}-\d+)\b")
    tex_ids: set[str] = set()
    for pat in ("paper/*.tex", "paper/**/*.tex"):
        for fp in glob.glob(os.path.join(ROOT, pat), recursive=True):
            txt = open(fp, encoding="utf-8", errors="replace").read()
            for m in mk_re.finditer(txt):
                tex_ids.update(id_re.findall(m.group(1)))
    assert len(tex_ids) > 1500, len(tex_ids)

    missing: list[str] = []
    redirects: list[str] = []
    for rid in sorted(tex_ids):
        p = os.path.join(site_dir, "claims", f"{rid}.html")
        if not os.path.isfile(p):
            missing.append(rid)
            continue
        html_txt = open(p, encoding="utf-8", errors="replace").read()
        if "http-equiv='refresh'" in html_txt or 'http-equiv="refresh"' in html_txt:
            redirects.append(rid)
    assert not missing and not redirects, (
        f"marked IDs missing/redirected: {len(missing)} missing ({missing[:5]}), "
        f"{len(redirects)} redirect stubs ({redirects[:5]})"
    )

    wbmk_span_re = re.compile(r"<span class=[\"']wbmk[^\"']*[\"']>(.*?)</span>", re.S)
    href_id_re = re.compile(r"""href=["']claims/([A-Z]{2,4}-NEW-\d+|H-\d{3}|[A-Z]{2,4}-\d+)\.html["'][^>]*>\1</a>""")
    bad_marks: list[tuple[str, str]] = []
    for paper_rel in ("note.html", "letter.html", "article.html", "book.html"):
        txt = open(os.path.join(site_dir, paper_rel), encoding="utf-8").read()
        for m in wbmk_span_re.finditer(txt):
            span = m.group(1)
            if "progress.html#" in span:
                bad_marks.append((paper_rel, span[:120]))
                continue
            raw = re.sub(r"<[^>]+>", "", span)
            ids_in_span = id_re.findall(raw)
            linked_ids = href_id_re.findall(span)
            for rid in ids_in_span:
                if rid not in linked_ids:
                    bad_marks.append((paper_rel, f"unlinked {rid} in {span[:120]}"))
    assert not bad_marks, f"{len(bad_marks)} bad .wbmk link(s), first 3: {bad_marks[:3]}"

    # Representative content checks: a ONE record with runs+tests, old-map marked record, put-in with dependents
    p_new = open(os.path.join(site_dir, "claims", "ONE-026.html"), encoding="utf-8").read()
    for needle in ("<h2>Statement</h2>", "<h2>Runs</h2>", "lab notes", "<h2>Tests</h2>", "test_feynman_kac.py", "<h2>What it rests on</h2>"):
        assert needle in p_new, f"ONE-026 missing {needle}"
    p_bot = open(os.path.join(site_dir, "claims", "BOT-091.html"), encoding="utf-8").read()
    for needle in ("<h2>Statement</h2>", "s-adopted'>adopted", "<h2>What it rests on</h2>"):
        assert needle in p_bot, f"BOT-091 missing {needle}"
    p_putin = open(os.path.join(site_dir, "claims", "CRY-026.html"), encoding="utf-8").read()
    for needle in ("<h2>What it rests on</h2>", "<h3>Records that rest on it</h3>"):
        assert needle in p_putin, f"CRY-026 missing {needle}"


def check_datasets_heading(site_dir: str) -> None:
    """Batch 26 (DS): #where-it-stands has Where it stands, Laws and observations, and Data sets in order, with all 5 dataset glances inside #data-sets."""
    import build_scoreboard as bs
    from site_words import sw

    t_stands = sw("sb.title")
    t_reg = sw("sb.reg_title")
    t_ds = sw("sb.datasets_title")
    assert (t_stands, t_reg, t_ds) == ("Where it stands", "Laws and observations", "Data sets"), (t_stands, t_reg, t_ds)

    sb_data = json.load(open(os.path.join(site_dir, "status", "scoreboard.json"), encoding="utf-8"))
    glances_html = bs.render_glances_section(sb_data).split('id="where-it-stands"', 1)[1].split("</section>", 1)[0]
    idx_txt = open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
    idx_stands = idx_txt.split('id="where-it-stands"', 1)[1].split("</section>", 1)[0]

    t_field = sw("home.loading_title")
    ov_txt = open(os.path.join(site_dir, "status", "index.html"), encoding="utf-8").read()
    ov_stands = ov_txt.split('id="where-it-stands"', 1)[1].split("</section>", 1)[0]
    # The owner, 20 Dec: the bars by field stand on the status page only; the home page goes from the two boxes
    # straight to the data sets.
    with_bars = [t_stands, t_reg, t_field, t_ds]
    for label, frag, want in (("site/index.html#where-it-stands", idx_stands, [t_stands, t_reg, t_ds]),
                              ("site/status/index.html", ov_stands, with_bars)):
        got = [html.unescape(re.sub(r"<[^>]+>", "", m.group(1))).strip()
               for m in re.finditer(r"<h[23]\b[^>]*>(.*?)</h[23]>", frag, re.S)]
        assert got == want, f"{label}: headings {got} != {want}"
        has_bars = 'id="loading-physics"' in frag or "id='loading-physics'" in frag
        assert has_bars == (want is with_bars), f"{label}: bars by field present is {has_bars}"
    for label, frag in (("render_glances_section", glances_html),):
        headings = [
            html.unescape(re.sub(r"<[^>]+>", "", m.group(1))).strip()
            for m in re.finditer(r"<h[23]\b[^>]*>(.*?)</h[23]>", frag, re.S)
        ]
        assert headings == [t_stands, t_reg, t_ds], f"{label}: headings {headings} != {[t_stands, t_reg, t_ds]}"
        ds_open = '<div class="sb-ds-block" id="data-sets">'
        assert ds_open in frag, f"{label}: missing {ds_open}"
        ds_block = frag.split(ds_open, 1)[1]
        ds_h3 = f"<h3>{html.escape(t_ds)}</h3>"
        assert ds_block.lstrip().startswith(ds_h3), f"{label}: #data-sets must open with {ds_h3}"
        ds_pos = frag.index(ds_h3)
        for ds in ("pdg", "iaea", "nist", "codata", "planck"):
            tok = f'data-sb-dataset="{ds}"'
            assert tok in ds_block, f"{label}: {ds} glance not inside #data-sets"
            assert frag.index(tok) > ds_pos, f"{label}: {ds} glance does not follow {t_ds!r} heading"


def check_status_menu_order(site_dir: str) -> None:
    """Target (the owner, 18 Dec: "on the status page, the sub menu should be overview, laws, observations, and then
    the data sets, much like it is on the overview page. So the same order"): on every status page the second bar
    reads Overview, Laws, Observations, then the data sets in the order the overview shows their tiles; that order
    has one source (build_scoreboard.DATASETS)."""
    import build_scoreboard as bs
    from site_common import SITE_SECTIONS
    status_sec = dict((s[0], s[3]) for s in SITE_SECTIONS)["status"]
    assert [k for k, _, _ in status_sec] == ["status-index", "laws", "observations", *bs.DATASETS], status_sec
    assert [lab for _, lab, _ in status_sec] == ["Overview", "Laws", "Observations", "PDG", "IAEA", "NIST", "CODATA", "Planck"], status_sec
    want = ["index.html", "laws.html", "observations.html"] + [f"{ds}.html" for ds in bs.DATASETS]
    ov = open(os.path.join(site_dir, "status", "index.html"), encoding="utf-8").read()
    stands = ov.split('id="where-it-stands"', 1)[1].split("</section>", 1)[0]
    tiles = re.findall(r'data-sb-(?:overview|dataset)="([a-z]+)"', stands)
    assert ["index"] + [t for t in tiles] == [w.removesuffix(".html") for w in want], (
        f"the overview's tiles {tiles} and the menu {want} are not in one order")
    pages = sorted(glob.glob(os.path.join(site_dir, "status", "*.html")))
    assert len(pages) >= len(want), pages
    for page in pages:
        raw = open(page, encoding="utf-8").read()
        m_bar = re.search(r"<div class='subbar[^']*'>(.*?)</div></div>", raw, re.S)
        if not m_bar:
            continue
        got = [h.removeprefix("../status/") for h in re.findall(r"<a href='([^']+)'", m_bar.group(1))]
        assert got == want, f"{os.path.relpath(page, site_dir)}: status menu {got} != {want}"


def check_status_overview_once(site_dir: str) -> None:
    """Target (the owner, 18 Dec: "On the overview page, we still have the doubling of the nice visual tiles, and
    another set of tiles that just copy what's above"): the status overview shows each data set and the laws and
    observations once, as the visual tiles at the top; the lower text cards are gone, and what only they carried
    (each tile's data file, the PDG headline coverage, the IAEA mean error, the NIST ground configurations) sits in
    its tile."""
    import build_scoreboard as bs
    ov = open(os.path.join(site_dir, "status", "index.html"), encoding="utf-8").read()
    body = ov.split("<div class='site-wrap'>", 1)[1]
    assert 'class="doors"' not in body and "class='doors'" not in body, "the status overview still has the lower cards"
    blocks = re.findall(r"<section\b.*?</section>", body, re.S)
    for key in ("laws", "observations") + bs.DATASETS:
        holding = [b[:60] for b in blocks if re.search(rf"href=['\"]{key}\.html", b)]
        assert len(holding) == 1, f"{key}: shown in {len(holding)} blocks of the status overview: {holding}"
    stands = body.split('id="where-it-stands"', 1)[1].split("</section>", 1)[0]
    arts = re.findall(r'<article class="sb-glance.*?</article>', stands, re.S)
    by_key = {re.search(r'data-sb-(?:overview|dataset)="([a-z]+)"', a).group(1): a for a in arts}
    for key, data_file in (("pdg", "pdg.json"), ("iaea", "iaea.json"), ("nist", "nist.json"),
                           ("codata", "scoreboard.json"), ("planck", "scoreboard.json"),
                           ("laws", "laws.json"), ("observations", "observations.json")):
        assert key in by_key, f"no tile for {key}"
        assert f"href='{data_file}'" in by_key[key] or f'href="{data_file}"' in by_key[key], (
            f"the {key} tile lacks its data file {data_file}")
    for key, fact in (("pdg", "Headline coverage"), ("iaea", "mean |error|"), ("nist", "Ground configurations"),
                      ("nist", "Lamb shift"), ("nist", "Hartree")):
        assert html.escape(fact) in by_key[key], f"the {key} tile lacks {fact!r}, once only on a lower card"


def check_laws_table_derived_in(site_dir: str) -> None:
    """Target (the owner, 18 Dec: "I don't get the column where it comes from. Is this a book chapter title or
    something? ... where it comes from should be a link"): on Tools > Tables the first table's middle column is the
    book section each law is derived in; its header is the site word "derived in", the question says so, and every
    cell is a link to that section in the book that resolves in the built site (check_urls' own reading of ids)."""
    from check_urls import parse_ids
    from site_words import sw
    tables = open(os.path.join(site_dir, "tables", "index.html"), encoding="utf-8").read()
    sec = re.search(r"<section class='small-table' id='t-laws-1'.*?</section>", tables, re.S)
    assert sec, "Tables has no first laws table (t-laws-1)"
    q = html.unescape(re.sub(r"<[^>]+>", "", re.search(r"<h3>(.*?)</h3>", sec.group(0), re.S).group(1)))
    assert q.startswith(sw("tb.q_laws")) and "derived" in sw("tb.q_laws"), q
    heads = [html.unescape(re.sub(r"<[^>]+>", "", h)).strip() for h in re.findall(r"<th scope='col'>(.*?)</th>", sec.group(0), re.S)]
    assert heads[1] == sw("tb.h_laws").split("·")[1].strip() == "derived in", heads
    ids_cache: dict[str, set] = {}
    n = 0
    for t in re.findall(r"<section class='small-table' id='t-laws-\d+'.*?</section>", tables, re.S):
        for tr in re.findall(r"<tr><th scope='row'>.*?</tr>", t, re.S):
            tds = re.findall(r"<td>(.*?)</td>", tr, re.S)
            m = re.fullmatch(r"<a href='([^']+)'>([^<]+)</a>", tds[0].strip())
            assert m, f"a 'derived in' cell is not a link: {tds[0]!r}"
            path, _, anchor = m.group(1).partition("#")
            target = os.path.normpath(os.path.join(site_dir, "tables", path))
            assert os.path.isfile(target), f"{m.group(1)} does not resolve"
            if target not in ids_cache:
                ids_cache[target] = parse_ids(open(target, encoding="utf-8").read())
            assert anchor and anchor in ids_cache[target], f"{m.group(1)}: no #{anchor} on that page"
            n += 1
    assert n >= 10, n


def check_home_sum_over_histories(site_dir: str) -> None:
    """Target (the owner, 18 Dec: "isn't this also front page material? Like a short section showing how useful this
    framework could already be"): the home page shows the sum over histories as a matrix power in a short section of
    its own, after where it stands and before the questions and answers, with the Feynman page's figure in compact
    form and a link to that page; the section is the one tools/build_feynman_page.home_section() writes, so its numbers
    are the package's (tools/test_feynman_page.py)."""
    import build_feynman_page
    idx_txt = open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
    assert 'id="sum-over-histories"' in idx_txt, "the home page has no section on the sum over histories"
    at = {k: idx_txt.index(f'id="{k}"') for k in ("where-it-stands", "sum-over-histories", "questions-and-answers")}
    assert at["where-it-stands"] < at["sum-over-histories"] < at["questions-and-answers"], at
    sec = re.search(r'<section id="sum-over-histories".*?</section>', idx_txt, re.S).group(0)
    assert sec == build_feynman_page.home_section().strip(), "the home section is not the one home_section() writes"
    assert re.search(r"<a href=['\"]feynman\.html['\"]", sec), "the home section does not link the Feynman page"


def check_home_without_how_we_work(site_dir: str) -> None:
    """Target (the owner, 18 Dec: "How we work? Yeah, no ... I don't know"): the home page has no "How we work"
    section; the method is the Method page's job, and the home page points to it with one line under the
    questions and answers."""
    idx_txt = open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
    main = idx_txt.split("<main", 1)[-1]
    assert 'id="method"' not in main, "the home page still has its How we work section (id='method')"
    assert "How we work" not in main, "the home page still says How we work"
    assert "class='method-list'" not in main and 'class="method-list"' not in main, "the home page still lists the method"
    sec = re.search(r'<section id="questions-and-answers".*?</section>', main, re.S)
    assert sec, "the home page has no questions and answers (id='questions-and-answers')"
    assert re.search(r"href=['\"]method\.html['\"]", sec.group(0)), "the home page does not point to the Method page"


def _companion_source(name: str) -> list[tuple[str, list[tuple[str | None, str]]]]:
    """paper/<name>.tex (answers or questions) read on its own, not through the builder: its groups (the \\section*
    titles) in order, each with its questions in order as (state key or None, the question's words in TeX)."""
    tex = open(os.path.join(ROOT, "paper", f"{name}.tex"), encoding="utf-8").read()
    groups: list[tuple[str, list]] = []
    for line in tex.splitlines():
        if m := re.match(r"\\section\*\{(.+)\}\s*$", line):
            groups.append((m.group(1), []))
        elif line.startswith("\\paragraph{") and groups:
            i, depth = len("\\paragraph"), 0
            for j in range(i, len(line)):
                depth += {"{": 1, "}": -1}.get(line[j], 0)
                if depth == 0:
                    break
            head = line[i + 1:j]
            st = re.match(r"\\answerstate\{(\w+)\}", head)
            groups[-1][1].append((st.group(1) if st else None, head[st.end():] if st else head))
    return groups


def _letters(s: str, tex: bool = False) -> str:
    """The letters and digits of a heading outside its formulas, accents dropped: a TeX heading and its HTML compare
    alike (Haag--{\\L}opusza\\'nski and Haag–Łopuszański)."""
    import unicodedata
    if tex:
        s = re.sub(r"\$[^$]*\$", " ", s)
        s = re.sub(r"\\(?:[A-Za-z]+|.)", "", s)
    else:
        s = html.unescape(re.sub(r"<[^>]+>", "", re.sub(r"<math\b.*?</math>", " ", s, flags=re.S)))
    return re.sub(r"[^a-z0-9]", "", unicodedata.normalize("NFKD", s).lower())


def _runin_heads(page_html: str) -> dict[str, str]:
    """id -> the heading's words, for every run-in question heading of a built companion page."""
    return {m.group(1): m.group(2) for m in
            re.finditer(r'<span id="([^"]+)" class="runin">(?:<span class="astate[^"]*">[^<]*</span>\s*)?<strong>(.*?)</strong></span>',
                        page_html, re.S)}


def _visible(s: str) -> str:
    s = re.sub(r"<annotation\b.*?</annotation>", "", s, flags=re.S)
    return re.sub(r"\s+", " ", html.unescape(re.sub(r"<[^>]+>", "", s))).strip()


def check_home_questions_and_answers(site_dir: str) -> None:
    """Target (the owner, 18 Dec: "I'm not sure if we should add the laws table in the bottom ... Perhaps a better
    thing would be an overview of the answers page"; then: readers "come to the page with questions", but "I don't
    really want to make the homepage too long. You should be able to reach the footer in a reasonable amount of time"):
    after Where it stands, in place of the laws table, one section shows both companion pages in brief, side by side:
    What physics asks (paper/answers.tex) and What a referee asks (paper/questions.tex). Each group of a page is one
    fold (<details>), closed, its summary the group's title, its count and, for the
    answers, a chip for each state with its count; open, its questions one line each, exactly the source's (words, order,
    count), an answer's state label as the Answers page draws it, each question a link to its own heading on its page
    (an existing anchor, whose words are the link's). The answers' states are counted as the source has them. Links to
    both pages and to the Method page."""
    from site_words import sw
    idx_txt = open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
    main = idx_txt.split("<main", 1)[-1]
    assert 'id="laws-reached"' not in main, "the home page still carries the laws table (id='laws-reached')"
    m = re.search(r'<section id="questions-and-answers".*?</section>', main, re.S)
    assert m, "the home page has no questions and answers (id='questions-and-answers')"
    sec = m.group(0)
    assert idx_txt.index('id="where-it-stands"') < idx_txt.index('id="questions-and-answers"'), "it comes after Where it stands"
    cols = re.findall(r'<div class="qa-column" data-page="(\w+)">(.*?)</div>\s*(?=<div class="qa-column"|</div>)', sec, re.S)
    assert [c for c, _ in cols] == ["answers", "questions"], f"the two columns are not answers then questions: {[c for c, _ in cols]}"
    for name, col in cols:
        src = _companion_source(name)
        assert len(src) >= 5 and sum(len(q) for _, q in src) >= 20, f"paper/{name}.tex read wrong"
        heads = _runin_heads(open(os.path.join(site_dir, f"{name}.html"), encoding="utf-8").read())
        folds = re.findall(r"<details class=\"qa-group\"( open)?>(.*?)</details>", col, re.S)
        assert len(folds) == len(src), f"{name}: {len(folds)} groups on the home page, {len(src)} in the source"
        assert all(o for o, _ in folds), f"{name}: every group starts open (the owner, 18 Dec: the section expanded)"
        for (_, fold), (title, qs) in zip(folds, src):
            summ = re.search(r"<summary>(.*?)</summary>", fold, re.S).group(1)
            t = re.search(r'<span class="qa-title">(.*?)</span>', summ, re.S)
            assert t and _letters(t.group(1)) == _letters(title, tex=True), f"{name}: group {title!r} is shown as {t and t.group(1)!r}"
            n = re.search(r'<span class="qa-n">(\d+)</span>', summ)
            assert n and int(n.group(1)) == len(qs), f"{name}: {title}: count {n and n.group(1)} is not the source's {len(qs)}"
            chips = {k: int(c) for k, c in re.findall(r'<span class="astate astate-(\w+)">[^<]+</span>\s*(\d+)', summ)}
            want = collections.Counter(st for st, _ in qs if st)
            assert chips == dict(want), f"{name}: {title}: chips {chips} are not the source's {dict(want)}"
            items = re.findall(r"<li>(.*?)</li>", fold, re.S)
            assert len(items) == len(qs), f"{name}: {title}: {len(items)} questions on the home page, {len(qs)} in the source"
            for li, (state, words) in zip(items, qs):
                badge = re.match(r'\s*<span class="astate astate-(\w+)">([^<]+)</span>\s*', li)
                if state is None:
                    assert not badge, f"{words}: a state label the source does not give"
                else:
                    assert badge and badge.group(1) == state and badge.group(2) == sw("answers.state_" + state), (
                        f"{words}: label {badge and badge.groups()} is not the source's {state!r}")
                rest = li[badge.end():] if badge else li
                a = re.fullmatch(rf'\s*<a href="{name}\.html#([^"]+)">(.*?)</a>\s*', rest, re.S)
                assert a, f"{words}: the question is not one link to its place on {name}.html: {rest[:160]!r}"
                assert _letters(a.group(2)) == _letters(words, tex=True), f"{_visible(a.group(2))!r} is not the source's {words!r}"
                assert a.group(1) in heads, f"{words}: {name}.html has no question heading #{a.group(1)}"
                assert _visible(heads[a.group(1)]) == _visible(a.group(2)), f"#{a.group(1)} heads another question"
        if name == "answers":
            counts = collections.Counter(st for _, qs in src for st, _ in qs if st)
            line = re.search(r'<p class="qa-counts">(.*?)</p>', col, re.S)
            assert line, "no line counting the answers' states"
            shown = {k: int(c) for k, c in re.findall(r'<span class="astate astate-(\w+)">[^<]+</span>\s*(\d+)', line.group(1))}
            assert shown == {k: counts.get(k, 0) for k in ("done", "part", "notyet", "open")}, f"counts {shown}, source {dict(counts)}"
    for page in ("answers.html", "questions.html", "method.html"):
        assert re.search(rf"href=['\"]{re.escape(page)}['\"]", sec), f"the section does not link {page}"


def check_reading_time_is_the_bodys() -> None:
    """Target (the owner, 18 Dec: "only count the body"): the start card's reading time of a paper counts its body, the
    text before \\appendix; a paper with no appendix counts whole. A fixture: a body of 400 words and an appendix of
    4000 read in 2 minutes, not 22."""
    import tempfile
    import build_site_pages as B
    with tempfile.TemporaryDirectory() as tmp:
        os.makedirs(os.path.join(tmp, "paper"))
        with open(os.path.join(tmp, "paper", "body.tex"), "w", encoding="utf-8") as f:
            f.write("word " * 400)
        with open(os.path.join(tmp, "paper", "long.tex"), "w", encoding="utf-8") as f:
            f.write("word " * 4000)
        with open(os.path.join(tmp, "paper", "p.tex"), "w", encoding="utf-8") as f:
            f.write("\\input{body}\n\\appendix\n\\input{long}\n\\bibliography{refs}\n")
        with open(os.path.join(tmp, "paper", "q.tex"), "w", encoding="utf-8") as f:
            f.write("\\input{body}\n\\bibliography{refs}\n")
        assert B.reading_minutes(tmp, "p") == 2, B.reading_minutes(tmp, "p")
        assert B.reading_minutes(tmp, "q") == 2, B.reading_minutes(tmp, "q")
    print("ok  reading time: the body, the text before \\appendix")


def check_no_page_prints_its_own_address(site_dir: str) -> None:
    """Target (the owner, 18 Dec: "It's in the address bar of the browser, isn't it?"): no page of the site shows the
    site's own address as text (the PDFs keep it: they travel without an address bar); and the dependence page
    lists no shell commands (they read like instructions to an agent; a tool says how it is run)."""
    for rel in ("index.html", "note.html", "letter.html", "article.html", "book.html", "questions.html",
                "status/index.html", "tables/index.html", "dependence.html", "method.html", "feynman.html"):
        txt = open(os.path.join(site_dir, rel), encoding="utf-8").read()
        body = re.sub(r"<(script|style)\b.*?</\1>", " ", txt.split("<body", 1)[-1], flags=re.S)
        shown = re.sub(r"<[^>]+>", " ", body)
        assert "physics.misera.org" not in shown.replace("physics@misera.org", ""), f"{rel} prints the site's address"
    dep = open(os.path.join(site_dir, "dependence.html"), encoding="utf-8").read()
    assert "PYTHONPATH=" not in dep and "dep-cmds" not in dep, "dependence.html lists shell commands"
    print("ok  no page prints its own address; the dependence page lists no commands")


def check_section_count_word() -> None:
    """The count beside Collapse all / Expand all follows its number: '1 section', '2 sections' (words in
    paper/site-words.tex). The page's own script makes the words; run its countText in node for 0, 1, 2, 7."""
    import shutil
    import subprocess
    from site_common import section_collapse_script
    from site_words import sw
    assert sw("nav.sections_count_one", count=1) == "1 section", sw("nav.sections_count_one", count=1)
    assert sw("nav.sections_count", count=2) == "2 sections", sw("nav.sections_count", count=2)
    js = section_collapse_script()
    m_w = re.search(r"var W = (\{.*?\});\n", js)
    m_f = re.search(r"function countText\(n\) \{.*?\n  \}\n", js, re.S)
    assert m_w and m_f, "the collapse script must define W and function countText(n) for the section count"
    node = shutil.which("node")
    assert node, "node is needed to run the section-count words"
    prog = (f"var W = {m_w.group(1)};\n{m_f.group(0)}\n"
            "process.stdout.write(JSON.stringify([0, 1, 2, 7].map(countText)));")
    out = json.loads(subprocess.run([node, "-e", prog], capture_output=True, text=True, check=True).stdout)
    assert out == ["0 sections", "1 section", "2 sections", "7 sections"], out


def check_the_tables_address(site_dir: str) -> None:
    """The Tables pages stand at tables/, the name the menu gives them: tables/index.html is there, the site has no
    sheets/ directory, and no generated page links to sheets/ (the address was never published: no forwarding page)."""
    assert os.path.isfile(os.path.join(site_dir, "tables", "index.html")), "site/tables/index.html missing"
    assert not os.path.exists(os.path.join(site_dir, "sheets")), "site/sheets/ must not exist: the address is tables/"
    href_re = re.compile(r"""(?:href|src)\s*=\s*["']([^"'#?]*)""")
    bad = []
    for p in sorted(glob.glob(os.path.join(site_dir, "**", "*.html"), recursive=True)):
        txt = open(p, encoding="utf-8", errors="replace").read()
        for h in href_re.findall(txt):
            if h.startswith("sheets/") or "/sheets/" in h:
                if "github.com/" in h or "/observer/sheets/" in h:   # the repository's own folders keep their names
                    continue
                bad.append(f"{os.path.relpath(p, site_dir)}: {h}")
    assert not bad, f"{len(bad)} links to sheets/ on the site, the first: {bad[:10]}"


def check_ledger_page(site_dir: str) -> None:
    """Target (the owner, 18 Dec: "Where's the ledger on the site? ... It should be more visible"): site/ledger.html
    lists every setting of physics.config exactly once with the package's counts by kind and values, under Method;
    the targets are tools/test_ledger_page.py's, run here on the built site."""
    import test_ledger_page
    test_ledger_page.check(site_dir)
    print("ok  the ledger page lists every setting of physics.config once, with the package's counts and values")


def check_every_page_opens_with_its_lead(site_dir: str) -> None:
    """The owner, 20 Dec: every page of the site opens with a lead, one or two sentences that stand on their own. The
    pages that had none or a weak one carry the lead written for them in paper/site-words.tex."""
    from site_words import sw
    pages = {"status/index.html": "st.index_lead", "status/laws.html": "st.laws_lead",
             "status/observations.html": "st.obs_lead", "tables/index.html": "sh.lead", "404.html": "missing.lead",
             "claims/index.html": "lead.claims", "s/index.html": "lead.sections", "paper/index.html": "lead.pdfs",
             "progress.html": "lead.progress", "hypercube/index.html": "lead.cube", "proofs-old.html": "lead.proofs_old"}
    plain = lambda s: " ".join(html.unescape(re.sub(r"<[^>]+>", " ", s)).split())   # noqa: E731
    missing = [p for p, key in pages.items()
               if plain(sw(key)) not in plain(open(os.path.join(site_dir, p), encoding="utf-8").read())]
    assert not missing, f"pages without their lead: {missing}"
    assert "While the site is being built" not in open(os.path.join(site_dir, "404.html"), encoding="utf-8").read()
    print(f"ok every page opens with its lead ({len(pages)} written on 20 Dec)")


def check_one_count_of_observations(site_dir: str) -> None:
    """The owner, 19 Dec ("Use 47 everywhere, Status is the count"): the observations reached are counted one way, as
    the status page counts them (reached = filled or escaped; not reached = every other state but in part). The
    papers' count, the home page's line of counts and status/open.json say the same numbers."""
    summ = json.load(open(os.path.join(site_dir, "status", "observations.json"), encoding="utf-8"))["summary"]
    reached, part, not_reached = summ["reached"], summ["in_part"], summ["open"]
    assert reached + part + not_reached == summ["total"], summ
    op = json.load(open(os.path.join(site_dir, "status", "open.json"), encoding="utf-8"))
    op = op.get("summary", op)
    assert (op["established_filled"], op["established_part"], op["established_unreached_count"]) == (reached, part, not_reached), (
        f"status/open.json {op['established_filled']}, {op['established_part']}, {op['established_unreached_count']}"
        f" against Status {reached}, {part}, {not_reached}")
    tex = open(os.path.join(ROOT, "paper", "counts.tex"), encoding="utf-8").read()
    m = re.search(r"\\newcommand\{\\nEstablishedFilled\}\{(\d+)\}", tex)
    assert m and int(m.group(1)) == reached, f"paper/counts.tex says {m and m.group(1)} reached, Status {reached}"
    idx = open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
    foot = idx.split('id="counts"', 1)[1].split("</section>", 1)[0]
    assert f"({reached} reached, {part} partly reached)" in html.unescape(re.sub(r"<[^>]+>", "", foot)), "the home page's count line"
    print(f"ok one count of observations: {reached} reached, {part} in part, {not_reached} not reached")


def check_loading_physics_bars(site_dir: str) -> None:
    """The horizontal bars by field on the status page, built solely from existing Status data."""
    from site_common import DATASETS
    from site_words import sw

    idx_txt = open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
    # The owner, 20 Dec: the bars by field are on the status page only. The home page: abstract, summary, three ways
    # in, then where it stands: the two boxes (laws, observations) and the data sets; then the rest of the page.
    assert 'id="loading-physics"' not in idx_txt and "id='loading-physics'" not in idx_txt, \
        "index.html must not carry the bars by field (status page only)"
    order = [idx_txt.index('id="summary"'), idx_txt.index('id="start-here"'), idx_txt.index('id="where-it-stands"'),
             idx_txt.index('data-sb-overview="laws"'), idx_txt.index('id="data-sets"')]
    assert order == sorted(order), f"home page order (summary, start, stands, boxes, data sets): {order}"
    site_dir = os.path.join(site_dir, "status")     # the bars' links are relative to the status page
    st_txt = open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
    m_sec = re.search(r"<div\b[^>]*id=[\"']loading-physics[\"'][^>]*>(.*?)</div><!--/loading-physics-->", st_txt, re.S)
    assert m_sec, "status/index.html missing the bars by field, id='loading-physics'"
    order = [st_txt.index('id="where-it-stands"'), st_txt.index('data-sb-overview="laws"'), m_sec.start(),
             st_txt.index('id="data-sets"')]
    assert order == sorted(order), f"status page order (stands, boxes, bars, data sets): {order}"

    sec_html = m_sec.group(0)
    sec_inner = m_sec.group(1)
    assert "<script" not in sec_html.lower(), "loading-physics must not require JavaScript"
    assert html.escape(sw("home.loading_title")) in sec_inner, "loading-physics missing heading from site-words.tex"
    assert html.escape(sw("home.loading_caption")) in sec_inner, "loading-physics missing caption from site-words.tex"

    obs_data = json.load(open(os.path.join(site_dir, "observations.json"), encoding="utf-8"))
    laws_data = json.load(open(os.path.join(site_dir, "laws.json"), encoding="utf-8"))
    sb_data = json.load(open(os.path.join(site_dir, "scoreboard.json"), encoding="utf-8"))

    # Parse every bar element
    bars: list[dict[str, str]] = []
    for m in re.finditer(r"<a\b([^>]*data-lp-bar=[\"']1[\"'][^>]*)>(.*?)</a>", sec_inner, re.S):
        attrs_s, inner = m.group(1), m.group(2)
        attrs = {k: html.unescape(v) for k, _q, v in re.findall(r"([a-z0-9-]+)=([\"'])(.*?)\2", attrs_s)}
        attrs["_inner"] = inner
        bars.append(attrs)
    assert bars, "loading-physics has no data-lp-bar elements"

    # Expected chapter orders
    obs_chapters = [ch["chapter"] for ch in obs_data["chapters"]]
    laws_chapters = [ch["chapter"] for ch in laws_data["chapters"]]
    got_obs_chapters = [b["data-field"] for b in bars if b.get("data-kind") == "observations"]
    got_laws_chapters = [b["data-field"] for b in bars if b.get("data-kind") == "laws"]
    got_tables = [b["data-field"] for b in bars if b.get("data-kind") == "table"]

    assert got_obs_chapters == obs_chapters, (got_obs_chapters, obs_chapters)
    assert got_laws_chapters == laws_chapters, (got_laws_chapters, laws_chapters)
    assert set(got_tables) == set(DATASETS), (got_tables, DATASETS)
    assert len(got_tables) == len(DATASETS), got_tables

    # Every bar's arithmetic, displayed digits, and link resolution
    obs_sum_r = obs_sum_p = obs_sum_n = obs_sum_t = 0
    laws_sum_r = laws_sum_p = laws_sum_n = laws_sum_t = 0
    tbl_sum_t = 0
    allowed_digits: set[str] = set()

    for ch in obs_data["chapters"]:
        c = collections.Counter(e["state"] for e in ch["entries"])
        r = c["filled"] + c["escaped"]
        p = c["part"]
        t = len(ch["entries"])
        n = t - r - p
        allowed_digits.update(map(str, (r, p, n, t)))
    for k in ("reached", "in_part", "open", "total"):
        allowed_digits.add(str(obs_data["summary"][k]))

    for ch in laws_data["chapters"]:
        c = collections.Counter(e["fill"] for e in ch["entries"])
        r = c[3]
        p = c[2] + c[1]
        n = c[0]
        t = len(ch["entries"])
        allowed_digits.update(map(str, (r, p, n, t)))
    for k in ("whole", "in_part", "open", "total"):
        allowed_digits.add(str(laws_data["summary"][k]))

    for ds_key in DATASETS:
        s = sb_data["datasets"][ds_key]["summary"]
        w, cl, mi, inp, ny, tot = s["within error"], s["close"], s["missed"], s["input"], s["not yet"], s["total"]
        allowed_digits.update(map(str, (w, cl + mi, inp, ny, inp + ny, tot)))

    for b in bars:
        kind = b["data-kind"]
        assert kind in ("observations", "laws", "table"), kind
        r = int(b["data-reached"])
        p = int(b["data-in-part"])
        n = int(b["data-not-yet"])
        t = int(b["data-total"])
        assert t > 0, b
        assert r + p + n == t, b
        digits_m = re.search(r"class=['\"]lp-digits['\"]>\s*(\d+)\s*/\s*(\d+)\s*<", b["_inner"])
        assert digits_m, f"bar missing lp-digits: {b}"
        assert (int(digits_m.group(1)), int(digits_m.group(2))) == (r, t), (digits_m.groups(), r, t)

        if kind == "observations":
            obs_sum_r += r; obs_sum_p += p; obs_sum_n += n; obs_sum_t += t
        elif kind == "laws":
            laws_sum_r += r; laws_sum_p += p; laws_sum_n += n; laws_sum_t += t
        else:
            ds_key = b["data-field"]
            s = sb_data["datasets"][ds_key]["summary"]
            assert r == s["within error"], (ds_key, r, s)
            assert p == s["close"] + s["missed"], (ds_key, p, s)
            assert n == s["input"] + s["not yet"], (ds_key, n, s)
            assert t == s["total"], (ds_key, t, s)
            tbl_sum_t += t

        href = b["href"]
        page, _, anchor = href.partition("#")
        target = os.path.join(site_dir, page)
        assert os.path.isfile(target), f"loading-physics bar links missing file: {href}"
        if anchor:
            tgt_txt = open(target, encoding="utf-8").read()
            assert f"id='{anchor}'" in tgt_txt or f'id="{anchor}"' in tgt_txt, f"missing anchor {href}"

    # Also check field links resolve
    for href in re.findall(r"class=['\"]lp-field['\"][^>]*href=['\"]([^'\"]+)['\"]", sec_inner):
        page, _, anchor = href.partition("#")
        target = os.path.join(site_dir, page)
        assert os.path.isfile(target), f"loading-physics field links missing file: {href}"
        if anchor:
            tgt_txt = open(target, encoding="utf-8").read()
            assert f"id='{anchor}'" in tgt_txt or f'id="{anchor}"' in tgt_txt, f"missing field anchor {href}"

    assert (obs_sum_r, obs_sum_p, obs_sum_n, obs_sum_t) == (
        obs_data["summary"]["reached"], obs_data["summary"]["in_part"],
        obs_data["summary"]["open"], obs_data["summary"]["total"],
    ), (obs_sum_r, obs_sum_p, obs_sum_n, obs_sum_t, obs_data["summary"])
    assert (laws_sum_r, laws_sum_p, laws_sum_n, laws_sum_t) == (
        laws_data["summary"]["whole"], laws_data["summary"]["in_part"],
        laws_data["summary"]["open"], laws_data["summary"]["total"],
    ), (laws_sum_r, laws_sum_p, laws_sum_n, laws_sum_t, laws_data["summary"])
    expected_tbl_tot = sum(sb_data["datasets"][k]["summary"]["total"] for k in DATASETS)
    assert tbl_sum_t == expected_tbl_tot, (tbl_sum_t, expected_tbl_tot)

    # Every digit rendered inside the section text must exist in the status data
    vis_text = re.sub(r"<[^>]+>", " ", sec_inner)
    # Remove known field-name digits like E8, E9, E10, E12, 30 (from chapter names in headlines.json)
    chap_digits = set(re.findall(r"\d+", " ".join(obs_chapters + laws_chapters)))
    bad_digits = [d for d in re.findall(r"\d+", vis_text) if d not in allowed_digits and d not in chap_digits]
    assert not bad_digits, f"loading-physics shows digits absent from status data: {bad_digits}"

    # Tracked history file matches current counts
    hist_path = os.path.join(ROOT, "registry", "loading-history.json")
    assert os.path.isfile(hist_path), f"missing {hist_path}"
    hist = json.load(open(hist_path, encoding="utf-8"))
    assert isinstance(hist, list) and len(hist) >= 1, hist
    latest = hist[-1]
    assert latest.get("version"), latest
    assert latest["totals"]["observations"]["total"] == obs_data["summary"]["total"], latest["totals"]
    assert latest["totals"]["laws"]["total"] == laws_data["summary"]["total"], latest["totals"]
    assert latest["totals"]["tables"]["total"] == expected_tbl_tot, latest["totals"]

    # CSS rules use existing variables and are responsive
    site_css = open(os.path.join(os.path.dirname(site_dir), "site.css"), encoding="utf-8").read()
    for tok in (".loading-physics", ".lp-row", ".lp-track", ".lp-seg-reached", ".lp-seg-part", ".lp-seg-notyet", "var(--sb-within)", "var(--sb-pos-mid)", "var(--sb-neutral)", "max-width: 640px"):
        assert tok in site_css, f"site.css missing {tok}"
    print("ok  loading physics bars match status data, resolve links, and match loading-history.json")


def check_nothing_stands_before_the_contents_in_the_grid(site_dir: str) -> None:
    """The papers' two columns are a grid of the contents and the text: on every page with contents these two are its
    first two elements. In 0.3 the hidden anchors of old addresses stood first, and on desktop the text fell into the
    contents' narrow column (tools/test_paper_pages.py measures it in the browser)."""
    bad, seen = [], 0
    for f in sorted(glob.glob(os.path.join(site_dir, "**", "*.html"), recursive=True)):
        t = open(f, encoding="utf-8").read()
        m = re.search(r'<div class="wbpage hastoc">\s*(<[^>]*>)', t)
        if m is None:
            continue
        seen += 1
        end = t.find("<article", m.end())
        between = t[t.rfind("</details>", m.end(), end) + len("</details>"):end]
        if 'class="wbtoc"' not in m.group(1) or between.strip():
            bad.append(f"{os.path.relpath(f, site_dir)}: {m.group(1)[:70]} {between.strip()[:60]}")
    assert seen > 30, seen
    assert not bad, f"{len(bad)} pages: " + "; ".join(bad[:6])


def main() -> int:
    site_dir = os.path.join(ROOT, "site")
    check_ledger_page(site_dir)
    check_the_tables_address(site_dir)
    check_sheets(site_dir)
    check_iaea(site_dir)
    check_nist(site_dir)
    check_pdg_open_history(site_dir)
    check_titles(site_dir)
    check_every_pdf_link_opens(site_dir)
    check_abstract_and_title_from_latex(site_dir)
    check_a_jump_lands_on_its_target(site_dir)
    check_method(site_dir)
    check_method_citations(site_dir)
    check_front_page(site_dir)
    check_loading_physics_bars(site_dir)
    check_one_count_of_observations(site_dir)
    check_every_page_opens_with_its_lead(site_dir)
    check_start_here_card(site_dir)
    check_status_menu_order(site_dir)
    check_status_overview_once(site_dir)
    check_laws_table_derived_in(site_dir)
    check_home_without_how_we_work(site_dir)
    check_home_sum_over_histories(site_dir)
    check_home_questions_and_answers(site_dir)
    check_book_mobile_overflow(site_dir)
    check_homepage_no_doubling(site_dir)
    check_claims_theme(site_dir)
    check_the_bar_links_the_source()
    check_book_chapters_nav(site_dir)
    check_nav(site_dir)
    check_section_count_word()
    check_reading_time_is_the_bodys()
    check_no_page_prints_its_own_address(site_dir)
    check_tools_section(site_dir)
    check_progress_and_proofs(site_dir)
    check_progress_records_graph(site_dir)
    check_claim_pages_and_marks(site_dir)
    check_cited(site_dir)
    check_scoreboard_contract(site_dir)
    check_scoreboard_live()
    check_nist_lamb_shift_card(site_dir)
    check_paper_sheets_on_web(site_dir)
    check_nothing_stands_before_the_contents_in_the_grid(site_dir)
    check_laws_and_observations(site_dir)
    check_datasets_heading(site_dir)
    obs_res = check_observation_anchors(site_dir)
    if isinstance(obs_res, str) and obs_res.startswith("skip:"):
        print(f"test_site_data: all site JSON data matches physics package and registry (check_observation_anchors {obs_res}).")
    else:
        print("test_site_data: all site JSON data matches physics package and registry.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
