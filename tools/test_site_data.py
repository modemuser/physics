#!/usr/bin/env python3
"""Verify that generated site/sheets/ and site/status/ JSON data matches the physics package and registry."""
from __future__ import annotations

import collections
import glob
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

from physics import cheatsheet as C, config  # noqa: E402
from physics.atoms import measured as AM, valence as AV  # noqa: E402
from physics.atoms.field import hartree_fock as HF  # noqa: E402
from physics.modem import lens  # noqa: E402
from physics.nuclei import chart as NC, measured as NM  # noqa: E402
from site_common import SITE_SUBTITLE, SITE_TITLE  # noqa: E402


def check_sheets(site_dir: str) -> None:
    data = json.load(open(os.path.join(site_dir, "sheets", "sheets.json"), encoding="utf-8"))
    big_rows = [r for _, rs in C.BIG_GROUPS for r in rs]
    big_filled = sum(C.big_cell(r, k, n) is not None for r in big_rows for k, n, _ in C.BIG_COLUMNS)
    assert data["big"]["rows"] == len(big_rows), data["big"]
    assert data["big"]["columns"] == len(C.BIG_COLUMNS), data["big"]
    assert data["big"]["filled"] == big_filled, data["big"]
    assert data["tables"]["series"]["rows"] == len(C.SERIES)
    assert data["tables"]["concepts"]["rows"] == len(C.ROWS)
    assert data["tables"]["things"]["rows"] == len(C.THINGS)
    assert data["tables"]["constants"]["rows"] == len(C.CONSTANTS)
    assert os.path.isfile(os.path.join(site_dir, "sheets", "pdg.html"))
    pdg_html = open(os.path.join(site_dir, "sheets", "pdg.html"), encoding="utf-8").read()
    assert "<h1>PDG particles sheet</h1>" in pdg_html
    sheets_idx = open(os.path.join(site_dir, "sheets", "index.html"), encoding="utf-8").read()
    for name in ("cheatsheet-unskewed.pdf", "machine.pdf", "views.pdf", "rotation.pdf"):
        if os.path.isfile(os.path.join(ROOT, "sheets", name)):
            assert os.path.isfile(os.path.join(site_dir, "sheets", name)), name
            assert f"href='{name}'" in sheets_idx, name
    assert "the machine, the views, the rotation" in sheets_idx.lower()
    assert "textbook-facing" in sheets_idx
    if os.path.isfile(os.path.join(ROOT, "sheets", "cheatsheet-unskewed.pdf")):
        doors_html = sheets_idx.split('<section class="doors">', 1)[1]
        assert doors_html.index("cheatsheet-unskewed.pdf") < doors_html.index("cheatsheet.html")
    if os.path.isfile(os.path.join(ROOT, "sheets", "pdg.json")):
        assert os.path.isfile(os.path.join(site_dir, "sheets", "pdg.json"))
        assert json.load(open(os.path.join(site_dir, "sheets", "pdg.json"), encoding="utf-8")) == json.load(
            open(os.path.join(ROOT, "sheets", "pdg.json"), encoding="utf-8")
        )
        assert "href='pdg.json'" in sheets_idx
    nist_html_path = os.path.join(site_dir, "sheets", "nist.html")
    if os.path.isfile(nist_html_path):
        nist_sheet = open(nist_html_path, encoding="utf-8").read()
        assert "href='../status/pdg.html'" in nist_sheet
        assert "aria-current='page'>Periodic sheet</a>" in nist_sheet
        assert SITE_TITLE in nist_sheet.split("</title>", 1)[0]
        assert "<nav class='sitenav'" in nist_sheet and "href='../index.html'" in nist_sheet
    if os.path.isfile(os.path.join(ROOT, "sheets", "hypercube.html")):
        # the hypercube page: published with the site's title and nav, linked from the sheets index and Sheets section line
        assert data["has_hypercube"] is True
        hc = open(os.path.join(site_dir, "sheets", "hypercube.html"), encoding="utf-8").read()
        assert SITE_TITLE in hc.split("</title>", 1)[0]
        assert "<nav class='sitenav'" in hc and "href='../index.html'" in hc
        assert "href='hypercube.html'" in open(os.path.join(site_dir, "sheets", "index.html"), encoding="utf-8").read()
        assert "href='../sheets/hypercube.html' aria-current='page'>Hypercube</a>" in hc
        assert 'class="quick-links"' not in open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()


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
        if any(u.startswith("nuclei.chart.") for u in s.used_by)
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
    assert fit_rec in iaea_html and "2457" in iaea_html and "2540" in iaea_html
    assert fit_rec in status_html and "2457" in status_html and "2540" in status_html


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
    assert "test_every_row_holds_its_tolerance_or_is_off_on_purpose" not in pdg_html
    assert 'class="kpi"' not in pdg_html and "class='kpi'" not in pdg_html
    assert f"<h2>Not yet predicted ({len(pdg['missing'])})</h2>" in pdg_html
    assert f"<h2>Predicted, no PDG value ({len(pdg['no_pdg_value'])})</h2>" in pdg_html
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
    allowed_states = {"hollow", "undecided", "not_evaded", "broken"}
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
    assert "Established results not yet reached" in status_html
    assert "Open debts, new map" in status_html
    assert "across all sections" in status_html
    assert "not evaded" in status_html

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
        os.path.join("sheets", "index.html"),
        os.path.join("sheets", "cheatsheet.html"),
        os.path.join("sheets", "cheatsheet-big.html"),
        os.path.join("sheets", "nist.html"),
        os.path.join("sheets", "pdg.html"),
        os.path.join("paper", "index.html"),
    ]
    for rel in pages:
        fp = os.path.join(site_dir, rel)
        txt = open(fp, encoding="utf-8").read()
        assert SITE_TITLE in txt, f"{rel} missing SITE_TITLE"
        masked = re.sub(r"Exceptional-Universe-[A-Za-z0-9._-]+\.pdf", "", txt)
        assert "Exceptional" not in masked, f"{rel} still contains 'Exceptional'"
    idx_txt = open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
    assert SITE_SUBTITLE in idx_txt, "index.html missing SITE_SUBTITLE"


def check_front_page(site_dir: str) -> None:
    idx_txt = open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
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
    for sec_id in ("id=\"reaches\"", "id=\"misses\"", "id=\"method\"", "id=\"counts\""):
        assert sec_id in idx_txt, sec_id
    site_css = open(os.path.join(site_dir, "site.css"), encoding="utf-8").read()
    assert ".result-list" in site_css and ".result-entry" in site_css
    assert ".table-scroll" in site_css
    assert "grid-template-columns: minmax(0, 1fr)" in site_css
    assert "overflow-wrap: anywhere" in site_css
    assert "test_every_row_holds_its_tolerance_or_is_off_on_purpose" not in idx_txt
    assert 'class="kpi"' not in idx_txt and "class='kpi'" not in idx_txt
    s_idx = open(os.path.join(site_dir, "s", "index.html"), encoding="utf-8").read()
    assert "<th>Title</th><th>Says</th>" in s_idx
    assert "<th>Open</th>" not in s_idx


def check_homepage_cards(site_dir: str) -> None:
    import build_site_pages as bsp
    idx_txt = open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
    data = bsp.build_homepage_data(ROOT, site_dir)
    all_cards = (
        data["reaches_measured"]
        + data["reaches_lean"]
        + data["reaches_established"]
        + data["misses_pdg"]
        + data["misses_established"]
        + data["misses_missing"]
    )
    assert len(data["reaches_lean"]) >= 30
    assert len(data["reaches_established"]) >= 30
    assert len(data["misses_pdg"]) > 0 and len(data["misses_established"]) > 0 and len(data["misses_missing"]) > 0

    pdg = json.load(open(os.path.join(ROOT, "sheets", "pdg.json"), encoding="utf-8"))
    nist = json.load(open(os.path.join(site_dir, "status", "nist.json"), encoding="utf-8"))
    iaea = json.load(open(os.path.join(site_dir, "status", "iaea.json"), encoding="utf-8"))
    by_id = {c["id"]: c for c in all_cards}
    for r in pdg["rows"]:
        if (r["status"] in ("within error", "within 1%") and not r["off"]) or r["off"]:
            c = by_id[f"PDG:{r['key']}"]
            assert c["formula_latex"] == r["law"]
    nist_c = by_id["NIST"]
    assert f"{nist['median_rel_err'] * 100:.1f}%" in nist_c["metric_text"]
    assert f"{nist['hf_within_5pct']} of {nist['hf_covered_count']}" in nist_c["metric_text"]
    iaea_c = by_id["IAEA"]
    assert f"{iaea['rms_MeV']:.3f} MeV" in iaea_c["metric_text"]
    assert f"{iaea['within_1pct_count']} of {iaea['measured_count']}" in iaea_c["metric_text"]

    line_counts: dict[str, int] = {}
    for c in all_cards:
        assert f"id='card-{c['id']}'" in idx_txt, c["id"]
        assert c["code_doc"], c["id"]
        assert c["proof_url"] and c["words_href"] and c["code_url"], c["id"]
        m = re.fullmatch(r"https://github\.com/modemuser/physics/blob/main/([^#]+)#L(\d+)", c["proof_url"])
        assert m, f"proof link missing file#Lline: {c['proof_url']}"
        rel_p, ln = m.group(1), int(m.group(2))
        full_p = os.path.join(ROOT, rel_p)
        assert os.path.isfile(full_p), f"missing proof file: {rel_p}"
        if full_p not in line_counts:
            line_counts[full_p] = sum(1 for _ in open(full_p, encoding="utf-8", errors="replace"))
        assert 1 <= ln <= line_counts[full_p], f"bad line {ln} in {rel_p}"

        m_code = re.fullmatch(r"https://github\.com/modemuser/physics/(?:blob|tree)/main/([^#]+)(?:#L(\d+))?", c["code_url"])
        assert m_code, f"bad code link: {c['code_url']}"
        assert os.path.exists(os.path.join(ROOT, m_code.group(1))), f"missing code target: {m_code.group(1)}"

        w_base = c["words_href"].split("#", 1)[0]
        assert os.path.isfile(os.path.join(site_dir, w_base)), f"missing words target: {c['words_href']}"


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
        assert f"url=../one-map.html#{old_id}" in stub, old_id
        assert "cite-box" not in stub and len(stub) < 1000, old_id


def check_nav(site_dir: str) -> None:
    """Every page carries the one site menu: same items, same order, its section marked, every link resolving
    (tools/check_site_nav.py)."""
    import tempfile
    from build_site_pages import render_shell
    from check_site_nav import check_page, check_site_nav
    n, probs = check_site_nav(site_dir)
    assert n > 0, "no pages in site/"
    assert not probs, f"{len(probs)} menu problem(s), e.g. " + "; ".join(probs[:5])
    # the status pages' own sub-links are one secondary line under the title, not a second menu
    for name in ("index", "iaea", "nist", "pdg"):
        page = open(os.path.join(site_dir, "status", f"{name}.html"), encoding="utf-8").read()
        assert page.count("<p class='subnav'>") == 1, name
        assert page.index("<h1>") < page.index("<p class='subnav'>"), name
    site_css = open(os.path.join(site_dir, "site.css"), encoding="utf-8").read()
    for token in ("max-width: 480px", ".gh-ico", ".gh-lbl", ".wbtheme .wbt"):
        assert token in site_css, token
    idx = open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
    assert "class='gh-ico'" in idx and "class='gh-lbl'" in idx
    assert 'class="quick-links"' not in idx

    # Rule 1 repeated-nav checks: 5+ top-bar/section-line links in <p> or <ul> fail; single body links pass
    with tempfile.TemporaryDirectory() as td:
        for rel in ("index.html", "note.html", "letter.html", "article.html", "book.html", "questions.html",
                    "method.html", "feynman.html", "how-it-was-made.html", "two_stars.html", "one-map.html",
                    "crystal.html", "crystal-old.html", "holodeck/index.html", "sheets/index.html",
                    "sheets/cheatsheet.html", "sheets/cheatsheet-big.html", "sheets/hypercube.html",
                    "sheets/pdg.html", "sheets/nist.html", "status/index.html", "status/pdg.html",
                    "status/nist.html", "status/iaea.html", "claims/index.html"):
            p = os.path.join(td, rel)
            os.makedirs(os.path.dirname(p), exist_ok=True)
            open(p, "w", encoding="utf-8").write("<html></html>")
        open(os.path.join(td, "site.css"), "w", encoding="utf-8").write(site_css)
        cache: dict[str, str] = {}
        bad_p = render_shell("Test", active="home", body=(
            "<p><a href='note.html'>Note</a> · <a href='letter.html'>Letter</a> · "
            "<a href='article.html'>Article</a> · <a href='book.html'>Book</a> · <a href='one-map.html'>Map</a></p>"
        ))
        assert any("Rule 1" in pr for pr in check_page(td, "index.html", bad_p, cache)), "expected <p> repeated nav to fail"
        bad_ul = render_shell("Test", active="home", body=(
            "<ul><li><a href='note.html'>Note</a></li><li><a href='letter.html'>Letter</a></li>"
            "<li><a href='article.html'>Article</a></li><li><a href='book.html'>Book</a></li>"
            "<li><a href='one-map.html'>Map</a></li></ul>"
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


def check_method(site_dir: str) -> None:
    if not os.path.isfile(os.path.join(ROOT, "METHOD.md")):
        return
    txt = open(os.path.join(site_dir, "method.html"), encoding="utf-8").read()
    note_txt = open(os.path.join(site_dir, "note.html"), encoding="utf-8").read()
    idx_txt = open(os.path.join(site_dir, "index.html"), encoding="utf-8").read()
    assert "href='method.html'" in note_txt
    assert "<a href='method.html' aria-current='page'>Method</a> · <a href='method.html#code'>Code</a>" in txt
    assert "href='method.html#code'" in txt
    assert "<section id=\"code\"" in txt
    method_sec = idx_txt.split('id="method"', 1)[1].split("</section>", 1)[0]
    assert 'href="method.html"' in method_sec and 'href="method.html#code"' in method_sec
    for token in (
        "test_config", "test_numbers", "test_sides", "lake build", "pdg_views.py", "nuclei/chart.py",
        "src/python/physics", "physics/sides.py", "physics/machine_sheet.py", "physics/universe.py",
        "test_established.py", "registry/data/", "src/lean/",
    ):
        assert token in txt, token
    code_sec = txt.split('<section id="code"', 1)[1].split("</section>", 1)[0]
    assert "https://github.com/modemuser/physics/tree/main/src/python/physics" in code_sec
    assert "https://github.com/modemuser/physics/blob/main/src/python/physics/sides.py" in code_sec
    for kind, rel in re.findall(r"https://github\.com/modemuser/physics/(blob|tree)/main/([^'\"#?]+)", txt):
        target = os.path.join(ROOT, rel)
        if kind == "blob":
            assert os.path.isfile(target), f"method.html broken GitHub blob link: {rel}"
        else:
            assert os.path.isdir(target), f"method.html broken GitHub tree link: {rel}"


def check_cited(site_dir: str) -> None:
    """Every externally cited address in CITED_ADDRESSES must exist and keep its anchor."""
    import tempfile
    from check_site_nav import check_cited_addresses
    from site_common import CITED_ADDRESSES

    addrs = {addr: note for addr, note in CITED_ADDRESSES}
    for req in ("book.html#bell", "claims/CRY-2094.html"):
        assert req in addrs and addrs[req].strip(), f"missing or unnoted cited address: {req}"
    assert check_cited_addresses(site_dir) == []

    with tempfile.TemporaryDirectory() as td:
        os.makedirs(os.path.join(td, "claims"), exist_ok=True)
        open(os.path.join(td, "book.html"), "w", encoding="utf-8").write("<html><body><h3 id='bell'>Bell</h3></body></html>")
        open(os.path.join(td, "claims", "CRY-2094.html"), "w", encoding="utf-8").write("<html><body>CRY-2094</body></html>")
        assert check_cited_addresses(td) == []

        os.remove(os.path.join(td, "claims", "CRY-2094.html"))
        assert any("claims/CRY-2094.html" in p for p in check_cited_addresses(td))

        open(os.path.join(td, "claims", "CRY-2094.html"), "w", encoding="utf-8").write("<html><body>CRY-2094</body></html>")
        open(os.path.join(td, "book.html"), "w", encoding="utf-8").write("<html><body><h3>Bell</h3></body></html>")
        assert any("book.html#bell" in p for p in check_cited_addresses(td))


def main() -> int:
    site_dir = os.path.join(ROOT, "site")
    check_sheets(site_dir)
    check_iaea(site_dir)
    check_nist(site_dir)
    check_pdg_open_history(site_dir)
    check_titles(site_dir)
    check_method(site_dir)
    check_front_page(site_dir)
    check_homepage_cards(site_dir)
    check_claims_theme(site_dir)
    check_nav(site_dir)
    check_cited(site_dir)
    print("test_site_data: all site JSON data matches physics package and registry.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
