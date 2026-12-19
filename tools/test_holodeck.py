#!/usr/bin/env python3
"""Tests for the holodeck (tests first: run red before building holodeck/).

Checks:
  (a) Every Batch 11 view data file in site/holodeck/data/ equals the physics package's output on this commit.
  (b) Every view's address resolves, and every cell of physics.observer.sheets.cheatsheet that names a test has a view or its formula
      and source (and empty cells stay empty).
  (c) No external URL in the holodeck's files apart from the shared site chrome (MATHJAX_HEAD, ANALYTICS_HEAD,
      SITE_BASE_URL, REPO_URL).
  (d) check_site_nav passes on holodeck/index.html, and SITE_SECTIONS['see'] keeps its two entries.
  (e) True-width 390px phone screenshot helpers behave as specified.
  (f) Every picture's data file (all 17 live views) equals the package's output on this commit, recomputed here.
  (g) Every filled cell is mapped to a picture kind or to formula-only, matching STORYBOARD.md and CELL_MAP in build.py.
  (h) No physics in holodeck.js: Math.cos/Math.sin/Math.sqrt may only draw (rotate a view or draw a circle), each
      listed with its reason in a comment and checked against the allowlist.
  (i) Every formula is typeset (MathJax head present; no raw sum, sqrt, ^, \\ outside math, and clean rendered HTML).

NOTE (Part 2d audit): The holodeck is parked and excluded from SITE_SECTIONS['tools'] (consistent with
tools/test_visuals.py::test_the_holodeck_is_parked and tools/test_site_data.py::check_tools_section);
test_d_site_nav_compliance was updated accordingly. Remaining failures are stale holodeck code/output:
  - holodeck/build.py lines 952, 1004, 1314 call removed physics.machine.tick.bits (breaks test_a and test_f);
  - site/holodeck/data/sheet.json carries stale source names from the math/e8/ -> observer/ and legacy-placeholder -> ONE renames (breaks test_b);
  - site/holodeck/index.html carries stale site menu/breadcrumb (fails check_page in test_d).
Do not delete any tests in this file.
"""
from __future__ import annotations

import functools
import json
import math
import os
import re
import sys
from fractions import Fraction

import numpy as np

sys.dont_write_bytecode = True
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, ROOT)
sys.path.insert(0, os.path.join(ROOT, "tools"))
sys.path.insert(0, os.path.join(ROOT, "src", "python"))

from physics.math import alphabet, e8, kind as particles
from physics.observer.sheets import cheatsheet as C, storeys
from physics import config
from physics.observer import quantum, si, spacetime  # noqa: E402
from physics.data import codata  # noqa: E402
from physics.data import nist as AM  # noqa: E402
from physics.math.e8 import first_numbers as FN, lattice, series as ES  # noqa: E402
from physics.modem.screen import reflect
from physics.machine import tick  # noqa: E402
from physics.modem import day_sums
from physics.modem import readout
from physics.modem.projection import lens
from physics.modem.stack import links as L
from physics.modem import modem as MM, modulation as Mo, projection as P
from physics.observer.particles import rolling_triangle as RT
from physics.modem.translation import screening as SC  # noqa: E402
from physics.data import iaea as NM  # noqa: E402
from physics.observer.particles import koide_table as KT  # noqa: E402
from physics.data import pdg as PM  # noqa: E402
from physics.observer.quantum import gravity_entangles as GE  # noqa: E402
from physics.observer.spacetime import evaporation as EV, gravity as G, jacobson as JB  # noqa: E402
from physics.observer.matter.thermo import entropy as TE, modem_information as MI  # noqa: E402

FIVE_VIEWS: tuple[tuple[str, str, str], ...] = (
    ("time", "holon", "time__holon.json"),
    ("time", "waves", "time__waves.json"),
    ("velocity", "projection", "velocity__projection.json"),
    ("light", "screen", "light__screen.json"),
    ("charge", "lens", "charge__lens.json"),
)

NEW_TWELVE_VIEWS: tuple[tuple[str, str, str], ...] = (
    ("share-chi", "holon", "climb__zoom.json"),
    ("daleth-day", "waves", "daleth-day__waves.json"),
    ("const-lepton-ratios", "waves", "const-lepton-ratios__waves.json"),
    ("gimel-hour", "waves", "gimel-hour__waves.json"),
    ("gravity", "statistical", "gravity__statistical.json"),
    ("gravity", "einstein", "gravity__einstein.json"),
    ("mass", "holon", "mass__holon.json"),
    ("gravity", "projection", "gravity__projection.json"),
    ("mass", "lens", "mass__lens.json"),
    ("time", "E4", "time__E4.json"),
    ("light", "quantum", "light__quantum.json"),
    ("const-hbar", "lens", "const-hbar__lens.json"),
)

BATCH14_VIEWS: tuple[tuple[str, str, str], ...] = (
    ("gravity", "quantum", "gravity__quantum.json"),
)

BATCH24_VIEWS: tuple[tuple[str, str, str], ...] = (
    ("atoms", "quantum", "atoms__walkers.json"),
    ("gravity", "screen", "gravity__screen.json"),
)

ALL_PRIMARY_VIEWS = FIVE_VIEWS + NEW_TWELVE_VIEWS + BATCH14_VIEWS + BATCH24_VIEWS


def _load_json(site_dir: str, rel: str) -> dict:
    path = os.path.join(site_dir, "holodeck", "data", rel)
    assert os.path.isfile(path), f"missing holodeck data file: {path}"
    with open(path, encoding="utf-8") as f:
        return json.load(f)


@functools.lru_cache(maxsize=1)
def _all_data() -> tuple[dict, dict]:
    import holodeck.build as hb  # noqa: E402
    return hb.compute_all_data()


def test_a_package_recomputation(site_dir: str) -> None:
    # 1. Every written data file must match a fresh call to holodeck.build (cached via _all_data)
    fresh_sheet, fresh_views = _all_data()
    disk_sheet = _load_json(site_dir, "sheet.json")
    assert disk_sheet == fresh_sheet, "sheet.json differs from fresh holodeck.build recomputation"
    for row, col, fname in FIVE_VIEWS:
        addr = f"{row}/{col}"
        assert addr in fresh_views, f"missing view {addr} in holodeck.build"
        disk_v = _load_json(site_dir, fname)
        assert disk_v == fresh_views[addr], f"{fname} differs from fresh holodeck.build recomputation"

    # 2. Independently recompute time/holon (tick at E8)
    th = _load_json(site_dir, "time__holon.json")
    assert th["tick_order"] == 30 and th["day"] == 30
    assert len(th["roots"]) == 240
    assert len(th["radii"]) == 8
    exp_radii = lattice.coxeter_orbit_radii()
    for got_r, exp_r in zip(th["radii"], exp_radii):
        assert abs(got_r - exp_r) < 1e-9, (got_r, exp_r)
    w_mat = tick.tick_matrix()
    root_by_idx = {r["index"]: tuple(r["root"]) for r in th["roots"]}
    idx_by_root = {tuple(r["root"]): r["index"] for r in th["roots"]}
    assert set(idx_by_root) == {tuple(r) for r in e8.ROOTS}
    ring_counts: dict[int, int] = {}
    for entry in th["roots"]:
        rt = tuple(entry["root"])
        ring_counts[entry["ring"]] = ring_counts.get(entry["ring"], 0) + 1
        w_rt = tuple(int(v) for v in (w_mat @ np.array(rt, dtype=np.int64)))
        assert entry["next"] == idx_by_root[w_rt]
        assert tuple(entry["bits"]) == readout.bits(rt)
        ev, od = readout.counts(rt)
        assert entry["E"] == ev and entry["Q"] == od and entry["f"] == day_sums.day_sum(rt)
        pt = particles.particle(rt)
        assert entry["name"] == pt.name and entry["charge"] == str(pt.charge)
    assert ring_counts == {i: 30 for i in range(8)}
    assert len(root_by_idx) == 240

    # 3. Independently recompute time/waves (modulation at E9)
    tw = _load_json(site_dir, "time__waves.json")
    assert len(tw["roots"]) >= 5
    theta_row = np.array(e8.THETA, dtype=float) @ e8.CARTAN.astype(float)
    for item in tw["roots"]:
        rt = tuple(item["root"])
        g_exp = readout.bits(rt)
        assert tuple(item["bits"]) == g_exp
        assert item["period"] == Mo.period(rt)
        assert item["f"] == day_sums.day_sum(rt)
        assert item["s2"] == day_sums.alternating_sum(rt)
        br_exp = Mo.brightness(rt)
        assert sum(br_exp.values()) == 2
        for d in Mo.CARRIERS:
            got_b = item["brightness"][str(d)]
            assert Fraction(got_b["num"], got_b["den"]) == br_exp[d]
            p_vec = np.array([float(x) for x in Mo.piece(rt, d)])
            cur = p_vec.copy()
            exp_wave = []
            for _ in range(30):
                exp_wave.append(float(theta_row @ cur))
                cur = w_mat.astype(float) @ cur
            got_wave = item["carriers"][str(d)]
            assert len(got_wave) == 30
            assert max(abs(a - b) for a, b in zip(got_wave, exp_wave)) < 1e-10
        for t_idx in range(30):
            s_val = sum(item["carriers"][str(d)][t_idx] for d in Mo.CARRIERS)
            assert abs(s_val - g_exp[t_idx]) < 1e-10

    # 4. Independently recompute velocity/projection (the modem at E9)
    vp = _load_json(site_dir, "velocity__projection.json")
    exp_classes = sorted({reflect.sides(r) for r in e8.ROOTS})
    assert len(vp["classes"]) == len(exp_classes)
    for cls_item in vp["classes"]:
        ee, eo = cls_item["E_e"], cls_item["E_o"]
        assert (ee, eo) in exp_classes
        h = P.from_counts(eo, ee)
        assert Fraction(cls_item["u_num"], cls_item["u_den"]) == h.u
        assert abs(cls_item["u"] - float(h.u)) < 1e-12
        assert abs(cls_item["alpha"] - float(h.alpha)) < 1e-12
        assert abs(cls_item["omega"] - float(h.omega)) < 1e-12
        assert abs(cls_item["theta"] - h.theta) < 1e-12
        assert abs(cls_item["phi"] - h.phi) < 1e-12
        assert abs(cls_item["N"] - float(h.N)) < 1e-12
        assert abs(cls_item["psi2"] - float(h.psi2)) < 1e-12
        assert abs(cls_item["interval"] - float(h.interval)) < 1e-12
        assert abs(math.sin(h.theta) - math.tanh(h.phi)) < 1e-12
    assert len(vp["curve"]) >= 61
    for pt_item in vp["curve"]:
        u_val = pt_item["u"]
        assert abs(pt_item["theta"] - P.theta_of_u(u_val)) < 1e-12
        assert abs(pt_item["phi"] - P.phi_of_u(u_val)) < 1e-12
        assert abs(pt_item["N"] - (1.0 - u_val) / (1.0 + u_val)) < 1e-12
        assert abs(pt_item["psi2"] - (1.0 + u_val) ** 2) < 1e-12

    # 5. Independently recompute light/screen (spacetime at E12)
    ls = _load_json(site_dir, "light__screen.json")
    assert ls["signature"] == list(spacetime.signature(12)) == [3, 1]
    assert ls["observer_time_norm"] == int(spacetime.observer_time(12)[1]) == -12
    assert ls["links_e12"] == [list(v) for v in spacetime.null_links(12)]
    assert ls["gram"] == [[int(x) for x in row] for row in spacetime.link_gram(12)]
    assert ls["link_order"] == list(L.ORDERS[L.DEFAULT])
    for j, row in enumerate(ls["screen_links"]):
        exp_col = [float(x) for x in MM.SCREEN_LINKS[:, j]]
        assert max(abs(a - b) for a, b in zip(row, exp_col)) < 1e-12
    for j, ph in enumerate(ls["parity_headings"]):
        d = L.heading(j)
        pd = L.parity(d)
        assert ph["heading"] == [float(x) for x in d]
        assert ph["parity"] == [float(x) for x in pd]
        assert spacetime.link_reading(pd, 12) == ("light", Fraction(0))
    for rd in ls["readings"]:
        kind_exp, q_exp = spacetime.link_reading([Fraction(x).limit_denominator(12) for x in rd["counts"]], 12)
        assert rd["kind"] == kind_exp and abs(rd["q"] - float(q_exp)) < 1e-12

    # 6. Independently recompute charge/lens (measured CODATA/PDG comparison)
    cl = _load_json(site_dir, "charge__lens.json")
    m = {
        k: si.convert(PM.mass(i).value, "MeV", "GeV")
        for k, i in (("e", "S003"), ("mu", "S004"), ("tau", "S035"), ("t", "Q007"),
                     ("p", "S016"), ("n", "S017"), ("W", "S043"), ("Z", "S044"))
    }
    pairs = [(m["e"], 1.0), (m["mu"], 1.0), (m["tau"], 1.0), (m["t"], 4 / 3), ((m["p"] + m["n"]) / 6, 11 / 3)]
    inv128 = 1.0 / float(P.fine_structure(Fraction(-1, 4)))
    inv0 = SC.inverse_alpha_at_zero_read_by_the_modem(inv128, m["Z"], pairs, m["W"])
    cod_val, cod_unc, _ = codata.value("fine-structure constant")
    target = 1.0 / cod_val
    assert abs(cl["inv_alpha_hinge"] - inv128) < 1e-12
    assert abs(cl["inv_alpha_at_mz"] - inv0) < 1e-12
    assert abs(cl["inv_alpha_codata"] - target) < 1e-12
    assert abs(cl["codata_uncertainty_inv"] - (cod_unc / (cod_val ** 2))) < 1e-9
    slope_exp = SC.modem_reading_slope(120.0, pairs, m["W"])
    assert abs(cl["slope"] - slope_exp) < 1e-12
    mu_match_exp = SC.scale_for_inverse_alpha_at_zero(target, inv128, pairs, m["W"], m["W"], m["t"])
    assert abs(cl["mu_match_GeV"] - mu_match_exp) < 1e-9
    for pt_item in cl["curve"]:
        exp_val = SC.inverse_alpha_at_zero_read_by_the_modem(inv128, pt_item["mu"], pairs, m["W"])
        assert abs(pt_item["inv_alpha_zero"] - exp_val) < 1e-12


def test_b_addresses_and_cheatsheet_coverage(site_dir: str) -> None:
    import holodeck.build as hb  # noqa: E402

    sheet = _load_json(site_dir, "sheet.json")
    big_groups = hb._big_groups() if hasattr(hb, "_big_groups") else C.BIG_GROUPS
    big_rows = [r for _, rs in big_groups for r in rs]
    assert len(sheet["rows"]) == len(big_rows)
    assert len(sheet["columns"]) == len(C.BIG_COLUMNS)
    assert len(sheet["cells"]) == len(big_rows) * len(C.BIG_COLUMNS)
    counts = sheet.get("counts") or {}
    assert counts.get("rows") == len(big_rows)
    assert counts.get("columns") == len(C.BIG_COLUMNS)
    assert counts.get("filled") == sum(1 for c in sheet["cells"].values() if c["kind"] in ("view", "formula"))
    assert "atoms" in sheet["rows"], "missing holodeck atoms row in sheet.json"

    index_html = open(os.path.join(site_dir, "holodeck", "index.html"), encoding="utf-8").read()
    for row, col, fname in ALL_PRIMARY_VIEWS:
        addr = f"{row}/{col}"
        assert addr in sheet["views"], f"missing view {addr}"
        assert sheet["views"][addr]["data_file"] == fname
        cell = sheet["cells"][addr]
        assert cell["picture_kind"] in hb.PICTURE_KINDS, (addr, cell)
        assert cell["data_file"] == fname
        assert os.path.isfile(os.path.join(site_dir, "holodeck", "data", fname))
        assert f'href="#{addr}"' in index_html or f"href='#{addr}'" in index_html, f"missing link #{addr} in index.html"

    # Every cell in cheatsheet.py (and any holodeck-only rows like atoms) is faithfully represented
    for r_name in big_rows:
        r_slug = hb.ROW_SLUG[r_name]
        for col_key, n, _ in C.BIG_COLUMNS:
            addr = f"{r_slug}/{col_key}"
            assert addr in sheet["cells"], f"missing cell {addr}"
            cell = sheet["cells"][addr]
            spec = hb.resolve_big_cell_spec(r_name, col_key, n)
            if spec["kind"] == "empty":
                assert cell["kind"] == "empty"
                assert cell["math_html"] == "" and cell["const_html"] == ""
            elif spec["kind"] == "na":
                assert cell["kind"] == "na"
                assert cell["source"] == spec["source"]
            else:
                assert cell["kind"] in ("view", "formula"), (addr, cell)
                assert cell["source"] == spec["source"] and cell["source"]
                assert cell["math_html"] or cell["const_html"], (addr, cell)


def test_c_no_external_urls(site_dir: str) -> None:
    from site_common import ANALYTICS_HEAD, MATHJAX_HEAD, REPO_URL, SITE_BASE_URL  # noqa: E402

    hdir = os.path.join(site_dir, "holodeck")
    for fn in ("holodeck.js", "holodeck.css"):
        fp = os.path.join(hdir, fn)
        assert os.path.isfile(fp), f"missing {fp}"
        txt = open(fp, encoding="utf-8").read()
        assert not re.search(r"https?://", txt, re.I), f"external URL in {fn}"

    data_dir = os.path.join(hdir, "data")
    for fn in sorted(os.listdir(data_dir)):
        if fn.endswith(".json"):
            txt = open(os.path.join(data_dir, fn), encoding="utf-8").read()
            assert not re.search(r"https?://", txt, re.I), f"external URL in data/{fn}"

    idx = open(os.path.join(hdir, "index.html"), encoding="utf-8").read()
    stripped = idx.replace(MATHJAX_HEAD, "").replace(ANALYTICS_HEAD, "").replace(SITE_BASE_URL, "").replace(REPO_URL, "")
    m = re.search(r"https?://\S+", stripped, re.I)
    assert m is None, f"unexpected external URL in holodeck/index.html: {m.group(0)}"


def test_d_site_nav_compliance(site_dir: str) -> None:
    from check_site_nav import check_page  # noqa: E402
    from site_common import section_by_key  # noqa: E402

    tools = section_by_key("tools")
    assert tools is not None
    assert ("holodeck", "Holodeck", "holodeck/index.html") not in tools[3], (
        f"Holodeck is parked and should not be in tools: {tools[3]}"
    )
    assert all(href != "two_stars.html" for _, _, href in tools[3]), f"two_stars.html still in tools: {tools[3]}"
    assert not os.path.exists(os.path.join(site_dir, "two_stars.html")), "site/two_stars.html must not exist"
    assert not os.path.exists(os.path.join(site_dir, "sims", "run1893", "two_stars.html")), (
        "site/sims/run1893/two_stars.html redirect must not exist"
    )

    idx_path = os.path.join(site_dir, "holodeck", "index.html")
    assert os.path.isfile(idx_path), "missing site/holodeck/index.html"
    txt = open(idx_path, encoding="utf-8").read()
    assert "Placeholder" not in txt, "holodeck/index.html is still the placeholder"
    probs = check_page(site_dir, "holodeck/index.html", txt, {})
    assert probs == [], f"check_site_nav problems on holodeck/index.html: {probs}"


def test_e_screenshot_tool_helpers() -> None:
    import site_shots  # noqa: E402

    m390 = site_shots.build_device_metrics(390, 844)
    assert m390["width"] == 390 and m390["height"] == 844 and m390["mobile"] is True
    m1280 = site_shots.build_device_metrics(1280, 900)
    assert m1280["width"] == 1280 and m1280["mobile"] is False
    assert site_shots.add_theme_param("holodeck/index.html#time/holon", "dark") == "holodeck/index.html?theme=dark#time/holon"
    assert site_shots.add_theme_param("index.html", "light") == "index.html?theme=light"


def test_f_all_picture_data_recomputation(site_dir: str) -> None:
    # FIVE_VIEWS are already compared against _all_data() in test_a_package_recomputation
    _, fresh_views = _all_data()
    for row, col, fname in ALL_PRIMARY_VIEWS[len(FIVE_VIEWS):]:
        addr = f"{row}/{col}"
        assert addr in fresh_views, f"missing {addr} in compute_all_data()"
        disk = _load_json(site_dir, fname)
        assert disk == fresh_views[addr], f"{fname} differs from fresh build"

    # 1. Climb (share-chi/holon -> climb__zoom.json)
    cz = _load_json(site_dir, "climb__zoom.json")
    assert [round(r, 9) for r in cz["e8"]["radii"]] == [round(r, 9) for r in lattice.coxeter_orbit_radii()]
    assert len(cz["e8"]["roots"]) == 240
    assert cz["e9"]["carrier_ids"] == list(Mo.CARRIERS)
    assert cz["e12"]["links_e12"] == [list(v) for v in spacetime.null_links(12)]
    for j, row in enumerate(cz["e12"]["screen_links"]):
        exp_col = [float(x) for x in MM.SCREEN_LINKS[:, j]]
        assert max(abs(a - b) for a, b in zip(row, exp_col)) < 1e-12

    # 2. Block 2x3x5 (daleth-day/waves -> daleth-day__waves.json)
    bk = _load_json(site_dir, "daleth-day__waves.json")
    assert bk["dims"] == [2, 3, 5] and bk["day"] == 30
    assert len(bk["cells"]) == 30
    coords = {(c["m2"], c["m3"], c["m5"]) for c in bk["cells"]}
    assert len(coords) == 30
    for c in bk["cells"]:
        t = c["t"]
        assert (c["m2"], c["m3"], c["m5"]) == (t % 2, t % 3, t % 5)
    for item in bk["roots"]:
        rt = tuple(item["root"])
        assert tuple(item["bits"]) == readout.bits(rt)
        br_exp = Mo.brightness(rt)
        for d in Mo.CARRIERS:
            got_b = item["brightness"][str(d)]
            assert Fraction(got_b["num"], got_b["den"]) == br_exp[d]
        if item["key"] == "W":
            assert set(item["active_clocks"]) == {2}
        elif item["key"] == "gluon":
            assert set(item["active_clocks"]) == {3}
        elif item["key"] == "ring":
            assert set(item["active_clocks"]) == {5}
        elif item["key"] == "e^c":
            assert set(item["active_clocks"]) == {1, 5}
        elif item["key"] == "X":
            assert set(item["active_clocks"]) == {1, 2, 3}
        elif item["key"] == "L":
            assert set(item["active_clocks"]) == {1, 2, 5}
        elif item["key"] == "d^c":
            assert set(item["active_clocks"]) == {1, 3, 5}
        elif item["key"] == "Q":
            assert set(item["active_clocks"]) == {1, 2, 3, 5}

    # 3. Koide wheel (const-lepton-ratios/waves -> const-lepton-ratios__waves.json)
    kw = _load_json(site_dir, "const-lepton-ratios__waves.json")
    T_lep = KT.table("leptons")
    stay_exp = float(KT.staying_weight(T_lep).evalf())
    move_exp = float(KT.moving_weight(T_lep).evalf())
    assert abs(kw["staying_weight"] - stay_exp) < 1e-12
    assert abs(kw["moving_weight"] - move_exp) < 1e-12
    assert abs(stay_exp - move_exp) < 1e-12
    assert abs(kw["Q"] - float(KT.koide_q(T_lep).evalf())) < 1e-12
    assert abs(kw["Q"] - float(Fraction(2, 3))) < 1e-12
    assert kw["heaviest_mode"] == KT.heaviest_mode("leptons")
    shares_exp = KT.mass_state_shares("leptons")
    assert np.max(np.abs(np.array(kw["state_shares"]) - shares_exp)) < 1e-12
    assert abs(kw["delta_leptons"] - float(KT.phase("leptons"))) < 1e-12
    assert kw["phase_exact"] == str(KT.phase("leptons"))
    r_mu_e, r_tau_mu = KT.lepton_ratios()
    m_mu_e, m_tau_mu = KT.measured_lepton_ratios()
    assert abs(kw["lepton_ratios"]["mu_over_e"] - r_mu_e) < 1e-12
    assert abs(kw["lepton_ratios"]["tau_over_mu"] - r_tau_mu) < 1e-12
    assert abs(kw["measured_ratios"]["mu_over_e"] - m_mu_e) < 1e-12
    assert abs(kw["measured_ratios"]["tau_over_mu"] - m_tau_mu) < 1e-12
    assert abs(kw["ratio_rel_devs"]["mu_over_e"] - (r_mu_e / m_mu_e - 1.0)) < 1e-12
    assert abs(kw["ratio_rel_devs"]["tau_over_mu"] - (r_tau_mu / m_tau_mu - 1.0)) < 1e-12
    assert abs(kw["max_ratio_rel_dev"] - KT.lepton_ratio_deviation()) < 1e-12
    assert kw["test_citation"] == "observer/particles/test_koide_table.py::test_T3_the_lepton_mass_ratios"
    m_t3 = re.fullmatch(
        r"(src/python/physics/tests/observer/particles/test_koide_table\.py)#L(\d+)",
        kw["test_path"],
    )
    assert m_t3, kw["test_path"]
    t3_lines = open(os.path.join(ROOT, m_t3.group(1)), encoding="utf-8").read().splitlines()
    assert "def test_T3_the_lepton_mass_ratios" in t3_lines[int(m_t3.group(2)) - 1]
    m_pdg = [PM.mass(k).value for k in ("S003", "S004", "S035")]
    assert max(abs(a - b) for a, b in zip(kw["measured_masses_MeV"], m_pdg)) < 1e-9
    assert len(kw["delta_steps"]) >= 25
    for st in kw["delta_steps"]:
        T_d = KT.events_table(st["delta"])
        ev = sorted(np.linalg.eigvalsh(np.array(T_d.evalf().tolist(), dtype=complex)) ** 2)
        assert max(abs(a - b) for a, b in zip(st["masses"], ev)) < 1e-9
        assert abs(st["Q"] - float(Fraction(2, 3))) < 1e-12
        assert abs(st["mu_over_e"] - (st["masses"][1] / st["masses"][0])) < 1e-12
        assert abs(st["tau_over_mu"] - (st["masses"][2] / st["masses"][1])) < 1e-12
    hd_js = open(os.path.join(ROOT, "holodeck", "holodeck.js"), encoding="utf-8").read()
    koide_fn = hd_js.split("function renderKoideWheel", 1)[1].split("function renderRollingTriangle", 1)[0]
    assert "isPaused = true" in koide_fn, "Koide view must open paused at leptons phase"
    assert "hd.koide_btn_other" in koide_fn, "Koide view must read 'Other phases' from HD_WORDS"
    assert "lepton_ratios" in koide_fn and "test_citation" in koide_fn
    assert r"\sigma_e \sigma_o" not in koide_fn and "σ_e σ_o" not in koide_fn, (
        "Koide canvas must draw lowered subscripts cleanly, never raw underscore 'σ_e σ_o'"
    )
    assert "drawSubText" in koide_fn and "typesetMath(readout)" in koide_fn
    assert "αω" not in koide_fn and "observer's angle" not in koide_fn, (
        "Koide view must label the leptons' phase as σ_e σ_o, never αω or observer's angle"
    )
    sw_txt = open(os.path.join(ROOT, "paper", "site-words.tex"), encoding="utf-8").read()
    assert r"\sideword{hd.koide_btn_other}{Other phases}" in sw_txt
    assert r"\sigma_e \sigma_o" in sw_txt and "σ_e σ_o" not in sw_txt and "observer's angle" not in sw_txt
    assert "αω" not in open(os.path.join(ROOT, "holodeck", "build.py"), encoding="utf-8").read()
    sb_md = open(os.path.join(ROOT, "holodeck", "STORYBOARD.md"), encoding="utf-8").read()
    assert r"mass $4\sigma_e\sigma_o$" in sb_md and r"4\alpha\omega" not in sb_md, (
        "holodeck/STORYBOARD.md must use 4\\sigma_e\\sigma_o instead of 4\\alpha\\omega"
    )
    hd_idx_html = open(os.path.join(site_dir, "holodeck", "index.html"), encoding="utf-8").read()
    assert "4σ<sub>e</sub>σ<sub>o</sub>" in hd_idx_html and "mass <span class='hd-math'>4αω" not in hd_idx_html
    assert "delta = alpha omega" not in hd_idx_html

    # 4. Rolling triangle (gimel-hour/waves -> gimel-hour__waves.json)
    rt_d = _load_json(site_dir, "gimel-hour__waves.json")
    assert rt_d["rolling_power"] == RT.rolling_power() == 16
    assert rt_d["period"] == len(RT.cell_orbit()) == 15
    assert rt_d["cycle"] == list(RT.cycle())
    assert len(rt_d["steps"]) == 15
    for s, st in enumerate(rt_d["steps"]):
        assert st["step"] == s
        assert [tuple(c) for c in st["corners"]] == list(RT.corners(s))
        assert sorted(st["occupied"]) == sorted(RT.occupied(s))
        assert sorted(st["empty"]) == sorted(RT.empty(s))
    final_counts = rt_d["steps"][-1]["visit_counts"]
    for p_str, col_map in final_counts.items():
        for c_str, cnt in col_map.items():
            assert cnt == 3, (p_str, c_str, cnt)

    # 5. Hawking evaporation and Page curve (gravity/statistical -> gravity__statistical.json)
    ev_d = _load_json(site_dir, "gravity__statistical.json")
    assert abs(ev_d["page_time_share"] - EV.page_time_share()) < 1e-12
    assert abs(ev_d["page_time_share"] - (1.0 - 2.0 ** (-1.5))) < 1e-12
    assert abs(ev_d["lifetime_over_turn"] - float(EV.lifetime_over_turn(Fraction(1)))) < 1e-12
    t_evap_1 = EV.lifetime(Fraction(1))
    for pt in ev_d["mass_curve"]:
        exp_m = EV.mass_at(Fraction(1), pt["t_norm"] * t_evap_1)
        assert abs(pt["m_norm"] - exp_m) < 1e-9
    for n_str, p_pts in ev_d["page_curves"].items():
        n_bits = int(n_str)
        M0, bt = EV.bit_times(n_bits)
        t_tot = EV.lifetime(M0)
        assert len(p_pts) == len(bt) == n_bits + 1
        for got, (tk, sk) in zip(p_pts, bt):
            assert abs(got["t_norm"] - tk / t_tot) < 1e-9
            assert abs(got["S_bits"] - float(sk) / math.log(2.0)) < 1e-9

    # 6. Jacobson local horizons (gravity/einstein -> gravity__einstein.json)
    jb_d = _load_json(site_dir, "gravity__einstein.json")
    assert abs(jb_d["einstein_coeff"] - JB.einstein_coefficient()) < 1e-12
    assert abs(jb_d["eight_pi"] - 4.0 * alphabet.turn()) < 1e-12
    assert abs(jb_d["eta"] - JB.local_horizon(1.0).eta) < 1e-12
    assert abs(jb_d["mean_flux"] - JB.mean_link_flux_per_area()) < 1e-12
    by_lbl = {d["label"]: d for d in jb_d["directions"]}
    assert abs(by_lbl["axis (1,0,0)"]["flux"] - JB.link_flux_per_area((1, 0, 0))) < 1e-12
    assert abs(by_lbl["face (1,1,0)"]["flux"] - JB.link_flux_per_area((1, 1, 0))) < 1e-12
    assert abs(by_lbl["body (1,1,1)"]["flux"] - JB.link_flux_per_area((1, 1, 1))) < 1e-12
    for tr in jb_d["ray_bundles"]:
        exp_da = JB.focusing(tr["R_kk"], tr["lam0"])
        assert abs(tr["delta_A"] - exp_da) < 1e-12
        exp_dq = JB.flux_across(tr["T_kk"], 1.0, tr["lam0"])
        assert abs(tr["delta_Q"] - exp_dq) < 1e-12

    # 7. Seesaw of 240 roots (mass/holon -> mass__holon.json)
    mh = _load_json(site_dir, "mass__holon.json")
    assert len(mh["roots"]) == 240
    for item in mh["roots"]:
        rt = tuple(item["root"])
        ev, od = reflect.sides(rt)
        assert item["E_e"] == ev and item["E_o"] == od
        assert item["E"] == ev + od and item["p"] == ev - od
        assert item["m2"] == 4 * ev * od
        assert abs(item["u"] - (ev - od) / (ev + od)) < 1e-12

    # 8. Schwarzschild clock, ruler, and inversion (gravity/projection -> gravity__projection.json)
    gp = _load_json(site_dir, "gravity__projection.json")
    assert gp["horizon_rho_over_M"] == 0.5
    for pt in gp["curve"]:
        rho = Fraction(pt["rho_over_M"]).limit_denominator(10 ** 6)
        assert abs(pt["N"] - float(G.clock(Fraction(1), rho))) < 1e-6
        assert abs(pt["psi2"] - float(G.ruler(Fraction(1), rho))) < 1e-6
        assert abs(pt["R_over_M"] - float(G.areal_radius(Fraction(1), rho))) < 1e-5
        assert abs(pt["mirror_rho_over_M"] - 1.0 / (4.0 * float(rho))) < 1e-6

    # 9. Lens in depth (mass/lens -> mass__lens.json)
    ml = _load_json(site_dir, "mass__lens.json")
    for pt in ml["curve"]:
        y = pt["y"]
        for d in (1, 2, 3, 5):
            assert abs(pt["weights"][str(d)] - lens.focus_weight(d, y)) < 1e-12
        assert abs(pt["entropy"] - TE.lens_entropy(y)) < 1e-12
        assert abs(pt["fisher"] - MI.depth_fisher(y)) < 1e-12

    # 10. E-series ladder (time/E4 -> time__E4.json)
    te4 = _load_json(site_dir, "time__E4.json")
    assert len(te4["storeys"]) == 17
    for st in te4["storeys"]:
        n = st["n"]
        assert st["det"] == int(ES.det_exact(n))
        if n <= 8:
            assert st["pos_roots"] == int(ES.positive_real_roots(n, 40))
        if n >= 10:
            assert abs(st["salem_lambda"] - float(ES.stretch_exact(n))) < 1e-6
    births_exp = {
        "phi": FN.birth(5),
        "sqrt2": FN.birth(2),
        "sqrt3": FN.birth(3),
        "pi": int(FN.NUMBERS["pi"][0][1:]),
        "ln2": int(FN.NUMBERS["ln2"][0][1:]),
        "e": int(FN.NUMBERS["e"][0][1:]),
    }
    for b in te4["births"]:
        assert b["storey"] == births_exp[b["key"]]

    # 11. Bell pair correlation & CHSH (light/quantum -> light__quantum.json)
    lq = _load_json(site_dir, "light__quantum.json")
    eighth = alphabet.turn() / 8.0
    assert abs(lq["chsh_optimal"] - quantum.chsh(0.0, eighth, eighth / 2.0, -eighth / 2.0)) < 1e-12
    assert abs(lq["chsh_optimal"] - 2.0 * math.sqrt(2.0)) < 1e-12
    assert lq["local_bound"] == quantum.local_bound()
    for pt in lq["curve"]:
        assert abs(pt["corr"] - quantum.correlation(0.0, pt["angle_rad"])) < 1e-12

    # 12. Hydrogen-like levels vs NIST (const-hbar/lens -> const-hbar__lens.json)
    hl = _load_json(site_dir, "const-hbar__lens.json")
    m_e, m_p, m_n = (PM.mass(i).value for i in ("S003", "S016", "S017"))
    per_cm = si.convert(1, "eV", "cm^-1")
    alpha_val = config.get("alpha_em")
    total_levels = 0
    expected_total_levels = 0
    for ion in hl["ions"]:
        Z, N = ion["Z"], ion["N"]
        nucleus = m_p if N == 0 else Z * m_p + N * m_n - NM.binding(Z, N)
        mu = si.convert(m_e * nucleus / (m_e + nucleus), "MeV", "eV")
        za = Z * alpha_val
        ground = 1.0 / math.cosh(math.atanh(lens.level_speed(1, 0.5, za)))
        exp_count = sum(
            1 for r in AM.nist_levels(ion["spectrum"])
            if re.fullmatch(r"(\d+)[spdfghik]", r["config"]) and r["J"] and not math.isnan(r["level"].x)
        )
        assert ion["total_count"] == exp_count
        total_levels += ion["total_count"]
        expected_total_levels += exp_count
        for lv in ion["levels"]:
            exp_lens = mu * (1.0 / math.cosh(math.atanh(lens.level_speed(lv["n"], lv["j"], za))) - ground) * per_cm
            assert abs(lv["lens_cm1"] - exp_lens) < 1e-6
    assert total_levels == expected_total_levels == 386

    # 12b. Centre-and-arm & events table quantities in Koide view
    x2_exp, l2_exp = KT.triangle_lengths()
    assert abs(kw["centre_and_arm"]["x2"] - float(x2_exp)) < 1e-12
    assert abs(kw["centre_and_arm"]["lambda2"] - float(l2_exp)) < 1e-12
    assert abs(kw["events_s2"] - float(KT.half_share().evalf()) ** 2) < 1e-12

    # 13. Gravity entangling two bodies (gravity/quantum -> gravity__quantum.json)
    gq = _load_json(site_dir, "gravity__quantum.json")
    pa = tuple(Fraction(x) for x in gq["places_a"])
    pb = tuple(Fraction(x) for x in gq["places_b"])
    ma, mb, lam = Fraction(gq["m_a"]), Fraction(gq["m_b"]), Fraction(gq["lam"])
    dists = GE.distances(pa, pb)
    for k, dv in dists.items():
        key = f"{k[0]}{k[1]}"
        assert gq["distances"][key] == float(dv)
    assert gq["d_min"] == float(min(dists.values()))
    for pt in gq["curve"]:
        tk = int(pt["ticks"])
        phi_each = GE.turns_at_rest(ma, mb, lam, tk, pa, pb, rule="each possibility")
        phi_read = GE.turns_at_rest(ma, mb, lam, tk, pa, pb, rule="as read")
        d_each = float(GE.yardstick(phi_each))
        d_read = float(GE.yardstick(phi_read))
        d_newt = float(GE.newton_yardstick(ma * mb * lam, tk, dists))
        d_ret = float(GE.retarded_yardstick(tk, ma * mb * lam, pa, pb))
        assert abs(pt["delta_each"] - d_each) < 1e-12
        assert abs(pt["delta_read"] - d_read) < 1e-12
        assert pt["delta_read"] == 0.0
        assert abs(pt["delta_newton"] - d_newt) < 1e-12
        assert abs(pt["delta_retarded"] - d_ret) < 1e-12
        m_tbl = np.exp(1j * np.array([[0.0, 0.0], [0.0, d_each]])) / 2.0
        assert abs(pt["concurrence_each"] - GE.concurrence_of_table(m_tbl)) < 1e-12
        assert pt["concurrence_read"] == 0.0

    # 14. Atom from signed walkers (atoms/quantum -> atoms__walkers.json)
    from physics.observer.atoms.walkers import cloud  # noqa: E402
    aw = _load_json(site_dir, "atoms__walkers.json")
    assert aw["view"] == "atoms/quantum"
    assert len(aw["levels"]) >= 4
    keys = [lv["key"] for lv in aw["levels"]]
    assert "H_1s" in keys and aw["levels"][0]["Z"] == 1 and aw["levels"][0]["state"] == "1s"
    assert any(lv["state"] == "1s2s_3S" for lv in aw["levels"])
    assert any(lv["state"] == "1s2p_3P" for lv in aw["levels"])
    assert isinstance(aw.get("omitted"), list) and len(aw["omitted"]) >= 2
    for lv in aw["levels"]:
        cp = lv["cloud_params"]
        ep = lv["export_params"]
        c_fresh = cloud.walker_cloud(**cp)
        pts_fresh = cloud.export_points(c_fresh, n_show=ep["n_show"], seed=ep["seed"])
        assert abs(lv["energy_ry"] - pts_fresh["energy_ry"]) < 1e-12
        assert abs(lv["se_ry"] - pts_fresh["se_ry"]) < 1e-12
        assert lv["n_recorded"] == pts_fresh["n_recorded"]
        assert abs(lv["ess_pure"] - pts_fresh["ess_pure"]) < 1e-12
        assert lv["mixed"] == pts_fresh["mixed"]
        assert lv["pure"] == pts_fresh["pure"]
        assert lv["radial_pure"] == pts_fresh["radial_pure"]
        assert lv["radial_mixed"] == pts_fresh["radial_mixed"]
    assert 'href="#atoms/quantum"' in hd_idx_html or "href='#atoms/quantum'" in hd_idx_html

    # 15. Two stars on the screen (gravity/screen -> gravity__screen.json)
    gs = _load_json(site_dir, "gravity__screen.json")
    assert gs["view"] == "gravity/screen"
    assert len(gs["presets"]) >= 4
    assert 0.8 in [p["M_over_R"] for p in gs["presets"]]
    for preset in gs["presets"]:
        k = preset["M_over_R"]
        exp_own_u = float(Fraction(3, 2) * G.u_of(Fraction(k).limit_denominator(10**4), Fraction(1)))
        assert abs(preset["own_u"] - exp_own_u) < 1e-12
        assert abs(preset["merged_limit_rho"] - k) < 1e-12
        for fr in preset["frames"]:
            d = fr["d_over_R"]
            # Verify exterior star field via gravity.u_of and subcritical clock via projection.clock
            if d > 2.0:
                u_mid_expected = 2.0 * float(G.u_of(Fraction(k).limit_denominator(10**4), Fraction(d / 2.0).limit_denominator(10**4)))
                mid_pt = min(fr["axis_profile"], key=lambda p: abs(p["x"]))
                if abs(mid_pt["x"]) < 1e-9:
                    assert abs(mid_pt["u"] - u_mid_expected) < 1e-4
            if not fr["critical"]:
                n_exp = float(P.clock(Fraction(fr["max_u"]).limit_denominator(10**6)))
                assert abs(fr["min_clock_N"] - n_exp) < 1e-5
            else:
                assert fr["min_clock_N"] == 0.0
                assert fr["critical_volume"] > 0.0 and fr["equiv_radius"] > 0.0
    assert 'href="#gravity/screen"' in hd_idx_html or "href='#gravity/screen'" in hd_idx_html


def _parse_storyboard_cell_map() -> dict[str, tuple[str, str]]:
    sb_path = os.path.join(ROOT, "holodeck", "STORYBOARD.md")
    assert os.path.isfile(sb_path), "missing holodeck/STORYBOARD.md"
    txt = open(sb_path, encoding="utf-8").read()
    m = re.search(r"### Cell map\s*\n+\|\s*address\s*\|\s*kind\s*\|\s*detail\s*\|\s*\n\|[-| ]+\|\s*\n(.*?)(?:\n---|\Z)", txt, re.S)
    assert m is not None, "STORYBOARD.md missing '### Cell map' markdown table"
    out: dict[str, tuple[str, str]] = {}
    for line in m.group(1).strip().splitlines():
        line = line.strip()
        if not line.startswith("|"):
            continue
        parts = [p.strip() for p in line.strip("|").split("|")]
        assert len(parts) == 3, f"malformed cell map row: {line}"
        addr, kind, detail = parts
        out[addr] = (kind, detail)
    return out


def test_g_storyboard_and_cell_map(site_dir: str) -> None:
    import holodeck.build as hb  # noqa: E402

    sb_map = _parse_storyboard_cell_map()
    sheet = _load_json(site_dir, "sheet.json")
    filled = {addr for addr, cell in sheet["cells"].items() if cell["kind"] in ("view", "formula")}
    assert len(filled) == sheet["counts"]["filled"]
    assert set(sb_map) == filled, (
        f"STORYBOARD.md cell map mismatch: missing={sorted(filled - set(sb_map))[:5]}, "
        f"extra={sorted(set(sb_map) - filled)[:5]}"
    )
    assert set(hb.CELL_MAP) == filled, (
        f"build.py CELL_MAP mismatch: missing={sorted(filled - set(hb.CELL_MAP))[:5]}, "
        f"extra={sorted(set(hb.CELL_MAP) - filled)[:5]}"
    )
    for addr, want_kind in (
        ("gravity/einstein", "horizon-focus"),
        ("gravity/statistical", "curve-over-time"),
        ("area/statistical", "curve-over-time"),
        ("information/statistical", "curve-over-time"),
        ("gimel-hour/waves", "rolling-triangle"),
        ("const-lepton-ratios/holon", "koide-wheel"),
        ("const-lepton-ratios/holons", "koide-wheel"),
        ("const-lepton-ratios/waves", "koide-wheel"),
        ("gravity/quantum", "curve-over-time"),
        ("gravity/screen", "two-stars"),
        ("atoms/quantum", "walker-cloud"),
    ):
        assert hb.CELL_MAP[addr]["kind"] == want_kind, (addr, hb.CELL_MAP[addr])

    data_dir = os.path.join(site_dir, "holodeck", "data")
    for addr in sorted(filled):
        sb_kind, sb_detail = sb_map[addr]
        bm = hb.CELL_MAP[addr]
        assert sb_kind == bm["kind"], f"kind mismatch at {addr}: STORYBOARD={sb_kind}, build.py={bm['kind']}"
        if bm["kind"] == "formula-only":
            assert bm.get("reason") and sb_detail, f"missing formula-only reason at {addr}"
        else:
            assert bm["kind"] in hb.PICTURE_KINDS, f"unknown picture kind at {addr}: {bm['kind']}"
            assert bm.get("data_file"), f"missing data_file at {addr}"
            assert os.path.isfile(os.path.join(data_dir, bm["data_file"])), f"missing {bm['data_file']} for {addr}"
        cell = sheet["cells"][addr]
        assert cell["picture_kind"] == bm["kind"]


def test_h_no_physics_in_js(site_dir: str) -> None:
    """Any Math.cos / Math.sin / Math.sqrt in holodeck.js may only draw (rotate a view or draw a circle/pixel)."""
    for fp in (
        os.path.join(ROOT, "holodeck", "holodeck.js"),
        os.path.join(site_dir, "holodeck", "holodeck.js"),
    ):
        assert os.path.isfile(fp), f"missing {fp}"
        txt = open(fp, encoding="utf-8").read()
        allow_block = re.search(r"JS_DRAW_MATH_ALLOWLIST:(.*?)\*/", txt, re.S)
        assert allow_block is not None, f"missing JS_DRAW_MATH_ALLOWLIST header comment in {fp}"
        listed_reasons = [ln.strip(" *-\t") for ln in allow_block.group(1).splitlines() if ":" in ln]
        assert listed_reasons, f"empty JS_DRAW_MATH_ALLOWLIST in {fp}"

        banned_math = re.compile(r"\bMath\.(?:exp|tan|tanh|sinh|cosh|asin|acos|atan|atan2|pow|log)\b")
        draw_math = re.compile(r"\bMath\.(?:cos|sin|sqrt)\b")
        for lineno, line in enumerate(txt.splitlines(), 1):
            stripped = line.strip()
            if stripped.startswith(("/*", "*", "//")):
                continue
            mb = banned_math.search(line)
            assert mb is None, f"{fp}:{lineno}: physics Math call {mb.group(0)} not allowed in JS: {line.strip()}"
            if draw_math.search(line):
                md = re.search(r"//\s*DRAW-ONLY:\s*(.+)$", line)
                assert md is not None, f"{fp}:{lineno}: Math.cos/sin/sqrt must carry '// DRAW-ONLY: <reason>': {line.strip()}"
                reason = md.group(1).strip()
                assert any(reason in lr or lr.split(":", 1)[-1].strip() in reason for lr in listed_reasons), (
                    f"{fp}:{lineno}: DRAW-ONLY reason {reason!r} not listed in JS_DRAW_MATH_ALLOWLIST"
                )


def test_i_every_formula_typeset(site_dir: str) -> None:
    from site_common import MATHJAX_HEAD  # noqa: E402

    idx = open(os.path.join(site_dir, "holodeck", "index.html"), encoding="utf-8").read()
    assert MATHJAX_HEAD.strip() in idx, "holodeck/index.html missing site MATHJAX_HEAD"

    sheet = _load_json(site_dir, "sheet.json")
    raw_html_re = re.compile(
        r"\b(?:sum|sqrt|binom|frac|tfrac|dfrac|prod|int|oint|mathrm|operatorname|text|mathbb|mathbf|boldsymbol|rm|perp|langle|rangle|uparrow|downarrow|dagger)\b|\^|\\"
    )
    raw_outside_math_re = re.compile(r"\b(?:sum|sqrt)\b|\^|\\")
    for addr, cell in sheet["cells"].items():
        if cell["kind"] not in ("view", "formula"):
            continue
        for field in ("math_html", "const_html"):
            plain = re.sub(r"<[^>]+>", "", cell.get(field) or "")
            m = raw_html_re.search(plain)
            assert m is None, f"{addr} {field} has untypeset token {m.group(0)!r}: {plain}"
        for field in ("math_tex", "const_tex"):
            assert field in cell, f"{addr} missing {field}"
            tex = cell[field] or ""
            assert tex.count("$") % 2 == 0, f"{addr} {field} has unbalanced $ delimiters: {tex}"
            outside = re.sub(r"\$[^$]*\$", " ", tex)
            m2 = raw_outside_math_re.search(outside)
            assert m2 is None, f"{addr} {field} has raw token {m2.group(0)!r} outside math: {tex}"


def main() -> int:
    site_dir = os.path.join(ROOT, "site")
    tests = [
        ("test_a_package_recomputation", lambda: test_a_package_recomputation(site_dir)),
        ("test_b_addresses_and_cheatsheet_coverage", lambda: test_b_addresses_and_cheatsheet_coverage(site_dir)),
        ("test_c_no_external_urls", lambda: test_c_no_external_urls(site_dir)),
        ("test_d_site_nav_compliance", lambda: test_d_site_nav_compliance(site_dir)),
        ("test_e_screenshot_tool_helpers", test_e_screenshot_tool_helpers),
        ("test_f_all_picture_data_recomputation", lambda: test_f_all_picture_data_recomputation(site_dir)),
        ("test_g_storyboard_and_cell_map", lambda: test_g_storyboard_and_cell_map(site_dir)),
        ("test_h_no_physics_in_js", lambda: test_h_no_physics_in_js(site_dir)),
        ("test_i_every_formula_typeset", lambda: test_i_every_formula_typeset(site_dir)),
    ]
    failed = 0
    for name, fn in tests:
        try:
            fn()
            print(f"PASS {name}", flush=True)
        except Exception as exc:
            failed += 1
            print(f"FAIL {name}: {type(exc).__name__}: {exc}", flush=True)
    if failed:
        print(f"test_holodeck: {failed}/{len(tests)} failed (RED).", flush=True)
        return 1
    print(f"test_holodeck: all {len(tests)} checks passed (GREEN).", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
