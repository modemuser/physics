#!/usr/bin/env python3
"""Tests for the rebuilt holodeck (tests first: run red before building holodeck/).

Checks:
  (a) Every data file in site/holodeck/data/ equals the physics package's output on this commit, recomputed here.
  (b) Every view's address resolves, and every cell of physics.cheatsheet that names a test has a view or its formula
      and source (and empty cells stay empty).
  (c) No external URL in the holodeck's files apart from the shared site chrome (ANALYTICS_HEAD, SITE_BASE_URL, REPO_URL).
  (d) check_site_nav passes on holodeck/index.html, and SITE_SECTIONS['see'] keeps its two entries.
  (e) True-width 390px phone screenshot helpers behave as specified.
"""
from __future__ import annotations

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

from physics import cheatsheet as C, codata, e8, particles, si, spacetime  # noqa: E402
from physics.e8 import lattice  # noqa: E402
from physics.machine import reflect, tick  # noqa: E402
from physics.modem import links as L, modem as MM, modulation as Mo, projection as P, screening as SC  # noqa: E402
from physics.particles import measured as PM  # noqa: E402

FIVE_VIEWS: tuple[tuple[str, str, str], ...] = (
    ("time", "holon", "time__holon.json"),
    ("time", "waves", "time__waves.json"),
    ("velocity", "projection", "velocity__projection.json"),
    ("light", "screen", "light__screen.json"),
    ("charge", "lens", "charge__lens.json"),
)


def _load_json(site_dir: str, rel: str) -> dict:
    path = os.path.join(site_dir, "holodeck", "data", rel)
    assert os.path.isfile(path), f"missing holodeck data file: {path}"
    with open(path, encoding="utf-8") as f:
        return json.load(f)


def test_a_package_recomputation(site_dir: str) -> None:
    import holodeck.build as hb  # noqa: E402

    # 1. Every written data file must match a fresh call to holodeck.build
    fresh_sheet, fresh_views = hb.compute_all_data()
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
        assert tuple(entry["bits"]) == tick.bits(rt)
        ev, od = tick.counts(rt)
        assert entry["E"] == ev and entry["Q"] == od and entry["f"] == tick.day_sum(rt)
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
        g_exp = tick.bits(rt)
        assert tuple(item["bits"]) == g_exp
        assert item["period"] == Mo.period(rt)
        assert item["f"] == tick.day_sum(rt)
        assert item["s2"] == tick.alternating_sum(rt)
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
    big_rows = [r for _, rs in C.BIG_GROUPS for r in rs]
    assert len(sheet["rows"]) == len(big_rows) == 44
    assert len(sheet["columns"]) == len(C.BIG_COLUMNS) == 24
    assert len(sheet["cells"]) == len(big_rows) * len(C.BIG_COLUMNS) == 1056

    index_html = open(os.path.join(site_dir, "holodeck", "index.html"), encoding="utf-8").read()
    assert len(sheet["views"]) == len(FIVE_VIEWS)
    for row, col, fname in FIVE_VIEWS:
        addr = f"{row}/{col}"
        assert addr in sheet["views"], f"missing view {addr}"
        assert sheet["views"][addr]["data_file"] == fname
        cell = sheet["cells"][addr]
        assert cell["kind"] == "view", (addr, cell)
        assert cell["data_file"] == fname
        assert os.path.isfile(os.path.join(site_dir, "holodeck", "data", fname))
        assert f'href="#{addr}"' in index_html or f"href='#{addr}'" in index_html, f"missing link #{addr} in index.html"

    # Every cell in cheatsheet.py that names a test/fn (or NA or None) is faithfully represented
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
    from site_common import ANALYTICS_HEAD, REPO_URL, SITE_BASE_URL  # noqa: E402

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
    stripped = idx.replace(ANALYTICS_HEAD, "").replace(SITE_BASE_URL, "").replace(REPO_URL, "")
    m = re.search(r"https?://\S+", stripped, re.I)
    assert m is None, f"unexpected external URL in holodeck/index.html: {m.group(0)}"


def test_d_site_nav_compliance(site_dir: str) -> None:
    from check_site_nav import check_page  # noqa: E402
    from site_common import section_by_key  # noqa: E402

    see = section_by_key("see")
    assert see is not None
    assert see[3] == (
        ("holodeck", "Holodeck", "holodeck/index.html"),
        ("two-stars", "Two stars", "two_stars.html"),
    ), f"See section altered: {see[3]}"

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


def main() -> int:
    site_dir = os.path.join(ROOT, "site")
    tests = [
        ("test_a_package_recomputation", lambda: test_a_package_recomputation(site_dir)),
        ("test_b_addresses_and_cheatsheet_coverage", lambda: test_b_addresses_and_cheatsheet_coverage(site_dir)),
        ("test_c_no_external_urls", lambda: test_c_no_external_urls(site_dir)),
        ("test_d_site_nav_compliance", lambda: test_d_site_nav_compliance(site_dir)),
        ("test_e_screenshot_tool_helpers", test_e_screenshot_tool_helpers),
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
