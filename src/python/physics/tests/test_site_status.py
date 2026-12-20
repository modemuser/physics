"""Verify the status chart builders match the package (`physics.observer.nuclei`, `physics.observer.atoms`, `registry/`)."""
from __future__ import annotations

import importlib.util
import pathlib
import statistics
from typing import Any, cast

from physics.data import codata
from physics.observer.atoms import valence as AV
from physics.data import nist as AM
from physics.observer.atoms.field import hartree_fock as HF
from physics.observer.nuclei import chart as NC
from physics.data import iaea as NM

ROOT = pathlib.Path(__file__).resolve().parents[4]


def _load_status_builder() -> Any:
    path = ROOT / "tools" / "build_status.py"
    spec = importlib.util.spec_from_file_location("build_status", str(path))
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_iaea_status_matches_package() -> None:
    from physics import config
    bs: Any = _load_status_builder()
    iaea: dict[str, Any] = bs.build_iaea_data()
    gs = NM.ground_states()
    assert iaea["measured_count"] == len(gs) == 2540
    assert iaea["covered_count"] == len(gs)
    assert abs(float(iaea["coverage"]) - 1.0) < 1e-12
    rels = [abs(float(NC.binding(z, n)) - m) / m for (z, n), m in gs.items()]
    assert abs(float(iaea["median_rel_err"]) - statistics.median(rels)) < 1e-12
    expected = {name for name, s in config.SETTINGS.items() if any(u.startswith("observer.nuclei.chart.") for u in s.used_by)}
    by_name = {s["name"]: s for s in iaea["settings"]}
    assert set(by_name) == expected
    for name in expected:
        assert by_name[name]["kind"] == config.SETTINGS[name].kind


def test_nist_status_matches_package() -> None:
    """Verify build_nist_data() matches physics.data.nist, valence configurations, Dirac hydrogen ratios, and Rydberg scale.
    tolerance: HF.first_ionization(1) vs CODATA Rydberg (< 1e-8 eV) covers finite 34-exponent radial grid discretization (~1.4e-10 eV)."""
    import math
    from physics import config
    bs: Any = _load_status_builder()
    nist: dict[str, Any] = bs.build_nist_data(str(ROOT), include_hf=False)
    ie = AM.ionization_energies(0)
    assert nist["measured_count"] == len(ie)
    assert nist["closures_measured"] == AM.closed_shells()
    exact = sum(
        1 for z in ie
        if {k: v for k, v in AV.built_configuration(z).items() if v}
        == {k: v for k, v in AV.measured_configuration(z).items() if v}
    )
    assert nist["config_exact_count"] == exact
    # tolerance: finite 34-exponent basis / radial grid discretization (~1.4e-10 eV) against CODATA Rydberg
    assert abs(float(HF.first_ionization(1)) - codata.value("Rydberg constant times hc in eV")[0]) < 1e-8
    alpha = float(config.get("alpha_em"))
    lim = AM.limit("H I").x
    b1_meas = lim - AM.level("H I", "1s", "1/2").x
    # Independent analytic Dirac Coulomb binding energy at j = 1/2 (kappa = 1):
    # E_{n,1/2} / m = (1 + alpha^2 / (n - 1 + sqrt(1 - alpha^2))^2)^(-1/2), B = m - E
    gamma = math.sqrt(1.0 - alpha * alpha)
    b1_dirac = 1.0 - gamma
    cfg_by_n = {1: "1s", 2: "2p", 3: "3p", 4: "4p", 5: "5p", 6: "6p"}
    for row in nist["hydrogen_shells"]:
        n = int(row["n"])
        cfg = cfg_by_n[n]
        assert row["config"] == cfg and row["J"] == "1/2"
        expected_meas = (lim - AM.level("H I", cfg, "1/2").x) / b1_meas
        bn_dirac = 1.0 - (1.0 + (alpha / (n - 1 + gamma)) ** 2) ** -0.5
        expected_dirac_ratio = bn_dirac / b1_dirac
        assert abs(float(row["ratio_to_B1"]) - expected_meas) < 1e-12
        assert abs(float(row["package_ratio"]) - expected_dirac_ratio) < 1e-10
        assert abs(float(row["package_ratio"]) - 1.0 / (n * n)) < alpha * alpha


def test_pdg_and_open_problems_match_registry() -> None:
    import json
    import re
    from physics.observer.particles import pdg_views
    bs: Any = _load_status_builder()
    pdg_disk = cast(dict[str, Any], json.loads((ROOT / "sheets" / "pdg.json").read_text(encoding="utf-8")))
    pdg_live = pdg_views.to_json()
    from physics.tests.targets import same_up_to_rounding
    assert same_up_to_rounding(json.loads(json.dumps(pdg_live)), pdg_disk)
    pdg: dict[str, Any] = bs.build_pdg_data(str(ROOT))
    assert same_up_to_rounding(json.loads(json.dumps(pdg)), pdg_disk)
    assert pdg["chart"] == "pdg" and pdg["status"] == "computed"
    assert int(pdg["row_count"]) == len(pdg["rows"]) > 0
    assert (
        int(pdg["within_error_count"]) + int(pdg["within_1pct_count"])
        + int(pdg["within_limit_count"]) + int(pdg["off_count"])
        == int(pdg["row_count"])
    )
    op: dict[str, Any] = bs.build_open_problems_data(str(ROOT))
    assert int(op["open_debts_count"]) > 0
    assert len(op["sections"]) > 0
    headlines = cast(list[dict[str, Any]], json.loads((ROOT / "registry" / "headlines.json").read_text(encoding="utf-8")))
    cited: set[str] = set()
    for h in headlines:
        for k in ("records", "putins", "names"):
            vals = cast(list[str], h.get(k) or [])
            cited.update(vals)
        parts = cast(list[dict[str, Any]], h.get("parts") or [])
        for p in parts:
            p_recs = cast(list[str], p.get("records") or [])
            cited.update(p_recs)
    crystal_ids = {
        json.loads(line)["id"]
        for line in (ROOT / "registry" / "results" / "crystal.jsonl").read_text(encoding="utf-8").splitlines()
        if line.strip()
    }
    allowed = {"hollow", "undecided", "not_evaded", "broken", "different", "evaded"}
    bad_re = re.compile(
        r"\btower\b|\bNOR\b|\bgates?\b|ones and noughts"
        r"|\ba\s+reading,\s*not\s+proven\b|\bnot\s+shown\b|\blooks\s+like\b|\bnot\s+derived\b",
        re.I,
    )
    seen_debt_ids: set[str] = set()
    for sec in op["sections"]:
        for d in sec["open_debts"]:
            assert d["kind"] == "debt"
            assert d["id"] in crystal_ids or d["id"] in cited
            assert not bad_re.search(d["title"]), d
            seen_debt_ids.add(d["id"])
        for e in sec["established_unreached"]:
            assert e["state"] in allowed
            assert not bad_re.search(e["name"]), e
    assert "CRY-025" not in seen_debt_ids
    iaea: dict[str, Any] = bs.build_iaea_data()
    nist: dict[str, Any] = bs.build_nist_data(str(ROOT), include_hf=False)
    pdg_d: dict[str, Any] = bs.build_pdg_data(str(ROOT))
    snap = bs.make_snapshot("current", iaea, nist, pdg_d, op)
    hist = bs.build_history(str(ROOT), snap)
    assert not any("(seed)" in str(e.get("version", "")) for e in hist)
    assert hist[-1]["version"] == "current"
    if "v0.1" in bs._git_v_tags(str(ROOT)):       # the releases' tags: a shallow checkout (CI's test jobs) has none, or only the tag it builds
        assert len(hist) >= 2 and hist[0]["version"] == "v0.1"
        assert abs(float(hist[0]["charts"]["iaea"]["coverage"]) - 1.0) < 1e-12
        assert float(hist[0]["charts"]["nist"]["coverage"]) == 0.0
        assert hist[0]["registry"]["records_total"] > 0
    else:
        assert hist[0]["version"] != "v0.1"
    assert abs(float(hist[-1]["charts"]["pdg"]["coverage"]) - float(pdg["coverage"])) < 1e-12

    pdg_html: str = bs.render_pdg_html(pdg, root=str(ROOT))
    status_html: str = bs.render_status_index(iaea, nist, pdg, op, hist, "current")
    assert not bad_re.search(pdg_html)
    assert not bad_re.search(status_html)
    assert "(pending)" not in pdg_html and "(pending)" not in status_html
    assert "MathJax" in pdg_html
    assert f"<td>Rows</td><td class=\"num\">{pdg['row_count']}</td>" in pdg_html
    assert f"<td>Within error</td><td class=\"num\">{pdg['within_error_count']}</td>" in pdg_html
    assert f"<td>Within 1%</td><td class=\"num\">{pdg['within_1pct_count']}</td>" in pdg_html
    assert f"<td>Within limit</td><td class=\"num\">{pdg['within_limit_count']}</td>" in pdg_html
    assert f"<td>Off</td><td class=\"num\">{pdg['off_count']}</td>" in pdg_html
    assert f"<td class=\"num\">{pdg['covered_count']} / {pdg['measured_count']}</td>" in pdg_html
    assert f"{pdg['covered_not_off_count']} / {pdg['measured_count']} not off" in pdg_html
    assert "Figure 1." in pdg_html
    assert "test_every_row_holds_its_tolerance_or_is_off_on_purpose" not in pdg_html
    assert 'class="kpi"' not in pdg_html and 'class="kpi"' not in status_html
    assert f'<h2><span class="num">4</span> Not yet predicted ({len(pdg["missing"])})</h2>' in pdg_html
    assert f'<h2><span class="num">5</span> Predicted, no PDG value ({len(pdg["no_pdg_value"])})</h2>' in pdg_html
    rows_sec = pdg_html.split("id=\"pdg-rows\"", 1)[1].split("id=\"pdg-missing\"", 1)[0]
    missing_tbody = pdg_html.split("id=\"pdg-missing\"", 1)[1].split("<tbody>", 1)[1].split("</tbody>", 1)[0]
    no_val_tbody = pdg_html.split("id=\"pdg-no-value\"", 1)[1].split("<tbody>", 1)[1].split("</tbody>", 1)[0]
    assert rows_sec.count("<article class='pdg-row") == len(pdg["rows"])
    assert rows_sec.count("pdg-row-off") == int(pdg["off_count"])
    assert missing_tbody.count("<tr>") == len(pdg["missing"])
    assert no_val_tbody.count("<tr>") == len(pdg["no_pdg_value"])
    assert "https://github.com/modemuser/physics/blob/main/src/python/physics/tests/" in pdg_html


# ---------------------------------------------------------------- the nuclear chart turned, with its decays (18 Dec)

def _iaea_page() -> tuple[Any, dict[str, Any], str]:
    bs: Any = _load_status_builder()
    data: dict[str, Any] = bs.build_iaea_data()
    return bs, data, bs.render_iaea_html(data)


def test_iaea_chart_is_turned_by_default() -> None:
    """The status chart opens on the chart turned by 45 degrees: deuterons A/2 across, N - Z up; a toggle to the
    standard N-Z view stays. The axes' labels are site words."""
    import re
    import sys
    sys.path.insert(0, str(ROOT / "tools"))
    from site_words import sw
    _bs, data, page = _iaea_page()
    assert data["axes"]["default"] == "turned"
    for key in ("st.iaea_axis_deuterons", "st.iaea_axis_lone", "st.iaea_axis_n", "st.iaea_axis_z", "st.iaea_view_turned",
                "st.iaea_view_standard"):
        assert sw(key) in page, key
        assert sw(key) in json_dumps(data["axes"]), key
    assert re.search(r"view:\s*AXES\.default", page)


def json_dumps(x: Any) -> str:
    import json
    return json.dumps(x, ensure_ascii=False)


def test_iaea_decays_come_from_the_package_beside_the_iaea() -> None:
    """Every nucleus on the chart carries the package's mode, its Q-values of beta-minus, capture and alpha and its
    half-life (physics.observer.nuclei.decays), beside the IAEA's mode, Q and half-life (physics.data.iaea)."""
    import math
    from physics.observer.nuclei import decays as D
    _bs, data, _page = _iaea_page()
    cols = data["decay_cols"]
    assert len(data["decays"]) == len(data["points"])
    for p, row in zip(data["points"], data["decays"]):
        z, n = int(p[0]), int(p[1])
        r = dict(zip(cols, row))
        assert r["mode"] == D.predicted_mode(z, n), (z, n)
        q = D.q_values(z, n)
        for m in ("B-", "EC", "A"):
            assert (r["q_" + m] is None and math.isnan(q[m])) or abs(r["q_" + m] - round(q[m], 3)) < 1e-9, (z, n, m)
        assert r["obs_mode"] == D.observed_mode(z, n)
        t = D.half_life(z, n)
        assert (r["t_pred"] is None and not math.isfinite(t)) or abs(r["t_pred"] - float(f"{t:.4g}")) <= 1e-9 * abs(t)
        hl = NM.half_lives().get((z, n))
        assert (r["t_obs"] is None and hl is None) or abs(r["t_obs"] - float(f"{hl[0]:.4g}")) <= 1e-9 * hl[0]
        for m, table in (("B-", NM.beta_energies()), ("EC", NM.capture_energies()), ("A", NM.alpha_energies())):
            v = table.get((z, n))
            assert (r["qo_" + m] is None and v is None) or abs(r["qo_" + m] - round(v[0], 3)) < 1e-9


def test_iaea_page_prints_the_mode_count() -> None:
    """The page prints, and the data carries, how many measured nuclei the package sends the measured way, and the
    beta direction's count (whatever the package gives; the old scene claimed 1838 of 1863 for beta)."""
    from physics.observer.nuclei import decays as D
    _bs, data, page = _iaea_page()
    c = D.mode_counts()
    assert data["mode_match"] == {k: c[k] for k in ("matched", "compared", "beta_matched", "beta_compared")}
    assert f"{c['matched']} of {c['compared']}" in page
    assert f"{c['beta_matched']} of {c['beta_compared']}" in page
    print(f"  modes {c['matched']}/{c['compared']}, beta {c['beta_matched']}/{c['beta_compared']}")


def test_iaea_half_lives_name_their_borrowed_laws() -> None:
    """Half-lives are shown as the package's Q through borrowed textbook laws, and the caption names each law and the
    count of borrowed numbers; no fitted half-life line (the old scene's three numbers) is on the page."""
    from physics import config
    from physics.observer.nuclei import decays as D
    _bs, data, page = _iaea_page()
    assert data["half_life_laws"] == [config.setting(s).meaning for s in D.HALF_LIFE_SETTINGS]
    assert f"{len(D.borrowed_numbers())} borrowed number" in page
    for s in D.HALF_LIFE_SETTINGS:
        assert config.setting(s).meaning.split(":")[0] in page, s
    assert "hl_a" not in page and "fit (three numbers)" not in page
    for kind in ("alpha", "beta"):
        s = data["half_life_scores"][kind]
        assert s == {k: (round(v, 3) if isinstance(v, float) else v) for k, v in D.half_life_scores()[kind].items()}


def test_iaea_script_types_no_numbers() -> None:
    """Every number the chart shows comes from the data: the page's own script, with the data it is handed taken out,
    holds no number but small layout integers (0 to 9) and halves."""
    import re
    _bs, _data, page = _iaea_page()
    script = page.split("<script>\n(function () {", 1)[1].split("</script>", 1)[0]
    script = re.sub(r"var (PTS|DEC|AXES|VIEW|WORDS) = .*?;\n", "", script)
    script = re.sub(r"'[^'\n]*'|\"[^\"\n]*\"", "''", script)
    nums = re.findall(r"(?<![\w.$])(\d+(?:\.\d+)?)(?![\w])", script)
    bad = sorted({x for x in nums if not (x.isdigit() and int(x) < 10) and x != "0.5"})
    assert bad == [], bad


if __name__ == "__main__":
    for name in sorted(n for n in globals() if n.startswith("test_")):
        globals()[name]()
        print(f"ok  {name}")
