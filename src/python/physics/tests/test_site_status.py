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
    import math
    from physics import config
    from physics.modem.projection import lens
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
    assert abs(float(HF.first_ionization(1)) - codata.value("Rydberg constant times hc in eV")[0]) < 1e-6
    alpha = float(config.get("alpha_em"))
    lim = AM.limit("H I").x
    b1_meas = lim - AM.level("H I", "1s", "1/2").x
    b1_lens = lens.seen_binding(1.0, math.atanh(lens.level_speed(1, 0.5, alpha)))
    cfg_by_n = {1: "1s", 2: "2p", 3: "3p", 4: "4p", 5: "5p", 6: "6p"}
    for row in nist["hydrogen_shells"]:
        n = int(row["n"])
        cfg = cfg_by_n[n]
        assert row["config"] == cfg and row["J"] == "1/2"
        expected_meas = (lim - AM.level("H I", cfg, "1/2").x) / b1_meas
        expected_pkg = lens.seen_binding(1.0, math.atanh(lens.level_speed(n, 0.5, alpha))) / b1_lens
        assert abs(float(row["ratio_to_B1"]) - expected_meas) < 1e-12
        assert abs(float(row["package_ratio"]) - expected_pkg) < 1e-12


def test_pdg_and_open_problems_match_registry() -> None:
    import json
    import re
    bs: Any = _load_status_builder()
    pdg_disk = cast(dict[str, Any], json.loads((ROOT / "sheets" / "pdg.json").read_text(encoding="utf-8")))
    pdg: dict[str, Any] = bs.build_pdg_data(str(ROOT))
    assert pdg == pdg_disk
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
    allowed = {"hollow", "undecided", "not_evaded", "broken"}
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
    assert len(hist) >= 2 and hist[0]["version"] == "v0.1"
    assert not any("(seed)" in str(e.get("version", "")) for e in hist)
    assert abs(float(hist[0]["charts"]["iaea"]["coverage"]) - 1.0) < 1e-12
    assert float(hist[0]["charts"]["nist"]["coverage"]) == 0.0
    assert hist[0]["registry"]["records_total"] > 0
    assert hist[-1]["version"] == "current"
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
