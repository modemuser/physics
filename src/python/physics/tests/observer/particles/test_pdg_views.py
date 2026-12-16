"""The one list of comparisons with the Particle Data Group (physics.observer.particles.pdg_views, run 2566): every row's
prediction is the package's own output, every measured value is read from data.pdg, every row names the
tests that assert through it, and sheets/pdg.json is in step with the list.

Run directly: python -m physics.tests.observer.particles.test_pdg_views
"""
from __future__ import annotations

import importlib
import json
import math
import sys

from physics.math import alphabet
from physics.observer import si
from physics.data import codata
from physics.modem import projection
from physics.modem.translation import unification
from physics.observer.particles import hadrons, kinematics, koide_table, pdg_views as V
from physics.data import pdg as PM
from physics.observer import quantum
from physics.tests.targets import expected_failure, run_module

TARGET_ROWS = ("sin2_theta_eff", "up_electron_bare", "down_electron_bare", "top_electron_bare",
               "neutron_proton_bare", "neutron_proton_step", "proton_electron_bare", "proton_lifetime_x12")


def test_every_row_holds_its_tolerance_or_is_off_on_purpose() -> None:
    """A row passes its tolerance (n sigma, a relative bound, a limit), or it is a target row: listed here, declared a
    target in the list with its reason, its number shown. Whether a target row meets the PDG is the expected failure
    below, not asserted here."""
    for r in V.rows():
        if r.key in TARGET_ROWS:
            assert r.off and r.off_reason and r.tolerance.startswith("a target"), r
        else:
            assert not r.off and r.within, r
    assert {r.key for r in V.rows() if r.off} == set(TARGET_ROWS)


def _target_rows_today() -> str:
    def today(r: V.Row) -> str:
        if r.is_limit:
            return f"{r.key} {r.miss:.1f} orders below the PDG's limit"
        return f"{r.key} {100 * r.rel_err:+.3g} per cent" + (f" ({r.pull:+.3g} sigma)" if r.pull is not None else "")
    return "; ".join(today(V.row(k)) for k in TARGET_ROWS)


@expected_failure(_target_rows_today)
def test_target_every_target_row_is_the_pdgs() -> None:
    """Target (PDG): every target row of the list, the bare seesaw's quark to electron ratios, the nucleons' splitting
    and the proton's mass, the hinge's weak angle at the Z and the proton's lifetime, is the PDG's within its error, or
    above its lower limit."""
    assert all(V.row(k).within for k in TARGET_ROWS), [k for k in TARGET_ROWS if not V.row(k).within]


def test_the_keys_are_one_each_and_row_finds_them() -> None:
    keys = [r.key for r in V.rows()]
    assert len(keys) == len(set(keys))
    for k in keys:
        assert V.row(k).key == k


def test_each_prediction_is_the_package_functions_output() -> None:
    """The predicted side is the package's own function, called, not typed."""
    m_e, m_mu = PM.mass("S003").value, PM.mass("S004").value
    assert V.row("koide_tau").predicted == quantum.koide_tau_from(m_e, m_mu)
    delta = float(koide_table.phase("leptons"))             # the side product sigma_e sigma_o of the leptons' pair
    r = sorted(x * x for x in projection.koide_sqrt_masses(delta))
    assert V.row("muon_electron_ratio").predicted == r[1] / r[0]
    assert V.row("tau_muon_ratio").predicted == r[2] / r[1]
    assert V.row("sin2_theta_eff").exact == str(unification.hinge_weak_angle())
    assert V.row("w_z_mass_ratio").predicted == math.sqrt(1 - unification.hinge_weak_angle())
    assert V.row("top_charge").exact == str(hadrons.quark("u", 0).charge)
    gaps = kinematics.pdg_matter_ratio_gaps()
    for key, g in (("up_electron_bare", "u/e"), ("down_electron_bare", "d/e"), ("top_electron_bare", "Q/e")):
        assert V.row(key).predicted == gaps[g][0]
    g_f = codata.value("Fermi coupling constant")[0]
    m_w = math.sqrt(alphabet.half_turn() * float(projection.weak_coupling()) / (math.sqrt(2) * g_f))
    assert V.row("w_mass_from_fermi").predicted == m_w
    assert V.row("z_mass_from_fermi").predicted == m_w / math.sqrt(1 - unification.hinge_weak_angle())


def test_the_neutron_step_is_the_machines_down_up_step_less_the_light() -> None:
    """m_n - m_p = (m_d - m_u) - alpha hbar c/(3 sqrt2 u): the down-up step of the standing doublets at ring mode 0 (the
    electron's mass, m_u = 0), the light from the quark roots, u = 3 sqrt5 hbar/(m_N c) the raster's unit
    (tick_laws.walk_scale); one quark changes (CRY-NEW-171). A target row: its agreement with the PDG is the expected
    failure test_target_every_target_row_is_the_pdgs."""
    from physics.observer.nuclei import few_body
    from physics.observer.particles import masses as M
    dbl, tabs = M.standing_doublets(), M.mass_tables()
    Dd, Du = M.standing_day(dbl["H_d"]), M.standing_day(dbl["H_u"])
    at0 = lambda D, key: max((m.m for m in M.masses_by_mode(D, *tabs[key]) if m.k_left == 0 and m.k_right == 0),
                             default=0)
    step = (at0(Dd, "d|Qd") - at0(Du, "u|Qu")) / at0(Dd, "e|L")
    assert abs(step - 1) < 1e-9                                   # the down-up step is one electron mass
    m_n = few_body.nucleon_rest_energy()
    _, u_over_compton = few_body.walk_scale(m_n)
    light_unit = codata.value("fine-structure constant")[0] * m_n / u_over_compton
    r = V.row("neutron_proton_step")
    assert abs(r.predicted - hadrons.neutron_proton_step(step * PM.mass("S003").value, light_unit)) < 1e-12
    assert r.measured == PM.mass("S017").value - PM.mass("S016").value
    assert r.off and "S017M" in r.covers


def test_each_measured_value_is_read_from_data_pdg() -> None:
    """Every PDG id of every row is in the table; the single-id rows carry the table's value (masses in MeV, the W's in
    GeV as its row says), the ratios the ratio of the table's values."""
    for r in V.rows():
        assert r.pdg and all(PM.value(i).pdgid == i for i in r.pdg), r.key     # KeyError for an id not in the table
    assert V.row("koide_tau").measured == PM.mass("S035").value
    assert V.row("sin2_theta_eff").measured == PM.value("S044SEF").value
    assert V.row("w_z_mass_ratio").measured == PM.value("S043MR").value
    assert V.row("top_charge").measured == PM.value("Q007TQ").value
    assert V.row("w_mass_from_fermi").measured == si.convert(PM.mass("S043").value, "MeV", "GeV")
    assert V.row("muon_electron_ratio").measured == PM.mass("S004").value / PM.mass("S003").value
    assert V.row("proton_lifetime_x12").measured == PM.value("S016T").value and V.row("proton_lifetime_x12").is_limit
    assert V.row("z_mass_from_fermi").measured == si.convert(PM.mass("S044").value, "MeV", "GeV")


def test_each_row_names_existing_tests() -> None:
    """'path/test_file.py::test_name' resolves to a callable test in physics.tests."""
    for r in V.rows():
        assert r.tests, r.key
        for t in r.tests:
            path, fn = t.split("::")
            mod = importlib.import_module("physics.tests." + path[:-len(".py")].replace("/", "."))
            assert callable(getattr(mod, fn)), t


def test_status_is_the_label_of_the_pull_and_the_relative_error() -> None:
    """A fact of the list's labels: within error is |pull| <= 1; within 1% is |rel| <= 1/100 where the pull is above
    one; a lower limit is within it when the prediction is above it; the fourth label is "off". Checked on the label
    rule with numbers of its own, and on every row: its pull and relative error are its prediction's and its measured
    value's, and its status is the rule's for them. Which rows reach the PDG is stated as targets below."""
    rule = V._status
    assert rule(2.0, 1.0, None, None, True) == "within limit"
    assert rule(0.5, 1.0, None, None, True) == "off"
    assert rule(1.0, 1.0, 0.5, 0.0, False) == "within error"
    assert rule(1.005, 1.0, 5.0, 0.005, False) == "within 1%"
    assert rule(1.5, 1.0, 5.0, 0.5, False) == "off"
    assert rule(1.005, 1.0, None, 0.005, False) == "within 1%"
    for r in V.rows():
        if r.is_limit:
            assert r.pull is None and r.rel_err is None
        else:
            assert r.rel_err is not None and r.rel_err == (r.predicted - r.measured) / r.measured
            if r.error:
                assert r.pull == (r.predicted - r.measured) / r.error
        assert r.status == rule(r.predicted, r.measured, r.pull, r.rel_err, r.is_limit), r.key


ONE_PER_CENT_ROWS = ("muon_electron_ratio", "w_z_mass_ratio", "w_mass_from_fermi", "z_mass_from_fermi")


def _one_per_cent_rows_today() -> str:
    return "; ".join(f"{k} {V.row(k).pull:+.3g} sigma" for k in ONE_PER_CENT_ROWS)


@expected_failure(lambda: "within 1 per cent, not within the PDG's error: " + _one_per_cent_rows_today())
def test_target_every_row_within_one_per_cent_is_within_the_pdgs_error() -> None:
    """Target (PDG): the rows that pass their tolerance within one per cent, the muon to electron mass ratio, the W to Z
    mass ratio and the W and Z masses from Fermi's constant, are the PDG's values within the PDG's error, |pull| <= 1.
    (The target rows' agreement is the target test_target_every_target_row_is_the_pdgs above.)"""
    assert all(abs(V.row(k).pull) <= 1 for k in ONE_PER_CENT_ROWS), [k for k in ONE_PER_CENT_ROWS if abs(V.row(k).pull) > 1]


def test_the_rows_within_one_per_cent_are_compared_with_the_pdgs_error() -> None:
    """A fact of the list: the four rows of the target above are rows of it, each with a measured error, so its pull is
    read; they and the target rows are all the rows outside the PDG's error."""
    for k in ONE_PER_CENT_ROWS:
        r = V.row(k)
        assert r.error and r.pull is not None and not r.off, k
    outside = {r.key for r in V.rows() if r.is_limit and not r.within or not r.is_limit and r.pull is not None and abs(r.pull) > 1}
    assert outside <= set(ONE_PER_CENT_ROWS) | set(TARGET_ROWS), outside - set(ONE_PER_CENT_ROWS) - set(TARGET_ROWS)


def test_coverage_is_counted_on_the_headline_list() -> None:
    """The headline PDG quantities are ids of the table; covered means a row predicts it; the rest are listed missing."""
    assert all(PM.value(pid).pdgid == pid for pid in V.HEADLINE)
    c = V.coverage()
    covered = {pid for r in V.rows() for pid in r.covers}
    assert covered <= set(V.HEADLINE)
    assert c["covered_count"] == len(covered) and c["measured_count"] == len(V.HEADLINE)
    assert c["coverage"] == len(covered) / len(V.HEADLINE)
    good = {pid for r in V.rows() if not r.off for pid in r.covers}
    assert c["covered_not_off_count"] == len(good)
    assert {m["pdgid"] for m in c["missing"]} == set(V.HEADLINE) - covered
    for pid in ("Q003M", "Q004M", "Q005M", "S126M", "S067P12"):
        assert pid in {m["pdgid"] for m in c["missing"]}
    assert "S044M" in covered and not V.row("z_mass_from_fermi").off
    assert "S016M" in V.row("proton_electron_bare").covers         # m_p's one row since 6 pi^5 was taken off


def test_what_stays_missing_says_why() -> None:
    """Every headline quantity without a row carries its own reason (run 2568), never the placeholder; the reasons land
    in sheets/pdg.json as 'missing_reason'."""
    c = V.coverage()
    assert {m["pdgid"] for m in c["missing"]} == {"S003M", "Q003M", "Q004M", "Q005M", "S126M", "S008M", "S009M",
                                                  "S067P12", "S067P23", "S067P13"}
    for m in c["missing"]:
        assert m["missing_reason"] == V.MISSING_REASON[m["pdgid"]] and m["missing_reason"], m
    assert set(V.MISSING_REASON) == {m["pdgid"] for m in c["missing"]}
    assert [m["missing_reason"] for m in V.to_json()["missing"]] == [m["missing_reason"] for m in c["missing"]]


def test_the_predictions_with_no_pdg_value_are_listed_apart() -> None:
    """Couplings the package predicts but the PDG table has no row for (alpha_s(M_Z), alpha(M_Z)): kept apart, not
    compared; each has its predicted value from the package."""
    names = {x["key"] for x in V.no_pdg_value()}
    assert {"alpha_s_hinge", "alpha_em_hinge"} <= names
    assert next(x for x in V.no_pdg_value() if x["key"] == "alpha_s_hinge")["exact"] == str(projection.strong_coupling())


def test_the_json_is_in_step_with_the_rows() -> None:
    """sheets/pdg.json is what to_json() gives now (rerun `python -m physics.observer.particles.pdg_views` when a row moves),
    shaped like the NIST status data: chart, title, measured_count, covered_count, coverage, median_rel_err, rows."""
    with open(V.JSON_PATH, encoding="utf-8") as f:
        on_disk = json.load(f)
    now = V.to_json()
    assert on_disk == json.loads(json.dumps(now))
    assert now["chart"] == "pdg"
    for k in ("title", "measured_count", "covered_count", "coverage", "median_rel_err", "rows", "missing"):
        assert k in now, k
    assert [r["key"] for r in now["rows"]] == [r.key for r in V.rows()]
    assert now["within_error_count"] + now["within_1pct_count"] + now["off_count"] + now["within_limit_count"] \
        == len(now["rows"])


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
