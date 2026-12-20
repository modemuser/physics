"""Guessing the universal mass law, and the Higgs from it (run 2583; physics.observer.particles.mass_law_guesses).

Guessing mode: every candidate is a guide, every family of candidates is counted with its chance. The tests state
what each family gives; a target the package does not reach is a test that states it, marked an expected failure
(rule 14)."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.data import codata
from physics.data import pdg as PM
from physics.machine.tick import DAY
from physics.math import alphabet
from physics.modem.translation import unification
from physics.observer.particles import composites as C
from physics.observer.particles import mass_law_guesses as G
from physics.observer.particles import quark_angle as QA
from physics.tests.targets import expected_failure, run_module


def test_scale_and_package_bosons() -> None:
    """v from Fermi's constant; the package's W and Z from v with alpha_W = 1/day and the hinge's angle."""
    v = G.vev()
    assert 246 < v < 247
    w, z = G.package_w(), G.package_z()
    assert math.isclose(w, v * math.sqrt(alphabet.half_turn() / DAY), rel_tol=1e-12)
    assert math.isclose(G.cos_hinge(), 7 / 8, rel_tol=1e-12)
    assert abs(w / z - G.cos_hinge()) < 1e-12


# ------------------------------------------------------------------------------------------------ 1. the Higgs

def test_higgs_shaped_pairs_census() -> None:
    """Two Higgs-shaped roots (neutral L, neutral Lbar) fused: two of one hand with <a, b> = 1 give (30, 18), with
    <a, b> = 0 give (24, 12); a root with its opposite the zero vector; free parts always (18, 12)."""
    c = G.higgs_pair_census()
    assert {k[3] for k in c} == {(30, 18), (24, 12), (12, 12), (6, 6), (0, 0)}
    assert {k[4] for k in c} == {(18, 12)}
    assert G.higgs_pair() == (30, 18)
    assert G.higgs_pair_kinds() == {("L", "L", 1, 60), ("Lbar", "Lbar", 1, 60)}


def test_the_higgs_pair_sits_at_the_hinges_u() -> None:
    """The Higgs pair (30, 18): E = 48, D = 12, u = 1/4, the hinge's u; its side product sigma_e sigma_o = 15/64 is
    the hinge's sin^2 theta_W = alpha omega; m^2 = 2160 = (12/5) 30^2, so m_H/m_W = sqrt(12/5) = 2 sqrt(3/5)."""
    E, D = C.energy_momentum(G.higgs_pair())
    assert (E, D) == (48, 12)
    assert QA.side_product(Fraction(D, E)) == unification.hinge_weak_angle() == Fraction(15, 64)
    assert C.mass_squared(G.higgs_pair()) * 5 == 12 * 30 ** 2
    h = G.higgs_from_pair()
    assert abs(h["ratio_squared"] - 12 / 5) < 1e-12


def _higgs_pair_today() -> str:
    h = G.higgs_from_pair()
    return "; ".join(f"with the {w} {h[w]:.2f} GeV, {100 * h[w + ' rel']:+.2f} per cent ({h[w + ' pull']:+.1f} Higgs errors)"
                     for w in ("measured W", "package W"))


@expected_failure(_higgs_pair_today)
def test_target_the_higgs_pair_gives_the_measured_higgs_mass() -> None:
    """Target (PDG, data.pdg): m_H = sqrt(12/5) m_W, the Higgs pair over the W root, gives the measured Higgs
    mass within its error, with the measured W or the package's W (alpha_W = 1/30)."""
    h = G.higgs_from_pair()
    assert any(abs(h[w + " pull"]) <= 1 for w in ("measured W", "package W"))


def test_the_four_higgs_families() -> None:
    """The census of the four families, each candidate scored within one per cent of the measured value. Roots: 5
    candidates, one hit (the pair, -0.51 per cent), chance 6.3 per cent. Radial m_H^2 = 2 lambda v^2: 30 candidates.
    Sums: 4 candidates, hits the bosons' v^2/2 with the package's W and Z (+0.044 per cent) and with the measured
    (-0.38 per cent). Ratios: m_H/m_t is hit by the pair (24, 12). That a radial law, and a ratio to the Z, gives the
    measured Higgs mass are the targets below."""
    t = G.higgs_table()
    assert t["roots"]["count"] == 5 and t["roots"]["hits"] == ["whole (30, 18)"]
    assert 0.06 < t["roots"]["chance"] < 0.065
    assert t["radial"]["count"] == 30
    assert t["sums"]["hits"] == ["bosons, measured W and Z", "bosons: W^2 + Z^2 + H^2 = v^2/2"]
    assert 0.0004 < t["sums"]["rel"]["bosons: W^2 + Z^2 + H^2 = v^2/2"] < 0.0005
    assert t["ratios m_H/m_t"]["hits"] == ["whole (24, 12)"]


def _family_today(family: str) -> str:
    f = G.higgs_table()[family]
    return (f"{f['count']} candidates, none within one per cent; the nearest, {f['best']}, at "
            f"{100 * f['best_rel']:+.2f} per cent (chance of a hit {100 * f['chance']:.0f} per cent)")


@expected_failure(lambda: _family_today("radial"))
def test_target_a_radial_law_gives_the_measured_higgs_mass() -> None:
    """Target (PDG, data.pdg): m_H^2 = 2 lambda v^2 with lambda one of the package's 30 radial candidates
    gives the measured Higgs mass within one per cent.
    tolerance: 1% (ONE_PER_CENT = 1/100 in mass_law_guesses, pre-registered tree-level comparison window before electroweak radiative corrections; PDG Higgs mass error is 0.089%)."""
    assert G.higgs_table()["radial"]["hits"]


@expected_failure(lambda: _family_today("ratios m_H/m_Z"))
def test_target_a_pair_ratio_gives_the_measured_higgs_over_z() -> None:
    """Target (PDG, data.pdg): one of the five root candidates over the package's Z (the W root over the
    package's cos theta_W) gives the measured m_H/m_Z within one per cent.
    tolerance: 1% (ONE_PER_CENT = 1/100 in mass_law_guesses, pre-registered tree-level comparison window before electroweak radiative corrections; PDG m_H/m_Z error is 0.089%)."""
    assert G.higgs_table()["ratios m_H/m_Z"]["hits"]


def test_the_bosons_half_is_no_root_count() -> None:
    """The sum rule's half for the bosons is not a share of the roots: the gauge kinds hold 1/12 of the 240, the
    neutral Higgs-shaped 1/12, the doublets 1/6."""
    s = G.boson_share_of_roots()
    assert s["gauge"] == Fraction(1, 12) and s["neutral Higgs-shaped"] == Fraction(1, 12)
    assert s["doublets L, Lbar"] == Fraction(1, 6)
    assert Fraction(1, 2) not in s.values()


def test_measured_lambda() -> None:
    """The Standard Model's Higgs quartic coupling lambda = m_H^2 / (2 v^2) = G_F m_H^2 / sqrt2 from PDG's Higgs mass
    and CODATA's Fermi constant."""
    m_h = PM.mass(G.SINGLES["H"]).value / G.GEV
    g_f = codata.value("Fermi coupling constant")[0]
    want = g_f * m_h ** 2 / math.sqrt(2)
    assert 0.129 < G.measured_lambda() < 0.1292
    assert math.isclose(G.measured_lambda(), want, rel_tol=1e-12)


# ------------------------------------------------------------------------------------------------ 2. one law for all

def test_the_uniform_forms() -> None:
    """Twelve forms m = M g h (a fact of the package; that one gives the measured masses is the target below). The best
    law-like form leaving nothing massless is g = 2 sqrt(E_e E_o), h at delta = sigma_e sigma_o; |D| makes the W and Z
    massless under every rule for h."""
    forms = G.all_forms()
    assert len(forms) == 12
    assert G.best_form() == ("mass", "tick")
    assert all(forms["D", r]["massless"] == ["W", "Z"] for r in G.H_RULES)
    assert all(not forms[g, r]["massless"] for g, r in forms if g != "D")


def _uniform_forms_today() -> str:
    forms = G.all_forms()
    rms = sorted(f["rms"] for f in forms.values())
    best = forms[G.best_form()]
    worst = max(abs(x) for x in best["residuals"].values())
    res = G.uniform_form("mass", "measured")["residuals"]
    sectors = ", ".join(f"{name} {res[G.FAMILY[name][0]]:+.2f}" for name in ("leptons", "up", "down"))
    bosons = ", ".join(f"{k} {res[k]:+.2f}" for k in ("W", "Z", "H"))
    return (f"every rms of log10(m/m_measured) between {rms[0]:.2f} and {rms[-1]:.2f} decades; the best law-like form "
            f"{G.best_form()} {best['rms']:.2f}, its worst particle {worst:.2f} decades from the PDG's mass; with the "
            f"measured (delta, r) a sector the residual is one number a sector ({sectors}; {bosons} decades): g on "
            f"the sides does not carry the sector scales")


@expected_failure(_uniform_forms_today)
def test_target_a_uniform_form_gives_the_measured_masses() -> None:
    """Target (PDG, data.pdg): a law-like form m = M g h leaving nothing massless gives every measured mass of
    the table to one per cent.
    tolerance: log10(1.01) (1% pre-registered tree-level comparison window in mass_law_guesses before radiative/running corrections; PDG mass errors range from 3.1e-10 for e to 3.2% for u)."""
    forms = G.all_forms()
    assert any(not f["massless"] and all(abs(x) <= math.log10(1.01) for x in f["residuals"].values())
               for f in forms.values())


def test_with_the_measured_angles_the_residual_is_one_number_a_sector() -> None:
    """With the measured (delta, r) a sector (h exact inside each sector), log10(m/m_measured) is one number on each
    family sector: the leptons, the up quarks, the down quarks. Where those numbers lie is the reason of
    test_target_a_uniform_form_gives_the_measured_masses above (the form ('mass', 'measured') is one of its twelve)."""
    res = G.uniform_form("mass", "measured")["residuals"]
    for sector in ("leptons", "up", "down"):
        vals = [res[k] for k in G.FAMILY[sector]]
        assert max(vals) - min(vals) < 10 ** -9, (sector, vals)


# ------------------------------------------------------------------------------------------------ 3. predictions

def test_neutrino_prediction() -> None:
    """The ring|L(0) Dirac pair fused: (21, 18), u = 1/13, delta = 42/169. On the best form the ratio of the splittings
    (m2^2 - m1^2)/(m3^2 - m1^2) is 0.0046; scaled to the measured Delta m^2_31 the masses are 1.6e-6, 0.0034,
    0.050 eV, sum 0.054 eV (facts of the package; the measured splittings and the beta-decay limit are the target
    below)."""
    n = G.neutrino_prediction()
    assert n["sides"] == (21, 18) and n["u"] == Fraction(1, 13)
    assert QA.side_product(n["u"]) == Fraction(42, 169)
    assert 0.0045 < n["split_ratio"] < 0.0046
    assert 0.053 < n["sum_from_dm31_eV"] < 0.054


def _measured_split_ratio() -> tuple[float, float]:
    """Delta m^2_21 / Delta m^2_31 (normal ordering) from data.pdg, with its error"""
    pm = PM.pmns("normal")
    a, b = pm["dm2_21"], pm["dm2_32"]
    d31 = a.value + abs(b.value)
    ea, eb = max(a.error_positive, a.error_negative), max(b.error_positive, b.error_negative)
    r = a.value / d31
    return r, r * math.hypot(ea / a.value, math.hypot(ea, eb) / d31)


def _neutrino_today() -> str:
    n = G.neutrino_prediction()
    r, e = _measured_split_ratio()
    lo, hi = min(n["dirac_masses_eV"]), max(n["dirac_masses_eV"])
    return (f"on the best form the Dirac masses are {lo:.3g} to {hi:.3g} eV against the beta-decay limit "
            f"{PM.value('S066MAE').value} eV; the ratio of the splittings {n['split_ratio']:.4f} against the measured "
            f"{r:.4f} +- {e:.4f}")


@expected_failure(_neutrino_today)
def test_target_the_neutrinos_dirac_pair_gives_the_measured_masses() -> None:
    """Target (PDG, data.pdg: the splittings in normal ordering and the beta-decay limit on the electron
    antineutrino's mass): the neutrinos' fused Dirac pair on the best form gives masses below the limit and the ratio of
    the splittings within its error."""
    n = G.neutrino_prediction()
    r, e = _measured_split_ratio()
    assert max(n["dirac_masses_eV"]) < PM.value("S066MAE").value and abs(n["split_ratio"] - r) <= e


def test_x_prediction() -> None:
    """The X root (10, 5): on the W, 37.9 GeV; on the best form 2.2 GeV; both far below the package's own meetings
    (alpha_1 = alpha_2 near 6e12 GeV, alpha_2 = alpha_3 near 1.6e16 GeV)."""
    x = G.x_prediction()
    assert x["sides"] == (10, 5)
    assert 37.8 < x["on_W_GeV"] < 38 and 2.1 < x["form_GeV"] < 2.3
    assert x["meeting_23_GeV"] > 10 ** 16 and x["meeting_12_GeV"] > 10 ** 12


def test_count() -> None:
    """Candidate counts returned by G.count(): matches higgs_table() and candidate lengths (4 sum rules, 5 ratios each
    to W, Z, t; roots, radial and uniform forms counts checked in test_the_four_higgs_families and test_the_uniform_forms)."""
    c = G.count()
    assert c == {"roots": 5, "radial": 30, "sums": 4, "ratios m_H/m_W": 5, "ratios m_H/m_Z": 5,
                 "ratios m_H/m_t": 5, "uniform forms": 12}
    t = G.higgs_table()
    assert c == {k: v["count"] for k, v in t.items()} | {"uniform forms": len(G.all_forms())}
    assert c["sums"] == len(G.sum_rule_candidates()) == 4
    assert c["ratios m_H/m_W"] == c["ratios m_H/m_Z"] == c["ratios m_H/m_t"] == len(G.root_candidates()) == 5
    assert c["roots"] == len(G.root_candidates())
    assert c["radial"] == len(G.radial_candidates())


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
