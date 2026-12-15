"""Guessing the universal mass law, and the Higgs from it (run 2583; physics.particles.mass_law_guesses).

Guessing mode: every candidate is a guide, every family of candidates is counted with its chance. The tests state
what each family gives; a target the package does not reach is a test that states it, marked an expected failure
(rule 14)."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.modem import unification
from physics.particles import composites as C
from physics.particles import mass_law_guesses as G
from physics.particles import quark_angle as QA
from physics.tests.targets import expected_failure, run_module


def test_scale_and_package_bosons() -> None:
    """v from Fermi's constant; the package's W and Z from v with alpha_W = 1/day and the hinge's angle."""
    v = G.vev()
    assert 246 < v < 247
    w, z = G.package_w(), G.package_z()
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


def test_higgs_from_the_pair_against_measured() -> None:
    """m_H = sqrt(12/5) m_W: with the measured W 124.50 GeV, -0.51 per cent (-5.7 Higgs errors); with the package's
    W (alpha_W = 1/30) 123.44 GeV, -1.35 per cent. A guide: within the one per cent window only on the measured W."""
    h = G.higgs_from_pair()
    assert -0.0052 < h["measured W rel"] < -0.0050 and -5.8 < h["measured W pull"] < -5.6
    assert -0.0137 < h["package W rel"] < -0.0134


def test_the_four_higgs_families() -> None:
    """Roots: 5 candidates, one hit (the pair, -0.51 per cent), chance 6.3 per cent. Radial m_H^2 = 2 lambda v^2:
    30 candidates, no hit, best lambda = (1/4)/2 = 1/8 (-1.6 per cent), chance 17 per cent. Sums: 4 candidates,
    hits the bosons' v^2/2 with the package's W and Z (+0.044 per cent) and with the measured (-0.38 per cent).
    Ratios: m_H/m_Z no hit (best the pair, -1.2 per cent); m_H/m_t hit by a different pair (24, 12) against the top's
    fused Dirac pair (+0.18 per cent), while the W's pair (30, 18) is +37 per cent there."""
    t = G.higgs_table()
    assert t["roots"]["count"] == 5 and t["roots"]["hits"] == ["whole (30, 18)"]
    assert 0.06 < t["roots"]["chance"] < 0.065
    assert t["radial"]["count"] == 30 and t["radial"]["hits"] == []
    assert t["radial"]["best"] == "lambda = 1/2 sigma_e sigma_o(0)" and -0.017 < t["radial"]["best_rel"] < -0.016
    assert t["sums"]["hits"] == ["bosons, measured W and Z", "bosons: W^2 + Z^2 + H^2 = v^2/2"]
    assert 0.0004 < t["sums"]["rel"]["bosons: W^2 + Z^2 + H^2 = v^2/2"] < 0.0005
    assert t["ratios m_H/m_Z"]["hits"] == [] and -0.013 < t["ratios m_H/m_Z"]["best_rel"] < -0.012
    assert t["ratios m_H/m_t"]["hits"] == ["whole (24, 12)"]
    assert 0.37 < t["ratios m_H/m_t"]["rel"]["whole (30, 18)"] < 0.38


def test_the_bosons_half_is_no_root_count() -> None:
    """The sum rule's half for the bosons is not a share of the roots: the gauge kinds hold 1/12 of the 240, the
    neutral Higgs-shaped 1/12, the doublets 1/6."""
    s = G.boson_share_of_roots()
    assert s["gauge"] == Fraction(1, 12) and s["neutral Higgs-shaped"] == Fraction(1, 12)
    assert s["doublets L, Lbar"] == Fraction(1, 6)
    assert Fraction(1, 2) not in s.values()


def test_measured_lambda() -> None:
    assert 0.129 < G.measured_lambda() < 0.1292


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
    return (f"every rms of log10(m/m_measured) between {rms[0]:.2f} and {rms[-1]:.2f} decades; the best law-like form "
            f"{G.best_form()} {best['rms']:.2f}, its worst particle {worst:.2f} decades off the PDG's mass")


@expected_failure(_uniform_forms_today())
def test_target_a_uniform_form_gives_the_measured_masses() -> None:
    """Target (PDG, particles.measured): a law-like form m = M g h leaving nothing massless gives every measured mass of
    the table to one per cent."""
    forms = G.all_forms()
    assert any(not f["massless"] and all(abs(x) <= math.log10(1.01) for x in f["residuals"].values())
               for f in forms.values())


def test_sector_scales_are_not_on_the_sides() -> None:
    """With the measured (delta, r) a sector (h exact inside each sector), the residuals are one number a sector:
    leptons +0.80, up -0.78, down +0.90, the bosons -1.23 decades: g on the sides does not carry the sector scales."""
    res = G.uniform_form("mass", "measured")["residuals"]
    for ids, lo, hi in ((G.FAMILY["leptons"], 0.79, 0.81), (G.FAMILY["up"], -0.79, -0.77),
                        (G.FAMILY["down"], 0.89, 0.91), (("W", "Z", "H"), -1.24, -1.22)):
        assert all(lo < res[k] < hi for k in ids), ids


# ------------------------------------------------------------------------------------------------ 3. predictions

def test_neutrino_prediction() -> None:
    """The ring|L(0) Dirac pair fused: (21, 18), u = 1/13, delta = 42/169. On the best form the Dirac masses are
    0.54 MeV to 17 GeV: broken by the beta-decay limit (0.45 eV). The ratio of the splittings 0.0046 against the
    measured 0.030: broken. Scaled to the measured Delta m^2_31: 1.6e-6, 0.0034, 0.050 eV, sum 0.054 eV."""
    n = G.neutrino_prediction()
    assert n["sides"] == (21, 18) and n["u"] == Fraction(1, 13)
    assert QA.side_product(n["u"]) == Fraction(42, 169)
    assert min(n["dirac_masses_eV"]) > 10 ** 5 * n["beta_limit_eV"]
    assert 0.0045 < n["split_ratio"] < 0.0046 and 0.029 < n["split_ratio_measured"] < 0.031
    assert 0.053 < n["sum_from_dm31_eV"] < 0.054


def test_x_prediction() -> None:
    """The X root (10, 5): on the W, 37.9 GeV; on the best form 2.2 GeV; both far below the package's own meetings
    (alpha_1 = alpha_2 near 6e12 GeV, alpha_2 = alpha_3 near 1.6e16 GeV)."""
    x = G.x_prediction()
    assert x["sides"] == (10, 5)
    assert 37.8 < x["on_W_GeV"] < 38 and 2.1 < x["form_GeV"] < 2.3
    assert x["meeting_23_GeV"] > 10 ** 16 and x["meeting_12_GeV"] > 10 ** 12


def test_count() -> None:
    assert G.count() == {"roots": 5, "radial": 30, "sums": 4, "ratios m_H/m_W": 5, "ratios m_H/m_Z": 5,
                         "ratios m_H/m_t": 5, "uniform forms": 12}


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
