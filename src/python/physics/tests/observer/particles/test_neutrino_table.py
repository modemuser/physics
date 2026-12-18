"""The neutrinos' table: Koide's table at the neutrinos' own pairs (the decisive test of run 2609's table).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that
   asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

The chapter. observer.particles.koide_table builds the charged leptons' masses as the spectrum of the three events of two round
the family cycle, T = 1 + s (u P + conj(u) P^-1), s = 1/sqrt2, u = spiral(delta/turn), with delta = sigma_e sigma_o,
the side product at the joined pairs' side |u| of the sector's Dirac table (hand_pairing's rule, fixed on the
leptons). The same table gives Koide's Q = 2/3 for every phase. The neutrinos have no singlet in quark_angle's labels (SINGLET); the package's own Dirac
table for them is masses.mass_tables()["ring|L0"]: the twenty ring roots as the right-handed rows, the ten neutral L
roots as the columns. The facts:

  F1  the neutrinos' Dirac table is ring x L(0), the ring the right-handed field;
  F2  hand_pairing's rule, applied unchanged: the joined pairs (non-zero entries of the lifted day's block), each a
      Yukawa vertex, all of one entry size (the leptons') and one fused |u|;
  F3  the phase delta_nu = sigma_e sigma_o, the side product at that |u|, in the unit config names (radians);
  F4  the table at delta_nu: Q = 2/3 exactly, the masses (1 + sqrt2 cos(delta + k turn/3))^2 as a function of delta;
  F5  the ordering the table gives at delta_nu (the PDG fits both: the package's answer);
  F6  the splitting ratio as a function of delta, and the phases at which it equals the measured ratio (one on each
      ordering's branch of the fundamental domain [0, turn/6]): facts about the function, not adopted;
  F7  Brannen's published relative (2006): the leptons' phase plus pi/12, set beside the package's phase.

The targets (data.pdg, PDG): T1 the ratio Delta m^2_21/|Delta m^2_32| for normal ordering, within two errors,
from the package's neutrino table. Planck's bound on the sum of the masses is not in data.planck (its m_nu row
is base LCDM's fixed masses, not a bound), and the table fixes no scale: that target is left out.

Run: python -m physics.tests.observer.particles.test_neutrino_table
"""
from __future__ import annotations

import sys
from fractions import Fraction

import numpy as np
import sympy as sp

from physics.math import alphabet
from physics import config
from physics.observer.particles import hand_pairing as HP
from physics.observer.particles import koide_table as K
from physics.observer.particles import masses as Ms
from physics.data import pdg as PM
from physics.data import published as PB
from physics.observer.particles import neutrino_table as N
from physics.observer.particles import quark_angle as QA
from physics.tests.targets import expected_failure, run_module
from physics.observer import dictionary

N_SIGMA = 2


def _zero(x) -> bool:
    return sp.simplify(sp.expand(sp.sympify(x))) == 0


# ---- F1: the neutrinos' Dirac table ---------------------------------------------------------------------------------

def test_the_neutrinos_dirac_table_is_ring_by_neutral_l() -> None:
    """quark_angle's SINGLET has no neutrino; masses.mass_tables names ring|L0 the neutrinos' Dirac table: rows the
    twenty ring roots (the right-handed field), columns the ten neutral L roots (the doublet's neutral member)."""
    assert "neutrinos" not in QA.SINGLET
    rows, cols = N.dirac_table()
    assert {dictionary.name(p) for p in rows} == {N.singlet_name()} == {"ring"}
    assert {dictionary.name(p) for p in cols} == {N.doublet_name()} == {QA.DOUBLET["leptons"]}
    assert all(p.charge == 0 for p in cols)
    assert (len(rows), len(cols)) == (20, 10)


# ---- F2: hand_pairing's rule on the neutrinos' table ----------------------------------------------------------------

def test_the_joined_pairs_are_yukawa_vertices_of_one_size_and_one_u() -> None:
    """The lifted day joins 60 of the 200 pairs; each is a Yukawa vertex (b - a a standing root); all have the
    leptons' entry size; all fuse to one |u| = 1/13 (the leptons' joined pairs fuse to 1/3)."""
    J = N.joined_pairs()
    assert len(J) == 60
    assert J <= N.vertex_pairs()
    assert N.entry_sizes() == HP.entry_sizes("leptons")
    assert N.rule_u() == frozenset({Fraction(1, 13)})
    assert HP.rule_u("leptons") == frozenset({Fraction(1, 3)})


def test_the_neutrinos_pairs_share_a_ring_place_the_leptons_do_not() -> None:
    """Every joined neutrino pair shares a ring place; no joined lepton pair does (hand_pairing.pair_census)."""
    assert N.joined_pairs_share_a_place() == {True}
    assert {k[1] for k, v in HP.pair_census("leptons").items() if k[3]} == {False}


# ---- F3: the phase --------------------------------------------------------------------------------------------------

def test_the_neutrinos_phase_is_the_side_product_at_their_u() -> None:
    """delta_nu = sigma_e sigma_o = (1 - u^2)/4 at the side |u| = 1/13: 42/169, read in radians (config family_phase_unit); not
    the leptons' 2/9: the shift from the leptons is 40/1521."""
    assert config.get("family_phase_unit") == "radian"
    assert N.phase() == Fraction(42, 169)
    assert N.phase() - K.phase("leptons") == Fraction(40, 1521)
    d, c = K.circulant_parts(N.table())
    assert abs(float(sp.arg(c)) - float(N.phase())) < 1e-12


# ---- F4: the table and its masses -------------------------------------------------------------------------------------

def test_the_table_is_koides_q_two_thirds() -> None:
    """The neutrinos' table is the three events of two at delta_nu: Q = 2/3 exactly, r = 1."""
    T = N.table()
    assert _zero(sp.expand_complex(K.koide_q(T)) - sp.Rational(2, 3))
    _, r, delta = N.brannen()
    assert abs(r - 1) < 1e-12 and abs(delta - float(N.phase())) < 1e-12


def test_the_masses_as_a_function_of_the_phase() -> None:
    """The table's eigenvalues are 1 + sqrt2 cos(delta + k turn/3) at every delta, so the masses (their squares, in
    the table's scale) are a function of delta alone: checked at delta_nu and on a scan of the turn."""
    assert np.allclose(N.masses(), N.masses_of_phase(float(N.phase())), atol=1e-12)
    for delta in np.linspace(0, alphabet.turn(), 25):
        c = float(K.half_share()) * alphabet.spiral(delta / alphabet.turn())
        ev = np.linalg.eigvalsh(K.circulant_numeric(1, c))
        assert np.allclose(np.sort(ev ** 2), N.masses_of_phase(delta), atol=1e-12)


# ---- F5: the ordering -----------------------------------------------------------------------------------------------

def test_the_package_gives_normal_ordering() -> None:
    """The PDG fits both orderings; the package's table at delta_nu answers: the smaller splitting is the lower pair,
    normal ordering."""
    assert N.ordering(N.masses()) == "normal"


# ---- F6: the ratio as a function of the phase ------------------------------------------------------------------------

def test_the_ratio_on_each_branch() -> None:
    """On the fundamental domain [0, turn/6] the ordering is normal below one phase and inverted above it; the ratio
    Delta m^2_21/|Delta m^2_32| rises from 0 on the normal branch and falls to 0 on the inverted one (degenerate pair
    at turn/6). Strictly monotone on each branch, so each ratio is reached at most once on each."""
    flip = N.ordering_flip()
    lo, hi = N.fundamental_domain()
    assert lo < flip < hi
    normal = np.linspace(lo, flip, 200)[1:-1]
    inverted = np.linspace(flip, hi, 200)[1:-1]
    assert all(N.ordering_of_phase(d) == "normal" for d in normal)
    assert all(N.ordering_of_phase(d) == "inverted" for d in inverted)
    assert np.all(np.diff([N.ratio_of_phase(d) for d in normal]) > 0)
    assert np.all(np.diff([N.ratio_of_phase(d) for d in inverted]) < 0)
    assert N.ratio_of_phase(lo) < 1e-12 and N.ratio_of_phase(hi) < 1e-9


def test_the_phases_that_reach_the_measured_ratio() -> None:
    """A fact about the function, not adopted: the measured ratio of each ordering (data.pdg) is reached at
    exactly one phase on that ordering's branch; the normal one lies above delta_nu."""
    for ordering in N.ORDERINGS:
        R, _ = N.measured_ratio(ordering)
        (d,) = N.phases_reaching(R, ordering)
        assert N.ordering_of_phase(d) == ordering
        assert abs(N.ratio_of_phase(d) - R) < 1e-12
    (d_normal,) = N.phases_reaching(N.measured_ratio("normal")[0], "normal")
    assert d_normal > float(N.phase())


# ---- F7: Brannen's published relative --------------------------------------------------------------------------------

def test_brannens_shift_beside_the_package() -> None:
    """Brannen (2006): the neutrinos in Koide's form with Q = 2/3 and the leptons' phase shifted by pi/12. A fact only:
    at the package's lepton phase plus pi/12 the table's ordering is normal; the package's own shift (40/1521) is not
    pi/12: it is about a tenth of it (0.1005), below a ninth."""
    b = N.brannen_phase()
    assert abs(b - float(K.phase("leptons")) - alphabet.half_turn() / 12) < 1e-15
    assert N.ordering_of_phase(b) == "normal"
    shift = float(N.phase() - K.phase("leptons"))
    assert (alphabet.half_turn() / 12) / 10 < shift < (alphabet.half_turn() / 12) / 9


# ---- the targets -----------------------------------------------------------------------------------------------------

@expected_failure("the package's neutrino table (hand_pairing's rule on ring|L0: |u| = 1/13, delta = 42/169 rad) gives "
                  "the ratio 0.00457; the measured 0.0311 needs delta near 0.481 rad on the normal branch, and nothing "
                  "in the package gives that phase")
def test_T1_the_splitting_ratio_for_normal_ordering() -> None:
    """Target (PDG, normal ordering): Delta m^2_21/|Delta m^2_32| within two errors, from the package's neutrino
    table (no phase, shift or scale put in)."""
    R, err = N.measured_ratio("normal")
    m = N.masses()
    assert N.ordering(m) == "normal"
    assert abs(N.splitting_ratio(m) - R) <= N_SIGMA * err


# ---- Route A, B, C facts and targets (run 2774) ---------------------------------------------------------------------

def test_route_a_seesaw_at_ring_scale_facts() -> None:
    """Route A (seesaw at the ring scale): exact scalar seesaw at u/v = YEAR and exhaustive 3x3 Type-I seesaw scan
    over all four family triples of {1, 2, 3, 4} and all fifteen non-empty subsets of the four ring orbits."""
    import math
    scales = N.ring_scale_scales()
    assert scales["u_over_v"] == 120
    assert scales["lightest_boson_GeV"] > 6000
    scalar = N.route_a_scalar_seesaw()
    assert scalar["M_R_u_GeV"] == scales["u_GeV"]
    assert scalar["M_R_zprime_GeV"] == scales["lightest_boson_GeV"]
    assert len(scalar["dirac_best_form"]["masses_eV"]) == 3
    assert scalar["dirac_best_form"]["sum_eV"] > 1e6
    assert scalar["weak_vev"]["sum_eV"] > 1e9
    assert scalar["m_D_needed_for_atm_at_u_eV"] > 1e6
    scan = N.route_a_matrix_scan()
    assert scan["triple_count"] == 4
    assert scan["orbit_subset_count"] == 15
    assert len(scan["entries"]) == 60
    assert scan["max_diff_hand_vs_full"] < 1e-12
    assert len(scan["normal_ratios_32"]) == 31 and len(scan["inverted_ratios_32"]) == 5
    assert {e["rank_MR"] for e in scan["entries"] if len(e["orbits"]) == 1} == {12}
    assert {e["rank_MR"] for e in scan["entries"] if len(e["orbits"]) >= 2} == {16}
    expected_k0 = (15.0 * (2.0 - math.sqrt(2.0)), 15.0 * (2.0 + math.sqrt(2.0)))
    assert len(scan["k0_unlowered_masses"]) == 2
    assert all(abs(a - b) < 1e-9 for a, b in zip(scan["k0_unlowered_masses"], expected_k0))


def test_route_b_neutral_dirac_pairs_and_shares_facts() -> None:
    """Route B (Dirac pairs from the dictionary): all neutral root pairs in E8 satisfy sigma_e sigma_o <= 1/4; the
    shares amplitude law at |u| = 1/13 and raw ring|L0 singular values, plus modem expression surprise counts."""
    census = N.neutral_dirac_pair_census()
    assert ("L0", "ring") in census and ("L0", "Lbar0") in census
    assert max(row["max_delta"] for row in census.values()) <= Fraction(1, 4)
    variants = N.route_b_dirac_variants()
    assert variants["koide_shares"]["r_squared"] == Fraction(7, 12)
    modes = variants["raw_dirac_modes"]
    assert {k for k, _ in modes} == {-2, -1, 0, 1, 2} and len(modes) == 10
    k0_masses = [m for k, m in modes if k == 0]
    assert len(k0_masses) == 2 and abs(k0_masses[0] + k0_masses[1] - 60.0) < 1e-6
    surprise = N.route_b_numbers_surprise()
    for key in ("delta_needed", "delta_needed_turns", "ratio"):
        row = surprise[key]
        assert row["hits"] > 100 and row["chance"] > 0.5, (key, row)
        assert abs(row["best_value"] - row["target"]) < 1e-2, (key, row)


def test_route_c_ring_movers_facts() -> None:
    """Route C (modem reading of a chronon that never meets): the 20 ring roots (neutrino_screen) carry m = (0, 0, 0, 0)
    on the screen, |u| = 0, g_Z = 0, day sum 0, tick eigen-angles in fifths, and one Cartan spectrum across all four orbits."""
    rc = N.route_c_ring_movers()
    assert rc["count"] == 20
    assert rc["screen_m"] == {(0, 0, 0, 0)}
    assert rc["u_values"] == {Fraction(0)}
    assert rc["g_z_values"] == {Fraction(0)}
    assert rc["day_sums"] == {0}
    assert len(rc["tick_spectrum"]) == 20
    assert all((5 * a).denominator == 1 for a in rc["tick_spectrum"])
    assert set(rc["tick_spectrum"]) == {Fraction(k, 5) for k in range(5)}
    assert len(rc["orbit_cartan_spectra"]) == 1


@expected_failure("Route A matrix seesaw -M_D^T M_R^{-1} M_D across all 4 family triples of {1,2,3,4} and all 15 "
                  "ring-orbit subsets gives 31 normal-ordering ratios (nearest: 0.03395 on (1,2,4) with orbits "
                  "(0,1,2), +3.7 sigma, and 0.02477 on (1,2,4) with orbits (1,2,3), -8.1 sigma) against PDG "
                  "0.0311 +- 0.0008; on the full 10-L0 table, k=0 stays unlowered at 15(2 -+ sqrt2)")
def test_T2_route_a_seesaw_splitting_ratio() -> None:
    """Target (PDG, normal ordering): Type-I seesaw -M_D^T M_R^{-1} M_D on a family triple and ring-orbit subset gives
    Delta m^2_21/|Delta m^2_32| within two errors."""
    R, err = N.measured_ratio("normal")
    scan = N.route_a_matrix_scan()
    assert any(abs(r - R) <= N_SIGMA * err for r in scan["normal_ratios_32"])


@expected_failure("Route A scalar seesaw m_D^2 / M_R at the ring frame scale u/v = YEAR = 120 (u = 29.55 TeV, "
                  "lightest ring boson 6.43 TeV) gives 0.00985 eV, 44.4 keV, 9.75 MeV (sum 9.79 MeV) from the uniform "
                  "Dirac form and 2.05 GeV from v, against S066MAE (0.45 eV) and DESI DR2 (0.064 eV); reaching "
                  "0.049 eV from v needs M_R = 1.23e15 GeV")
def test_T3_route_a_ring_scale_seesaw_mass_bound() -> None:
    """Target (PDG S066MAE and DESI DR2 + CMB sum_mnu): scalar seesaw m_D^2 / M_R at the ring frame scale u = YEAR * v
    keeps every neutrino below S066MAE and the sum below desi_dr2_sum_mnu."""
    scalar = N.route_a_scalar_seesaw()
    top = max(scalar["dirac_best_form"]["masses_eV"])
    total = sum(scalar["dirac_best_form"]["masses_eV"])
    assert top < PM.value("S066MAE").value and total < PB.limit("desi_dr2_sum_mnu")


@expected_failure("Route B Dirac variants: hand_pairing shares (r^2 = 7/12, Q = 19/36) gives ratio 0.0142 "
                  "(-21.8 sigma), raw ring|L0 family blocks give 0.500 or 1.000, all neutral E8 root pairs satisfy "
                  "sigma_e sigma_o <= 1/4 < 0.481 rad, and uniform-form Dirac masses span 0.54 MeV to 17 GeV above "
                  "S066MAE (0.45 eV); numbers.py hits 0.481 rad at 100 per cent look-elsewhere chance")
def test_T4_route_b_dirac_variants_splitting_and_scale() -> None:
    """Target (PDG S067 normal ordering and S066MAE): a non-fitted neutral Dirac pair or ring|L0 spectrum reaches
    Delta m^2_21/|Delta m^2_32| within two errors and keeps all masses below S066MAE."""
    R, err = N.measured_ratio("normal")
    variants = N.route_b_dirac_variants()
    ratios = [variants["koide_shares"]["ratio_32"]] + [x["ratio_32"] for x in variants["raw_dirac_triples"].values() if x["ratio_32"] is not None]
    assert any(abs(r - R) <= N_SIGMA * err for r in ratios)
    assert max(variants["dirac_best_form_eV"]) < PM.value("S066MAE").value


@expected_failure("Route C modem reading of the 20 A4 ring movers (neutrino_screen, m = (0,0,0,0), sides (6,6), "
                  "|u| = 0, day sum 0, g_Z = 0, tick eigen-angles in fifths, identical Cartan spectrum (3 - phi)/5 "
                  "and (2 + phi)/5 across all 4 orbits) fixes no mass scale and no 3-generation splitting ratio")
def test_T5_route_c_ring_movers_mass_scale_and_splitting() -> None:
    """Target (PDG S067, S066MAE, DESI DR2): the modem reading of the 20 A4 ring movers fixes a positive mass scale
    below S066MAE / desi_dr2_sum_mnu and a three-state splitting ratio within two errors of normal ordering."""
    R, err = N.measured_ratio("normal")
    rc = N.route_c_ring_movers()
    assert rc.get("mass_scale_eV", 0.0) > 0
    assert rc["mass_scale_eV"] < PM.value("S066MAE").value
    assert rc.get("splitting_ratio") is not None and abs(rc["splitting_ratio"] - R) <= N_SIGMA * err


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
