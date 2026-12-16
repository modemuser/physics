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
from physics.observer.particles import neutrino_table as N
from physics.observer.particles import quark_angle as QA
from physics.tests.targets import expected_failure, run_module

N_SIGMA = 2


def _zero(x) -> bool:
    return sp.simplify(sp.expand(sp.sympify(x))) == 0


# ---- F1: the neutrinos' Dirac table ---------------------------------------------------------------------------------

def test_the_neutrinos_dirac_table_is_ring_by_neutral_l() -> None:
    """quark_angle's SINGLET has no neutrino; masses.mass_tables names ring|L0 the neutrinos' Dirac table: rows the
    twenty ring roots (the right-handed field), columns the ten neutral L roots (the doublet's neutral member)."""
    assert "neutrinos" not in QA.SINGLET
    rows, cols = N.dirac_table()
    assert {p.name for p in rows} == {N.singlet_name()} == {"ring"}
    assert {p.name for p in cols} == {N.doublet_name()} == {QA.DOUBLET["leptons"]}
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


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
