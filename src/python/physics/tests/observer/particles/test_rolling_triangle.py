"""The rolling triangle (run 2608): a triangle rolling inside the pentagon, its corners clicking into place each step.

The owner, 15 Dec: "if we kind of see the two triangles from the side, and it turns out it's a triangle and a pentagon.
Now imagine a triangle rolling inside the pentagon, where the corners click into place at every step. That removes 2
things from the pentagon. So it leaves 3."

The chapter. TARGETS first, each an expected failure until the package reaches it:
  T1 three different masses from the rolling in every sector;  T2 the order e < mu < tau (and for down and up);
  T3 Koide's Q = 2/3 for the charged leptons;  T4 Brannen's measured lepton phase;  T5 m_mu/m_e and m_tau/m_mu to 1%;
  T6 the up quarks split by family.
Then the FACTS of the rolling, exact:
  F1 the rolling as an element of W(E8);  F2 which places the corners click into, which two stay empty;
  F3 each family place's record over the cycle;  F4 the record fed to the families' table;  F5 the colours stay equal.

Run: python -m physics.tests.observer.particles.test_rolling_triangle
"""
from __future__ import annotations

import sys
from fractions import Fraction

import numpy as np

from physics.math import alphabet
from physics.machine.tick import DAY
from physics.math.counts import HOUR
from physics.modem.translation import family_wheel as FW
from physics.observer.particles import rolling_triangle as RT
from physics.observer.particles import koide_table as KT
from physics.observer.particles import mixing as X
from physics.observer.particles import quark_angle as QA
from physics.tests.targets import expected_failure, run_module

TOL = 10 ** -9
REL = 10 ** -2                        # T5: one per cent


# ---- TARGETS -----------------------------------------------------------------------------------------------------------

@expected_failure("every rolling weight keeps the cycle invariant -1 for the quarks: masses (0, r, r) (F4)")
def test_target_three_family_masses_from_the_rolling() -> None:
    """T1: the rolling gives three different masses in every sector, not two and one."""
    assert any(all(RT.three_different(RT.rolling_masses(s, rule)) for s in RT.SECTORS) for rule in RT.RULES)


@expected_failure("the quarks stay paired under every rolling weight, so no order of three states (F4)")
def test_target_the_order_e_mu_tau() -> None:
    """T2: lightest mostly family 1, middle mostly family 2, heaviest mostly family 3, in every sector."""
    assert any(all(RT.three_different(RT.rolling_masses(s, rule)) and RT.mass_state_families(s, rule) == RT.FAMILIES
                   for s in RT.SECTORS) for rule in RT.RULES)


@expected_failure("a table with entries of one size has Q <= 1/2 for every cycle phase (F4, the law of the table)")
def test_target_koide_from_the_rolling() -> None:
    """T3: Koide's Q = sum m/(sum sqrt m)^2 for the charged leptons' masses (data.pdg via quark_angle.triple) from the rolling.
    tolerance: 2 sigma propagated from PDG charged-lepton mass uncertainties via quark_angle.triple("leptons")."""
    t = QA.triple("leptons")
    q_err = 2 * t.r * t.r_err / 3
    assert any(abs(RT.koide_q(RT.rolling_masses("leptons", rule)) - t.Q) <= 2 * q_err for rule in RT.RULES)


@expected_failure("the rolling's phases are fractions of the turn; its lepton masses have no Brannen phase near 2/9 rad")
def test_target_brannen_phase_from_the_rolling() -> None:
    """T4: the rolling's lepton phase is Brannen's measured phase (data.pdg), the side product
    sigma_e sigma_o = 2/9 of the leptons' joined pair.
    tolerance: 1 sigma propagated from PDG charged-lepton mass uncertainties via quark_angle.triple("leptons")."""
    t = QA.triple("leptons")
    assert abs(t.delta - float(KT.phase("leptons"))) <= t.delta_err      # the measured phase is the side product
    assert any(RT.three_different(m := RT.rolling_masses("leptons", rule))
               and abs(RT.brannen_phase(m) - t.delta) <= t.delta_err for rule in RT.RULES)


@expected_failure("a table with entries of one size has heaviest/middle <= 2; m_tau/m_mu is about 16.8 (F4)")
def test_target_lepton_mass_ratios() -> None:
    """T5: m_mu/m_e and m_tau/m_mu from the rolling within 1%.
    tolerance: 1e-2 (1% tree-level comparison tolerance, matching test_family_wheel; PDG mass-ratio uncertainties are 2.2e-8 for m_mu/m_e and 4.9e-5 for m_tau/m_mu)."""
    meas = FW.measured_wheel("charged leptons").ratios
    assert any(all(abs(x / y - 1) < REL for x, y in zip(RT.ratios(RT.rolling_masses("leptons", rule)), meas))
               for rule in RT.RULES)


@expected_failure("the up loop of families is whole rolls under every rule: cycle invariant -1, masses (0, r, r)")
def test_target_up_quarks_split_by_family() -> None:
    """T6: the up quarks' table weighted by the rolling has three different masses."""
    assert any(RT.three_different(RT.rolling_masses("up", rule)) for rule in RT.RULES)


# ---- F1: the rolling as an element ---------------------------------------------------------------------------------

def test_the_rolling_is_the_tick_with_its_clock_of_two_silenced() -> None:
    """R = w^k, k the least power advancing the clock of three and the clock of five by one and two by none;
    R = w^HOUR w^(DAY/5) = t_colour t_ring = w^(DAY/2) w."""
    k = RT.rolling_power()
    assert (k % 3, k % 5, k % 2) == (1, 1, 0)
    assert k == DAY // 2 + 1
    w = RT.tick()
    assert (RT.rolling() == np.linalg.matrix_power(w, k)).all()
    assert (RT.rolling() == RT.colour_turn() @ RT.ring_step()).all()
    assert (RT.colour_turn() == np.linalg.matrix_power(w, HOUR)).all()


def test_the_rollings_order_and_clocks() -> None:
    """Order DAY/2 (fifteen ticks of the roll), characteristic polynomial Phi_1^2 Phi_3 Phi_5, two fixed directions."""
    R = RT.rolling()
    assert RT.order(R) == DAY // 2
    assert RT.parts(R) == ((1, 2), (3, 1), (5, 1))
    assert RT.fixed_dimension(R) == 2


def test_the_rolling_is_no_power_of_a_coxeter_element() -> None:
    """No power of c' (the tick's Coxeter element) or c* (the fused clock) has the rolling's clocks: not conjugate to one."""
    for c in (RT.coxeter_in_tick_order(), RT.fused_clock()):
        assert RT.parts(RT.rolling()) not in RT.power_parts(c)


def test_the_rolling_generates_the_even_ticks() -> None:
    """<R> = <w^2>: gcd(k, DAY) = 2, so the rolling's fifteen steps are the fifteen even ticks."""
    assert sorted(RT.rolling_ticks()) == list(range(0, DAY, 2))


def test_the_rolling_turns_colour_as_the_hour_and_rolls_the_family_triangle() -> None:
    """R keeps the colour A2 and acts on it as w^HOUR; it carries the family A2 (places 1, 2, 3) onto the ring A2 on the
    next three places along the tick."""
    assert RT.turns_colour_as_the_hour()
    assert RT.quad_images(RT.rolling())["colour"] == "colour"
    assert RT.family_triangle_places(0) == frozenset(RT.FAMILIES)
    assert RT.family_triangle_places(1) == frozenset(RT.cycle()[2:5])


def test_the_fused_rolling_is_minus_the_fused_clock() -> None:
    """c*^k = -c* (c*^(DAY/2) = -1), Phi_15, the class of c*^2 ((c*^2)^8 = c*^k, 8 prime to 15); it keeps no A2 of the
    quad: in the package's labels the fused rolling turns no colour."""
    F = RT.fused_rolling()
    c = RT.fused_clock()
    assert (F == -c).all()
    assert RT.parts(F) == ((DAY // 2, 1),)
    assert (np.linalg.matrix_power(c @ c, 8) == F).all()
    assert RT.quad_images(F)["colour"] != "colour"


# ---- F2: clicks into place ---------------------------------------------------------------------------------------------

def test_the_rolling_orbits() -> None:
    """The colour-carrying one-place roots roll in orbits of fifteen (five places by three colours); the colourless in
    orbits of five."""
    assert RT.orbit_lengths("Q") == {DAY // 2}
    assert RT.orbit_lengths("u^c") == {DAY // 2}
    assert RT.orbit_lengths("e^c") == {5}
    assert RT.orbit_lengths("L") == {5}


def test_the_cells_are_one_orbit() -> None:
    """The Q roots of one charge (place, colour slot) are one orbit of R: (p, c) -> (next place, next slot)."""
    cells = RT.cell_orbit()
    assert len(cells) == len(set(cells)) == DAY // 2
    places = {p for p, _ in cells}
    assert len(places) == 5 and len({c for _, c in cells}) == 3


def test_the_empty_pair_moves_one_place_a_step() -> None:
    """At step s the corners sit on three places in a row along the tick and the two left empty are
    {cycle[s], cycle[s + 4]}: the set-aside pair {0, 4} only at s = 0 mod 5; at step s the occupied places are
    convention C1's families with the set-aside place k0 = cycle[s]."""
    cyc = RT.cycle()
    for s in range(DAY // 2):
        assert RT.empty(s) == frozenset({cyc[s % 5], cyc[(s + 4) % 5]})
        assert RT.occupied(s) == frozenset(cyc[(s + d) % 5] for d in (1, 2, 3))
        assert (RT.empty(s) == frozenset(RT.SET_ASIDE)) == (s % 5 == 0)


# ---- F3: the records -------------------------------------------------------------------------------------------------

def test_each_family_place_is_empty_six_steps_of_fifteen() -> None:
    """Each family place: occupied 9 of 15 steps in three runs of three, empty 6, each colour corner 3 times."""
    for j in RT.FAMILIES:
        rec = RT.record(j)
        assert len(rec) == DAY // 2
        assert sum(1 for x in rec if x is None) == 6
        assert all(sum(1 for x in rec if x == c) == 3 for c in RT.COLOURS)
        occ = [x is not None for x in rec]
        assert occ == occ[5:] + occ[:5]


def test_a_place_holds_one_colour_three_steps_and_the_next_a_third_back() -> None:
    """A cell stays a corner for three steps, so each family place shows one colour for three steps in a row; the next
    visit is the cell five on along the orbit, its colour a third back (5 = -1 mod 3): the clock of three seen at a
    place of the pentagon turns the other way."""
    for j in RT.FAMILIES:
        rec = RT.record(j)
        runs = [rec[s] for s in range(len(rec)) if rec[s] is not None and rec[s - 1] is None]
        assert len(runs) == 3
        start = [s for s in range(len(rec)) if rec[s] is not None and rec[s - 1] is None]
        assert all(rec[s] == rec[(s + 1) % len(rec)] == rec[(s + 2) % len(rec)] for s in start)
        assert all((rec[(s + 5) % len(rec)] - rec[s]) % 3 == 2 for s in start)


def test_the_visits_carry_the_cells_phase() -> None:
    """b_jc = sum over the steps colour corner c sits on place j of spiral(s/15) = spiral(t_jc/15) b_0, t_jc the
    cell's index on the rolling orbit, b_0 one number for all: equal sizes; each family's three colours add to nothing;
    the colour-blind occupancy has no part at the rolling's phase."""
    b0 = RT.common_visit_factor()
    for j in RT.FAMILIES:
        b = RT.visit_phases(j)
        for c in RT.COLOURS:
            assert abs(b[c] - alphabet.spiral(Fraction(RT.cell_index(j, c), DAY // 2)) * b0) < TOL
        assert abs(sum(b.values())) < TOL
        assert abs(RT.occupancy_phase(j)) < TOL


def test_three_families_three_phases() -> None:
    """Family j's visits sit at the cells t = j mod 5 (up to whole thirds): three different phases of one size."""
    idx = {j: {RT.cell_index(j, c) % 5 for c in RT.COLOURS} for j in RT.FAMILIES}
    assert all(len(v) == 1 for v in idx.values())
    assert len({next(iter(v)) for v in idx.values()}) == 3


# ---- F4: the record fed to the families' table ---------------------------------------------------------------------

def test_the_rollings_day_is_the_package_table() -> None:
    """Every rolling step is an even tick, and every even tick carries the same families' table: the rolling's average
    is the package's table; a phase spiral(m s/15) on the steps multiplies it by one number (zero for m != 0)."""
    prof = X.tick_profile("up")
    assert all(prof[t] == 1 for t in RT.rolling_ticks())
    assert abs(RT.rolling_day_factor(0) - DAY // 2) < TOL
    assert all(abs(RT.rolling_day_factor(m)) < TOL for m in range(1, DAY // 2))


def test_the_law_of_a_table_with_entries_of_one_size() -> None:
    """Zero diagonal, entries of one size a, cycle invariant chi = spiral(psi): masses 2a |cos(turn (psi + k)/6)|."""
    M = RT.table("leptons")
    a = RT.entry()
    for ph in ([Fraction(n, 7) for n in range(6)], [Fraction(1, 5), 0, Fraction(2, 3), Fraction(1, 9), 0, Fraction(3, 4)]):
        w = np.ones((3, 3), dtype=complex)
        for (i, j), f in zip(RT.OFF_DIAGONAL, ph):
            w[i, j] = alphabet.spiral(f)
        Mw = M * w
        psi = RT.cycle_phase(Mw)
        assert np.allclose(RT.singular_values(Mw), RT.masses_of_the_phase(psi, a))


def test_koide_of_the_table_is_at_most_one_half() -> None:
    """Q = sum m/(sum sqrt m)^2 of 2a |cos(turn (psi + k)/6)|: at most 1/2 (at psi = 1/2), never 2/3."""
    qs = [RT.koide_q(RT.masses_of_the_phase(Fraction(n, 360), 1)) for n in range(360)]
    assert max(qs) <= 0.5 + TOL
    assert abs(RT.koide_q(RT.masses_of_the_phase(Fraction(1, 2), 1)) - 0.5) < 10 ** -6     # sqrt of a float zero


def test_heaviest_over_middle_at_most_two() -> None:
    """For every cycle phase the heaviest mass is at most twice the middle one (2 at psi = 0)."""
    rs = [RT.ratios(RT.masses_of_the_phase(Fraction(n, 360), 1))[1] for n in range(360)]
    assert max(rs) <= 2 + TOL and abs(rs[0] - 2) < TOL


def test_the_rolling_steps_tell_forward_from_backward() -> None:
    """s(j -> i): the least s >= 1 with R^s carrying family j's one-place root onto family i's; quarks: multiples of
    three (the colour must come back), leptons: 1 .. 4. s(j -> i) != s(i -> j): the rolling is directed."""
    for sector in RT.SECTORS:
        st = RT.steps(sector)
        assert all(st[(i, j)] != st[(j, i)] for i in RT.FAMILIES for j in RT.FAMILIES if i < j)
        n = RT.orbit_period(sector)
        assert all(s % (n // 5) == 0 for s in st.values())


def test_the_family_loop_is_whole_rolls() -> None:
    """1 -> 2 -> 3 -> 1 is one full orbit of the sector's root, 1 -> 3 -> 2 -> 1 two: whole turns."""
    for sector in RT.SECTORS:
        n = RT.orbit_period(sector)
        assert RT.loop_steps(sector, RT.FAMILIES) == n
        assert RT.loop_steps(sector, tuple(reversed(RT.FAMILIES))) == 2 * n


def test_the_rollings_own_phase_keeps_the_cycle_invariant() -> None:
    """Weights spiral(s/n), n the root's own orbit: chi = -1 in every sector, masses 15 (0, sqrt3, sqrt3) unchanged."""
    for sector in RT.SECTORS:
        M = RT.rolling_weighted_table(sector, "own")
        assert abs(RT.cycle_invariant(M) + 1) < TOL
        assert np.allclose(RT.rolling_masses(sector, "own"), RT.masses_of_the_phase(Fraction(1, 2), RT.entry()))


def test_the_fused_step_splits_the_leptons_alone() -> None:
    """Weights spiral(s/15) for every sector: the quarks keep chi = -1; the leptons' chi = -spiral(+-1/3), psi = 5/6 or
    1/6 of a turn: three lepton masses 2 x 15 |cos(turn (5/6 + k)/6)|."""
    for sector in ("down", "up"):
        assert abs(RT.cycle_invariant(RT.rolling_weighted_table(sector, "fused")) + 1) < TOL
    psi = RT.cycle_phase(RT.rolling_weighted_table("leptons", "fused"))
    assert min(abs(psi - Fraction(5, 6)), abs(psi - Fraction(1, 6))) < TOL
    m = RT.rolling_masses("leptons", "fused")
    assert RT.three_different(m)
    assert np.allclose(m, RT.masses_of_the_phase(Fraction(5, 6), RT.entry()))


def test_per_family_records_change_no_mass() -> None:
    """The records per family (the colour phases b_jc, the occupancy) weight rows and columns: masses unchanged."""
    for sector in RT.SECTORS:
        assert np.allclose(RT.row_column_weighted_masses(sector), RT.singular_values(RT.table(sector)))


# ---- F5: the colours ---------------------------------------------------------------------------------------------------

def test_the_colours_stay_equal() -> None:
    """Each colour corner visits every family place equally often, with phase sums of one size."""
    for j in RT.FAMILIES:
        rec = RT.record(j)
        assert len({sum(1 for x in rec if x == c) for c in RT.COLOURS}) == 1
        assert len({round(abs(v), 9) for v in RT.visit_phases(j).values()}) == 1


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
