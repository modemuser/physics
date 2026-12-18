"""The family ladder: the place set aside and the tick's hand, tested for three family values (run 2604).

The owner, 15 Dec: "Let's crack this family generation color nut once and for all."

Run 2602 (modem.translation.families_from_the_side) split the families two and one through the modem's screen: the family weights
single out family 2 (the mirror 1 <-> 3 about place 2), the pair roots on {0, j} single out family 1. Three different
values need the mirror broken; the package has two things that break it, the set-aside place 0 (the pairs are {0, j})
and the hand (the tick runs 0 -> 1 -> 2 -> 3 -> 4 one way). The chapter:

  1. What a mass couples: every per-family invariant of the three sectors' roots (screen, window, seesaw) and the places
     along the tick's direction; the family's own pair is never joined.
  2. The hand: the directed number h(a, b) = <a, w b> - <b, w a> on the own pairs and on every entry of the families'
     tables; the lifted tick's signs along the walk from the set-aside place, and why they are no family's.
  3. One value per family: the package's law (the lifted day of the standing doublets) gives 15 (0, sqrt3, sqrt3);
     every weighting the same on both entries of a pair of families keeps (r, r, 0); every weighting by roots keeps the
     zero; a weighting by the hand lifts it, and no law of the package weights by the hand.
  4. The colours stay equal.

The targets the package does not reach (three family masses, the up quarks split by family, the measured ratios) are
expected failures: each states the target and turns green when it is reached.

Run: python -m physics.tests.observer.particles.test_family_ladder
"""
from __future__ import annotations

import math
import sys
import traceback
from fractions import Fraction

import sympy as sp

from physics.observer.particles import family_ladder as FL
from physics.tests.targets import expected_failure


# ---------------------------------------------------------------- 1. what a mass couples

def test_the_places_along_the_tick() -> None:
    """The tick cycles 0 -> 1 -> 2 -> 3 -> 4; the set-aside pair is {0, 4}. Forward steps from 0: (1, 2, 3); forward
    steps to 4: (3, 2, 1) (the mirror of the forward ones); steps on the ring from 0, either way: (1, 2, 2)."""
    assert FL.cycle() == (0, 1, 2, 3, 4)
    assert FL.set_aside() == (0, 4)
    assert [FL.forward_distance(j) for j in FL.FAMILIES] == [1, 2, 3]
    assert [FL.backward_distance(j) for j in FL.FAMILIES] == [3, 2, 1]
    assert [FL.ring_distance(j) for j in FL.FAMILIES] == [1, 2, 2]


def test_the_shares_of_every_root_by_family() -> None:
    """Screen and window as (a, b), a + b phi; seesaw (E, u). One place (Q, u^c, e^c): the same for j = 1, 2, 3, 2/5 on
    each plane. Pair {0, j} (L, d^c): screen (2/5) phi^2 for j = 1, (2/5) phi^-2 = (4/5, -2/5) for j = 2, 3; the
    window the other way; the seesaw flat: L (15, -1/5), d^c (14, 0). The split follows the ring distance from 0."""
    two5 = Fraction(2, 5)
    phi2, phim2 = (two5, two5), (2 * two5, -two5)                 # (2/5) phi^2 = 2/5 + (2/5) phi; phi^-2 = 2 - phi
    for sector in FL.SECTORS:
        inv = FL.sector_invariants(sector)
        for j in FL.FAMILIES:
            for role in ("doublet", "singlet"):
                name = FL.SECTORS[sector][role == "singlet"]
                x = inv[j][role]
                if name in FL.ONE_PLACE:
                    assert x["screen"] == x["window"] == (two5, 0), (sector, role, j, x)
                else:
                    want = phi2 if FL.ring_distance(j) == 1 else phim2
                    other = phim2 if FL.ring_distance(j) == 1 else phi2
                    assert x["screen"] == want and x["window"] == other, (sector, role, j, x)
    assert {FL.root_invariants(FL.doublet("leptons", j).root)[k] for j in FL.FAMILIES for k in ("E",)} == {15}
    assert {FL.root_invariants(FL.doublet("leptons", j).root)["u"] for j in FL.FAMILIES} == {Fraction(-1, 5)}
    assert {(FL.root_invariants(FL.singlet("down", j).root)["E"], FL.root_invariants(FL.singlet("down", j).root)["u"])
            for j in FL.FAMILIES} == {(14, 0)}


def test_which_family_each_share_singles_out() -> None:
    """Partitions of the families by equal values: the leptons and the down quarks split ((1,), (2, 3)) on the screen
    and the window, through their pair root; the up quarks are not split by any share of either root."""
    for sector in ("leptons", "down"):
        sp_ = FL.splits(sector)
        assert sp_[("doublet" if sector == "leptons" else "singlet", "screen")] == ((1,), (2, 3))
    assert set(FL.splits("up").values()) == {((1, 2, 3),)}


@expected_failure("the up quark's two roots, Q and u^c, sit on one ring place each, and the tick cycles the places: "
                  "every share through the modem is the same for the three families (CRY-1718), while the measured "
                  "up-type hierarchy is the steepest of the three sectors")
def test_up_quarks_split_by_family() -> None:
    """Target: the up quarks' three families told apart by the package's per-family shares (the measured u, c, t are
    three different masses, ln(m_t/m_u) the largest span of the three sectors)."""
    assert any(len(p) > 1 for p in FL.splits("up").values())


def test_no_family_is_joined_to_itself() -> None:
    """The day of the standing doublets never joins a family's doublet to its own singlet (zero diagonal, run 2581),
    in every sector and colour; the holon's mass law on the own pair fused, m^2 = 4 E_e E_o of a + b, is flat over
    the families: leptons (3, 12), down (19, 20)."""
    for sector in FL.SECTORS:
        for c in FL.colours(sector):
            assert all(FL.family_table(sector, c)[j, j] == 0 for j in range(len(FL.FAMILIES)))
    assert {FL.own_pair_sides("leptons", j) for j in FL.FAMILIES} == {(3, 12)}
    assert {FL.own_pair_sides("down", j, c) for j in FL.FAMILIES for c in FL.COLOURS} == {(19, 20)}
    assert len({FL.own_pair_sides("up", j, c) for j in FL.FAMILIES for c in FL.COLOURS}) == 1


# ---------------------------------------------------------------- 2. the hand

def test_the_hand_of_the_own_pair() -> None:
    """h(a, b) = <a, w b> - <b, w a> of a family's doublet a and its right-handed singlet b: (+1, 0, 0) for the
    leptons, (-1, 0, 0) for the down quarks (every colour), (0, 0, 0) for the up: the hand of the own pair sees family
    1 alone (the pair {0, 1} are neighbours along the tick); two and one again."""
    assert [FL.own_pair_hand("leptons", j) for j in FL.FAMILIES] == [1, 0, 0]
    for c in FL.COLOURS:
        assert [FL.own_pair_hand("down", j, c) for j in FL.FAMILIES] == [-1, 0, 0]
        assert [FL.own_pair_hand("up", j, c) for j in FL.FAMILIES] == [0, 0, 0]


def test_the_hand_on_the_tables() -> None:
    """On the six entries (i, j), i != j, of each table (row: family i's right-handed root; column: family j's doublet)
    the hand takes -1, 0, +1. Up: antisymmetric, h(i, j) = -h(j, i): +1 when u sits one step ahead of Q along the tick,
    -1 one step behind, 0 for the two ends 1, 3. Leptons and down: not antisymmetric and not symmetric (the pair root
    carries place 0)."""
    up = FL.table_hands("up")
    assert all(up[(i, j)] == -up[(j, i)] for (i, j) in up)
    assert up[(2, 1)] == up[(3, 2)] == 1 and up[(1, 3)] == up[(3, 1)] == 0
    for sector in ("leptons", "down"):
        h = FL.table_hands(sector)
        assert set(h.values()) == {-1, 0, 1}
        assert any(h[(i, j)] != h[(j, i)] for (i, j) in h) and any(h[(i, j)] != -h[(j, i)] for (i, j) in h)


def test_the_lifted_ticks_signs_are_no_familys() -> None:
    """The day's sign S^DAY is +1 on every family root (order-30 lift). The sign along the walk from place 0 to place j
    (w^(p j), p the power that moves the ring one step and keeps the forces, p = 6) is (-1, -1, +1) for e^c and u^c in
    the package's lift, but a change of the lift's gauge (conjugation by a character of the root lattice, still a lift)
    flips it for some family while the day's sign stays: the walk's sign is not a property of the family."""
    assert FL.walk_power() == 6
    assert all(FL.day_sign(FL.singlet(s, j, c).root) == 1 for s in FL.SECTORS for j in FL.FAMILIES
               for c in FL.colours(s))
    assert [FL.walk_sign("e^c", j) for j in FL.FAMILIES] == [-1, -1, 1]
    assert [FL.walk_sign("u^c", j) for j in FL.FAMILIES] == [-1, -1, 1]
    flipped = False
    for k in range(len(FL.FAMILIES) + 5):                     # the eight simple roots, one flipped at a time
        c = tuple(-1 if i == k else 1 for i in range(8))
        eta = FL.lift_in_gauge(c)
        assert FL.is_lift(eta)
        assert all(FL.day_sign(FL.singlet("leptons", j).root, eta) == 1 for j in FL.FAMILIES)
        if [FL.walk_sign("e^c", j, eta) for j in FL.FAMILIES] != [-1, -1, 1]:
            flipped = True
    assert flipped


# ---------------------------------------------------------------- 3. one value per family

def test_the_packages_law_gives_two_values() -> None:
    """The lifted day of the standing doublets on the families (mixing.family_matrix): entries +-15, zero diagonal,
    cycle invariant M12 M23 M31 / (M13 M32 M21) = -1 in every sector and colour; det(x - M M^T) = x (x - 675)^2:
    masses 15 (0, sqrt3, sqrt3), the same for leptons, down and up."""
    x = sp.Symbol("x")
    for sector in FL.SECTORS:
        for c in FL.colours(sector):
            M = FL.family_table(sector, c)
            assert FL.cycle_invariant(M) == -1
            r2 = 3 * FL.ENTRY ** 2
            assert sp.expand(FL.mass_polynomial(M) - x * (x - r2) ** 2) == 0


def test_a_weight_the_same_on_both_entries_of_a_pair_keeps_the_pair() -> None:
    """Weights w_ij = w_ji (any symbols): det(x - M' M'^T) = x (x - r^2)^2 with r^2 = 225 (w12^2 + w13^2 + w23^2):
    no undirected weighting of a table with cycle invariant -1 gives three values."""
    for sector in FL.SECTORS:
        assert FL.pair_weighting_keeps_the_pair(FL.family_table(sector))


def test_a_weight_by_roots_keeps_the_zero() -> None:
    """Rows times columns, F M G with any diagonal F, G (per-root weights: every share of probe 1): det = 0, the
    lightest stays exactly massless; with the leptons' L screen shares as column weights the masses squared are
    0, 540 - 324 phi, 324 + 108 phi: three values, one of them nought."""
    for sector in FL.SECTORS:
        assert FL.root_weighting_keeps_the_zero(FL.family_table(sector))
    s = FL.screen_weighted_masses_squared("leptons")
    phi = FL.FS.golden()
    assert s[0] == 0 and len(set(s)) == 3
    assert sp.simplify(s[1] - (540 - 324 * phi)) == 0 and sp.simplify(s[2] - (324 + 108 * phi)) == 0


def test_a_weight_by_the_hand_lifts_the_zero() -> None:
    """Entries weighted by w(h), h the hand, w(-1), w(0), w(+1) the symbols w_m, w_0, w_p: up to sign, det of the
    weighted table is 15^3 (w_p^3 - w_0^2 w_m) for the leptons, 15^3 (w_m^3 - w_0^2 w_p) for the down quarks (their
    hands are the leptons' reversed) and 15^3 w_0 (w_p^2 - w_m^2) for the up quarks (antisymmetric hand), in every
    colour. So any w with w(1) != w(0) in size lifts the leptons' and down quarks' zero, while the up quarks' zero is
    lifted only by a weight that tells +1 from -1: a directed one."""
    wm, w0, wp = FL.HAND_WEIGHTS
    E = FL.ENTRY ** 3
    for sector, want in (("leptons", wp ** 3 - w0 ** 2 * wm), ("down", wm ** 3 - w0 ** 2 * wp),
                         ("up", w0 * (wp ** 2 - wm ** 2))):
        for c in FL.colours(sector):
            d = sp.expand(FL.hand_weighted_determinant(sector, c))
            assert sp.expand(d - E * want) == 0 or sp.expand(d + E * want) == 0, (sector, c, d)


def test_no_law_of_the_package_weights_by_the_hand() -> None:
    """Every even tick of the day carries the same table (mixing.tick_profile), so the day at any observer's turn is one
    number times the table: the package's day gives every entry the same weight, whatever its hand."""
    assert FL.hand_weights_of_the_day() == {1}


def test_the_hand_in_time_splits_the_down_quarks_and_not_the_up() -> None:
    """The package's day with its corners in time order (run 2585, mixing_broken: the later corner acts last, the
    hand of the tick in time), the standing doublets alone, at the turn 0, read as the three-corner term or as one
    and three corners: the down quarks get three different masses, about 0.065 : 0.456 : 1, the lightest state mostly
    family 1, the middle mostly family 2, the heaviest mostly family 3, in the order of the forward steps from the
    set-aside place (1, 2, 3); the up quarks keep (0, x, x), their table antisymmetric in the two families."""
    expected_ratios = {"three": (0.064543, 0.456415), "one and three": (0.065357, 0.453237)}
    for reading in ("three", "one and three"):
        md, fam = FL.time_ordered("down", reading)
        assert math.isclose(md[2], 1.0, rel_tol=1e-12)
        assert abs(md[0] - 0.065) < 1e-3 and abs(md[1] - 0.456) < 4e-3, (reading, md)
        assert math.isclose(md[0], expected_ratios[reading][0], abs_tol=1e-5)
        assert math.isclose(md[1], expected_ratios[reading][1], abs_tol=1e-5)
        assert fam == tuple(sorted(FL.FAMILIES, key=FL.forward_distance)), (reading, fam)
        mu, _ = FL.time_ordered("up", reading)
        assert mu[0] < 10 ** -7 and abs(mu[1] - mu[2]) < 10 ** -7, (reading, mu)


def test_the_place_and_the_weights_label_three_families() -> None:
    """Labels, not amounts: (screen share of the family weight lambda_j, screen share of the lepton pair root) is
    ((2/45)(6 + phi^2), (2/5) phi^2), ((2/9) phi^-2, (2/5) phi^-2), ((2/45)(6 + phi^2), (2/5) phi^-2): three different
    pairs, the weight singling out family 2 and the pair root family 1."""
    lab = FL.family_labels()
    assert len(set(lab.values())) == 3
    w_13 = (Fraction(14, 45), Fraction(2, 45))           # (2/45)(6 + phi^2) = (2/45)(7 + phi)
    w_2 = (Fraction(4, 9), Fraction(-2, 9))              # (2/9) phi^-2 = (2/9)(2 - phi)
    p_1 = (Fraction(2, 5), Fraction(2, 5))               # (2/5) phi^2 = (2/5)(1 + phi)
    p_23 = (Fraction(4, 5), Fraction(-2, 5))             # (2/5) phi^-2 = (2/5)(2 - phi)
    assert lab == {1: (w_13, p_1), 2: (w_2, p_23), 3: (w_13, p_23)}


@expected_failure("the package's law gives 15 (0, sqrt3, sqrt3) in every sector: the table is antisymmetric up to signs, "
                  "so every undirected weighting keeps (r, r, 0) and every per-root weighting keeps the zero; the hand "
                  "is the one directed number and no law of the package weights by it")
def test_three_family_masses_from_the_package() -> None:
    """Target: three different non-zero masses in every sector from the package's law on the families (the measured
    e, mu, tau; d, s, b; u, c, t are three different masses each)."""
    for sector in FL.SECTORS:
        m = FL.package_masses(sector)
        assert m[0] > 0 and len({round(v, 9) for v in m}) == 3, (sector, m)


@expected_failure("the package's family masses are 15 (0, sqrt3, sqrt3): one step infinite, the other nought; the measured "
                  "steps are ln(m_mu/m_e) = 5.33, ln(m_tau/m_mu) = 2.82; the corners in time order give the down quarks "
                  "steps (1.96, 0.78) against (2.98, 3.89) measured and leave the up quarks (0, x, x)")
def test_family_mass_ratios_from_the_package() -> None:
    """Target: the two steps ln(m_2/m_1), ln(m_3/m_2) of every sector (data.pdg; quarks at one scale,
    mass_law_guesses.measured_masses) from the package's family masses, within a tenth.
    tolerance: 0.1 (~3x the largest PDG quark log-step uncertainty 0.033 on ln(m_c/m_u), covering tree-level running spread; PDG lepton log-step errors are <= 4.9e-5)."""
    for sector in FL.SECTORS:
        meas = FL.measured_log_steps(sector)
        m = FL.package_masses(sector)
        got = (math.log(m[1] / m[0]), math.log(m[2] / m[1]))
        assert all(abs(g - w) < 10 ** -1 for g, w in zip(got, meas)), (sector, got, meas)


def test_the_measured_steps_are_three_different_masses() -> None:
    """The measured target: every sector's three masses are different, the up type the widest span."""
    spans = {s: sum(FL.measured_log_steps(s)) for s in FL.SECTORS}
    assert all(min(FL.measured_log_steps(s)) > 1 for s in FL.SECTORS)
    assert max(spans, key=spans.get) == "up"


# ---------------------------------------------------------------- 4. the colours

def test_the_colours_stay_equal() -> None:
    """Every invariant above is the same for the three colours: the shares of every root, the own pairs' hands and fused
    sides, the hands on the tables, and the tables' mass polynomials."""
    for sector in ("down", "up"):
        inv = [FL.sector_invariants(sector, c) for c in FL.COLOURS]
        assert inv[0] == inv[1] == inv[2]
        assert len({tuple(sorted(FL.table_hands(sector, c).items())) for c in FL.COLOURS}) == 1
        assert len({sp.expand(FL.mass_polynomial(FL.family_table(sector, c))) for c in FL.COLOURS}) == 1
        assert len({tuple(FL.own_pair_hand(sector, j, c) for j in FL.FAMILIES) for c in FL.COLOURS}) == 1


def main() -> int:
    failed = 0
    for k, t in list(globals().items()):
        if k.startswith("test_") and callable(t):
            try:
                out = t()
                print(("xfail " if isinstance(out, str) and out.startswith("expected") else "ok ") + k, flush=True)
            except Exception:
                failed += 1
                print("FAIL", k, flush=True)
                traceback.print_exc(limit=2)
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
