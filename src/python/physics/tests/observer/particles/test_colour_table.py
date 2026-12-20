"""Colour as the quarks' extra motion in Koide's table (run 2610).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that
   asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

The chapter. Leptons carry the family cycle P only; a quark of one charge has nine cells (family, colour), and the hour
w^HOUR turns colour alone (the colour cycle C). Run 2609's table is the three events of two round P,
1 + s (u P + conj(u) P^-1), s^2 = 1/2, Q = 2/3 for every phase. Here the events run on the nine cells:

  F0  the steps from the package: C; the rolling's triangle at its clicks is the joint step P (x) C; the rolling's
      first return to the family cells is a cycle of nine (cube 1 (x) C^2), and P for the leptons;
  F1  the form forced on family (x) colour: sum c_ab P^a C^b, its eigenvalues on the joint modes, Q on the colour
      singlet; colour triplets when the table is a function of one family-moving step;
  F2  the events of two round family, joint, both, nine: the effective family table on the colour singlet and the
      colour average, d, |c|, Q exactly; the bound |c|/d <= s on the singlet;
  F3  the phase per family step: tick, shared, rolling;
  F4  the leptons: every construction gives back run 2609's table;
  F5  the masses of every construction, side by side.

Targets (data.pdg through quark_angle, at one scale): T1 the down quarks' ratios, T2 the up quarks', T3 the
quarks' Koide Q, T4 the leptons unchanged.

Run: python -m physics.tests.observer.particles.test_colour_table
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

import numpy as np
import sympy as sp

from physics.math import alphabet
from physics.observer.particles import colour_table as CT
from physics.observer.particles import koide_table as K
from physics.observer.particles import quark_angle as QA
from physics.tests.targets import expected_failure, run_module

N_SIGMA = 2


def _zero(x) -> bool:
    return sp.simplify(sp.expand_complex(sp.sympify(x))) == 0


def _mat_zero(M) -> bool:
    return all(_zero(v) for v in sp.Matrix(M))


def _sym_phase():
    g = sp.symbols("g", real=True)
    return g, K.spiral_exact(g / alphabet.turn_exact())


# ---- F0: the steps from the package --------------------------------------------------------------------------------

def test_the_colour_cycle_is_a_turn_of_three_at_every_family() -> None:
    """The hour w^HOUR keeps each quark cell's family place and turns its colour slot c -> c + 1: C is a permutation of
    the three slots with C^3 = 1, C != 1, the same at every family place."""
    C = CT.colour_cycle()
    assert C ** 3 == sp.eye(3) and C != sp.eye(3)
    S = CT.colour_step("down")
    assert S == sp.kronecker_product(sp.eye(3), C)


def test_the_rolling_clicks_onto_the_joint_step() -> None:
    """At the three steps of the roll where the triangle's corners sit on the three family places, its corners are
    (1, c), (2, c + 1), (3, c + 2): the rolling's triangle there is the orbit of the joint step P (x) C, and the
    triangle's three sides are the joint step and its closing."""
    assert len(CT.click_steps("down")) == 3
    J = CT.joint_step("down")
    assert J == sp.kronecker_product(K.family_cycle(), CT.colour_cycle())
    assert CT.joint_step("leptons") == K.family_cycle()


def test_the_rolling_first_return_is_a_cycle_of_nine() -> None:
    """The rolling's first return to the family cells: for the quarks one cycle through all nine cells, whose cube is
    1 (x) C^2 (the colour advances two per family loop); it commutes with 1 (x) C, not with P (x) 1. For the leptons it
    is the family cycle P."""
    F = CT.rolling_return("down")
    assert CT.permutation_order(F) == len(CT.cells("down"))
    assert F ** 3 == sp.kronecker_product(sp.eye(3), CT.colour_cycle() ** 2)
    S = CT.colour_step("down")
    Pf = CT.family_step("down")
    assert F * S == S * F and F * Pf != Pf * F
    assert CT.rolling_return("leptons") == K.family_cycle()
    assert CT.orbit_length("down") == 3 * CT.orbit_length("leptons")
    assert CT.family_loop_steps("down") == CT.family_loop_steps("leptons") == CT.orbit_length("leptons")


# ---- F1: the form forced on family (x) colour ---------------------------------------------------------------------

def test_the_commutant_of_family_and_colour() -> None:
    """The tables on the nine cells commuting with P (x) 1 and 1 (x) C form a space of dimension 9 spanned by the nine
    P^a C^b (exact nullspace)."""
    basis = CT.commutant_basis()
    assert len(basis) == 9
    span = sp.Matrix.hstack(*[sp.Matrix(B).reshape(81, 1) for B in basis])
    words = sp.Matrix.hstack(*[CT.word(a, b).reshape(81, 1) for a in range(3) for b in range(3)])
    assert span.rank() == words.rank() == sp.Matrix.hstack(span, words).rank() == 9


def test_the_eigenvalues_on_the_joint_modes() -> None:
    """sum c_ab P^a C^b (v_k (x) y_l) = (sum c_ab w^(ak + bl)) (v_k (x) y_l), w = spiral(1/3), for any coefficients
    (exact, symbolic)."""
    c = {(a, b): sp.Symbol(f"c{a}{b}") for a in range(3) for b in range(3)}
    T = CT.commuting_form(c)
    for k in range(3):
        for l in range(3):
            v = CT.joint_mode(k, l)
            lam = CT.joint_eigenvalue(c, k, l)
            assert _mat_zero((T * v - lam * v).applyfunc(sp.expand))


def test_the_colour_singlet_carries_a_circulant() -> None:
    """On the colour-singlet modes (l = 0) a Hermitian sum c_ab P^a C^b is the circulant d 1 + c P + conj(c) P^-1 with
    d = sum_b c_0b, c = sum_b c_1b: Q = (1 + 2|c|^2/d^2)/3 there (exact, symbolic)."""
    x = sp.symbols("x0:9", real=True)
    c = CT.hermitian_coefficients(x)
    T = CT.commuting_form(c)
    assert _mat_zero(T - T.H)
    S = CT.effective(T, "down", "singlet")
    d, cc = CT.singlet_parts(c)
    assert _mat_zero(S - K.circulant(d, cc))


def test_one_family_moving_step_keeps_colour_triplets() -> None:
    """A table that is the events of one family-moving step P C^b (b = 0, 1, 2) has every eigenvalue three times
    (three colour triplets); the mean of the family step and the joint step does not."""
    delta = K.phase("down")
    for b in range(3):
        T = CT.events_table(sp.kronecker_product(K.family_cycle(), CT.colour_cycle() ** b), delta)
        assert CT.colour_threefold(T)
    assert not CT.colour_threefold(CT.table("down", "both", "tick"))


# ---- F2: the events of two on the nine cells ----------------------------------------------------------------------

def test_the_events_round_one_step_are_the_ngon() -> None:
    """The events of two round a step g's orbits (each pair (x, g x) at half share, the rest of the orbit idle) sum to
    (n - 2) 1 + s (u g + conj(u) g^-1), n the orbit's length: n = 3 for family and joint, 9 for the rolling's return."""
    g, u = _sym_phase()
    s = K.half_share()
    for name, n in (("family", 3), ("joint", 3), ("nine", 9)):
        (step,) = CT.steps("down", name)
        E = CT.events_table(step, g)
        closed = (n - 2) * sp.eye(9) + s * (u * step + sp.conjugate(u) * step.T)
        assert _mat_zero(E - closed)


def test_the_effective_family_tables() -> None:
    """Each table's effective family table, exactly, with s = 1/sqrt2 and u the phase:
        family   singlet (1, s u)    average (1, s u)
        joint    singlet (1, s u)    average (1, 0)          Q = 1/3
        both     singlet (1, s u)    average (1, s u/2)      |c|/d = s/2, Q = 5/12
        nine     singlet (7, s u)    |c|/d = s/7, Q = 50/147; its average is no circulant
    On the colour singlet moving through colour adds nothing to |c|/d: it is 1/sqrt2 in family, joint and both."""
    g, u = _sym_phase()
    s = K.half_share()
    want = {("family", "singlet"): (1, s * u), ("family", "average"): (1, s * u),
            ("joint", "singlet"): (1, s * u), ("joint", "average"): (1, 0),
            ("both", "singlet"): (1, s * u), ("both", "average"): (1, s * u / 2),
            ("nine", "singlet"): (7, s * u)}
    for (name, view), (d, c) in want.items():
        T = CT.effective(CT.table_at("down", name, g), "down", view)
        assert _mat_zero(T - K.circulant(d, c)), (name, view)
    assert not CT.is_circulant(CT.effective(CT.table_at("down", "nine", g), "down", "average"))
    q = {name_view: CT.q_of_parts(d, c) for name_view, (d, c) in want.items()}
    assert q[("joint", "singlet")] == q[("family", "singlet")] == Fraction(2, 3)
    assert q[("joint", "average")] == Fraction(1, 3)
    assert q[("both", "average")] == Fraction(5, 12)
    assert q[("nine", "singlet")] == Fraction(50, 147)


def test_the_rise_of_c_over_d_through_colour() -> None:
    """|c|/d on the colour singlet against the leptons' 1/sqrt2: the rise is exactly zero for family, joint and both,
    and nine lowers it to s/7; on the average joint gives 0 and both s/2."""
    rise = CT.rise_over_leptons()
    s = K.half_share()
    assert all(_zero(rise[(n, "singlet")]) for n in ("family", "joint", "both"))
    assert _zero(rise[("nine", "singlet")] - (s / 7 - s))
    assert _zero(rise[("joint", "average")] + s) and _zero(rise[("both", "average")] + s / 2)


def test_the_half_share_caps_c_over_d_on_the_singlet() -> None:
    """For the mean of the events round the three family-moving steps P C^b, each at its own phase u_b, the singlet's
    circulant is d = 1, c = s (u_0 + u_1 + u_2)/3: |c|/d <= s, with equality only when the three phases agree. A
    colour-only step 1 (x) C at phase v adds 1 + 2 s Re v to the singlet's staying part and nothing to its moving part."""
    a, b, e = sp.symbols("a b e", real=True)
    us = [K.spiral_exact(x / alphabet.turn_exact()) for x in (a, b, e)]
    s = K.half_share()
    T = sum((CT.events_table(sp.kronecker_product(K.family_cycle(), CT.colour_cycle() ** k), x)
             for k, x in enumerate((a, b, e))), sp.zeros(9, 9)) / 3
    assert _mat_zero(CT.effective(T, "down", "singlet") - K.circulant(1, s * sum(us) / 3))
    v = K.spiral_exact(a / alphabet.turn_exact())
    Tc = CT.events_table(CT.colour_step("down"), a)
    assert _mat_zero(CT.effective(Tc, "down", "singlet") - (1 + s * (v + sp.conjugate(v))) * sp.eye(3))


# ---- F3: the phase -------------------------------------------------------------------------------------------------

def test_the_phase_rules() -> None:
    """tick: the side product sigma_e sigma_o at the sector's side |u| (run 2609); shared: times 1/(clocks the joint
    step advances), 1/2 for the quarks (family and colour), 1 for the leptons; rolling: times (rolling steps of one
    family loop)/(steps of the cell's own orbit), 5/15 for the quarks, 5/5 for the leptons. Exact:
        down  650/2601, 325/2601, 650/7803      up  546/2209, 273/2209, 182/2209      leptons 2/9 in all three."""
    want = {"down": (Fraction(650, 2601), Fraction(325, 2601), Fraction(650, 7803)),
            "up": (Fraction(546, 2209), Fraction(273, 2209), Fraction(182, 2209)),
            "leptons": (Fraction(2, 9),) * 3}
    for sector, ds in want.items():
        assert tuple(CT.phase(sector, rule) for rule in CT.PHASES) == ds
    assert CT.clocks_advanced("down") == 2 and CT.clocks_advanced("leptons") == 1


def test_the_joint_singlet_carries_the_whole_joint_phase() -> None:
    """A phase u_f u_c on the joint step (u_f for the family, u_c for the colour) shows on the singlet as the family
    phase u_f u_c: on the colour singlet C is 1, so the colour's share of the angle is not set aside there."""
    a, b = sp.symbols("a b", real=True)
    s = K.half_share()
    J = CT.joint_step("down")
    T = CT.events_table(J, a + b)
    uf, uc = (K.spiral_exact(x / alphabet.turn_exact()) for x in (a, b))
    assert _mat_zero(CT.effective(T, "down", "singlet") - K.circulant(1, s * uf * uc))


# ---- F4: the leptons ------------------------------------------------------------------------------------------------

def test_every_construction_gives_back_the_lepton_table() -> None:
    """Without colour (three cells), every table (family, joint, both, nine) and every phase rule gives koide_table's
    lepton table exactly."""
    ref = K.table("leptons")
    for name in CT.TABLES:
        for rule in CT.PHASES:
            T = CT.table("leptons", name, rule)
            assert _mat_zero(CT.effective(T, "leptons", "singlet") - ref), (name, rule)


# ---- F5: the masses -------------------------------------------------------------------------------------------------

def test_the_masses_follow_koides_form() -> None:
    """Every (table, phase, view) whose effective table is a circulant with c != 0 has Koide's form at r = sqrt2 |c|/d
    and Brannen's phase arg c (the sector's phase under the rule); Q = 2/3 on the singlet for family, joint, both at
    every phase rule."""
    for sector in CT.QUARKS:
        for name in CT.TABLES:
            for rule in CT.PHASES:
                for view in CT.VIEWS:
                    row = CT.grid(sector)[(name, rule, view)]
                    if row["circulant"] and row["rho"] > 0:
                        assert abs(row["r"] - math.sqrt(2) * row["rho"]) < 1e-9
                        assert abs(row["delta"] - float(CT.phase(sector, rule))) < 1e-9
                    if view == "singlet" and name != "nine":
                        assert abs(row["Q"] - 2 / 3) < 1e-12


# ---- F6: the clock of two ------------------------------------------------------------------------------------------

def test_the_clock_of_two_is_the_reflection_in_the_w_root() -> None:
    """w^HALF (the clock of two alone) negates exactly the two W roots and fixes 126 roots, among them every
    right-handed root (u, d, e and their conjugates); it exchanges each quark doublet's two members,
    Q_u(j, c) <-> Q_d(j, c), keeping family and colour."""
    census = CT.two_clock_census()
    assert CT.negated_names() == {"W": 2}
    assert sum(v for (name, fixed), v in census.items() if fixed) == 126
    for name in ("u", "d", "e", "u^c", "d^c", "e^c"):
        assert (name, False) not in census
    assert CT.swaps_doublet_members()


def test_the_hand_lives_on_the_clock_of_five() -> None:
    """The hand h(a, b) = <a, (w - w^-1) b> on every entry of the three Dirac tables, split by the tick's clocks
    (projectors sum_t c_d(t) w^t/DAY, d = 1, 2, 3, 5): the clock of two gives exactly nothing (w = w^-1 = -1 there),
    and so do the steady line and the clock of three; the whole hand, the up quarks' antisymmetry with it, is the clock
    of five's."""
    assert CT.projectors_sum_to_one()
    for sector in CT.SECTORS:
        parts = CT.table_hand_parts(sector)
        full = CT.table_hands(sector)
        assert all(v == 0 for d in (1, 2, 3) for v in parts[d].values())
        assert parts[5] == full
    up = CT.table_hands("up")
    assert all(up[(i, j)] == -up[(j, i)] for (i, j) in up)


def test_the_lifted_clock_of_two_has_up_even_and_down_odd() -> None:
    """The lifted tick's w^HALF is an involution on the 240 root vectors; on the fixed roots its sign is +1 on every
    u and u^c (and the ring and the gluons) and -1 on every d, d^c, e and e^c: the right-handed up quarks are its even
    mode, the right-handed down quarks and charged leptons its odd mode, at every family and colour."""
    assert CT.lifted_two_is_an_involution()
    signs = CT.fixed_root_signs()
    assert signs["u"] == signs["u^c"] == {1}
    assert signs["d"] == signs["d^c"] == signs["e"] == signs["e^c"] == {-1}


def test_each_dirac_row_joins_one_mode_of_the_doublet() -> None:
    """The day is unchanged by the lifted clock of two; its odd ticks are the clock of two's image of its even ticks.
    The package's Dirac table sits on the even ticks (the odd ticks give nothing there); the odd ticks put the same
    entries, signed, on the doublet's other member. So each right-handed row joins one mode of the doublet pair: the
    row's own sign under the clock of two (up +1, down and leptons -1)."""
    assert CT.day_is_two_invariant()
    for sector in CT.SECTORS:
        even, odd = CT.dirac_tables_by_parity(sector)
        assert np.allclose(odd, 0) and np.allclose(even, CT.dirac_block(sector))
        assert CT.row_mode_sign(sector) == {"leptons": -1, "down": -1, "up": 1}[sector]


def test_the_root_table_is_not_a_step_of_the_clock_of_two() -> None:
    """Why sqrt m. The clock of two fixes every right-handed root, so a Dirac join (doublet to singlet) is no step of
    it; the doublet's pair is where it acts, as sigma_x in the basis (q, sign q') of the two members, and the event of
    two at u = 1 is s (sigma_z + sigma_x), the half-share mean of staying and that swap. Run 2609's sqrt m table squared
    has Q = 2/3, the Dirac table's masses Q = 1/2: the events table is not the square root of M M^dag."""
    for sector in CT.QUARKS:
        assert CT.two_on_doublet_pair(sector) == sp.Matrix([[0, 1], [1, 0]])
    s = K.half_share()
    assert K.event_of_two(1) == s * (sp.Matrix([[1, 0], [0, -1]]) + sp.Matrix([[0, 1], [1, 0]]))
    for sector in CT.SECTORS:
        assert abs(CT.dirac_q(sector) - 1 / 2) < 1e-6          # a float zero mass under a square root
        assert abs(K.koide_q_of_masses(K.masses(sector)) - 2 / 3) < 1e-12


def test_the_minus_one_is_not_the_clock_of_two() -> None:
    """The Dirac tables' cycle invariant chi = -1 in all three sectors, while the clock of two's sign on their rows is
    +1 (up) and -1 (down, leptons): chi does not follow it. chi is unchanged by any sign on rows and columns, and on the
    doublet's mode each table is sqrt2 times itself: up and down keep one phase and one |c|/d."""
    for sector in CT.SECTORS:
        M = CT.dirac_block(sector)
        Mm = CT.mode_table(sector)
        assert abs(CT.chi(M) + 1) < 1e-12 and abs(CT.chi(Mm) + 1) < 1e-12
        assert np.allclose(Mm, math.sqrt(2) * M)


def test_the_measured_asks_are_a_guide_only() -> None:
    """The (|c|/d, delta) the measured triples ask at one scale (koide_table.measured_demand), kept beside the grid as
    a guide: no table reads them."""
    asks = CT.asks()
    assert set(asks) == {"down", "minus_down", "up", "minus_up"}
    assert all(0 < r < 1 and 0 < d < alphabet.turn() / 6 for r, d in asks.values())


# ---- the targets -----------------------------------------------------------------------------------------------------

def _ratio_target(sector: str) -> None:
    (branch,) = [b for b in CT.BRANCHES[sector] if not b.startswith("minus")]
    meas = CT.one_scale_ratios(branch)
    hits = []
    for name in CT.TABLES:
        for rule in CT.PHASES:
            row = CT.grid(sector)[(name, rule, "singlet")]
            hits.append(all(abs(p - m) <= N_SIGMA * e for p, (m, e) in zip(row["ratios"], meas)))
    assert any(hits)


@expected_failure("on the colour singlet every table that keeps colour triplets has |c|/d = 1/sqrt2 (Q = 2/3, r = 1), "
                  "the down quarks ask |c|/d = 0.78 at one scale; the phases 0.250, 0.125, 0.083 against an ask of 0.105")
def test_T1_the_down_quark_ratios() -> None:
    """Target (PDG, run to one scale): m_s/m_d and m_b/m_s from a table the package builds on the nine cells (any
    table, any phase rule, the colour singlet), each within two errors."""
    _ratio_target("down")


@expected_failure("on the colour singlet every table that keeps colour triplets has |c|/d = 1/sqrt2 (Q = 2/3, r = 1), "
                  "the up quarks ask |c|/d = 0.90 at one scale; the phases 0.247, 0.124, 0.082 against an ask of 0.061")
def test_T2_the_up_quark_ratios() -> None:
    """Target (PDG, run to one scale): m_c/m_u and m_t/m_c from a table the package builds on the nine cells (any
    table, any phase rule, the colour singlet), each within two errors."""
    _ratio_target("up")


@expected_failure("Q = 2/3 on the colour singlet for family, joint and both (50/147 for nine); the quarks' Q at one "
                  "scale is about 0.74 (down) and 0.87 (up)")
def test_T3_the_quarks_koide_q() -> None:
    """Target (PDG, run to one scale): Koide's Q of the down quarks and of the up quarks, each within two errors, from
    a table the package builds on the nine cells (any table, any phase rule, the colour singlet)."""
    for sector in CT.QUARKS:
        hits = []
        for branch in CT.BRANCHES[sector]:
            t = QA.triple(branch, "common")
            q_err = 2 * t.r * t.r_err / 3
            for name in CT.TABLES:
                for rule in CT.PHASES:
                    hits.append(abs(CT.grid(sector)[(name, rule, "singlet")]["Q"] - t.Q) <= N_SIGMA * q_err)
        assert any(hits)


def test_T4_the_leptons_unchanged() -> None:
    """Target (run 2609, PDG within 1e-3 there): every construction, with no colour, gives run 2609's m_mu/m_e and
    m_tau/m_mu to 1e-5 (relative): colour does not spoil the leptons."""
    e, mu, tau = K.masses("leptons")
    ref = (mu / e, tau / mu)
    for name in CT.TABLES:
        for rule in CT.PHASES:
            m1, m2, m3 = CT.masses("leptons", name, rule, "singlet")
            for p, q in zip((m2 / m1, m3 / m2), ref):
                assert abs(p / q - 1) < 1e-5


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
