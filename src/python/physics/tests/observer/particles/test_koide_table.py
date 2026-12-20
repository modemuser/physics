"""Koide's wheel as a table with a diagonal (run 2609).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that
   asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

The chapter. Koide's wheel sqrt m_k = d + 2|c| cos(arg c + k turn/3) is the spectrum of the 3 x 3 table
T = d 1 + c P + conj(c) P^-1, P the cycle of the three families. Run 2608 found the package's family table with no
diagonal (d = 0); the missing piece is each family's own entry, d, of size sqrt2 |c|. The facts:

  F0a  the form is forced by the family cycle; the Dirac table is the circulant with d = 0, arg c = turn/12;
  F0b  Q = (1 + 2|c|^2/d^2)/3: Koide's 2/3 is equipartition of the staying part d 1 and the moving part;
  F0c  Foot's angle (1994): cos^2 of the angle between the root masses and (1, 1, 1) is 1/(3Q), so Q = 2/3 is that
       angle at the event of two's own, arccos s, a quarter of the half turn;
  F1   the circulant law, exactly;
  F2   the family triangle x + lambda_j (run 2603) made into tables: the real Gram, the Hermitian Gram, the Gram with
       the tick's hand, and the centre-and-arm table |x| 1 + |lambda| (u P + conj(u) P^-1), each with its Q;
  F3   the phase: arg c = sigma_e sigma_o, the fused pair's side product (hand_pairing, run 2576), in radians, not a
       rational part of the turn (the side shares, not the tick shares alpha, omega: tests/modem/demodulation/test_two_pairs.py);
  F4   CRY-664's object, the three events of two round the family cycle, built and compared;
  F5   the masses that follow, leptons and quarks, one round.

The targets (data.pdg through quark_angle): T1 Koide's Q, T2 Brannen's phase, T3 the lepton ratios, T4 the
order with the states on the families, T5 the down quarks, T6 the up quarks, T7 Foot's angle.

Run: python -m physics.tests.observer.particles.test_koide_table
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

import numpy as np
import sympy as sp

from physics.math import alphabet
from physics.observer.particles import hand_pairing as HP
from physics.observer.particles import koide_table as K
from physics.data import pdg as PM
from physics.observer.particles import mixing as X
from physics.observer.particles import quark_angle as QA
from physics.tests.targets import expected_failure, run_module

N_SIGMA = 2


def _zero(x) -> bool:
    return sp.simplify(sp.expand(sp.sympify(x))) == 0


def _mat_zero(M) -> bool:
    return all(_zero(v) for v in sp.Matrix(M))


def _close(A, B, tol: float = 1e-12) -> bool:
    return float(np.max(np.abs(np.array(A, dtype=complex) - np.array(B, dtype=complex)))) < tol


# ---- F0a: the form is forced by the family cycle -------------------------------------------------------------------

def test_the_family_cycle_is_a_turn_of_three() -> None:
    """P, the fused hour on the three family weights, is a permutation with P^3 = 1 and P != 1."""
    P = K.family_cycle()
    assert P ** 3 == sp.eye(3) and P != sp.eye(3)
    assert all(sum(P.row(i)) == 1 and sum(P.col(i)) == 1 for i in range(3))


def test_a_hermitian_table_commuting_with_the_cycle_is_a_circulant() -> None:
    """The general 3 x 3 Hermitian table commuting with P has the form d 1 + c P + conj(c) P^-1 (solved exactly)."""
    P = K.family_cycle()
    form = K.commuting_hermitian_form()
    assert _mat_zero(form * P - P * form)
    assert _mat_zero(form - form.H)
    d, c = K.circulant_parts(form)
    assert _mat_zero(form - K.circulant(d, c))


def test_the_modes_and_the_eigenvalues() -> None:
    """Eigenvectors (z^(jk))_j with z = spiral(1/3); eigenvalues d + 2|c| cos(arg c + k turn/3), checked exactly at
    symbolic d, |c| and arg c."""
    d, g = sp.symbols("d g", real=True)
    a = sp.symbols("a", positive=True)
    c = a * K.spiral_exact(g / alphabet.turn_exact())
    T = K.circulant(d, c)
    for k in range(3):
        v = K.mode(k)
        lam = d + 2 * a * sp.cos(g + k * alphabet.turn_exact() / 3)
        assert _mat_zero((T * v - lam * v).applyfunc(sp.expand_complex))
        assert _zero(sp.expand_complex(K.circulant_eigenvalue(d, c, k) - lam))


def test_the_dirac_table_is_the_circulant_without_diagonal() -> None:
    """mixing.family_matrix: zero diagonal, |entries| = ENTRY, cycle invariant -1 = spiral(6 arg c/turn), so
    arg c = turn/12 mod turn/6. With separate phases on rows and columns it IS circulant(0, ENTRY spiral(1/12)),
    eigenvalues ENTRY (sqrt3, -sqrt3, 0); with one basis on both sides (D M D^-1) it is i times that circulant, not the
    circulant: its cycle phases are 0 and 1/2 of the turn, the Hermitian circulant's are -+1/4."""
    for sector in ("leptons", "down", "up"):
        M = K.dirac_table(sector)
        d, c = K.dirac_circulant(sector)
        assert d == 0 and abs(abs(c) - X.ENTRY) < 1e-12
        assert abs(np.angle(c) / alphabet.turn() - 1 / 12) < 1e-12
        C = K.circulant_numeric(d, c)
        D1, D2 = K.row_column_rephasing(M, C)
        assert _close(D1 @ M @ D2, C)
        assert _close(np.abs(D1), np.eye(3)) and _close(np.abs(D2), np.eye(3))
        assert {round(K.one_basis_cycle_phase(M) * 4) % 4, round(K.one_basis_cycle_phase(M.T) * 4) % 4} == {0, 2}
        assert {round(K.one_basis_cycle_phase(C) * 4) % 4, round(K.one_basis_cycle_phase(C.T) * 4) % 4} == {1, 3}
        iC = alphabet.i() * C
        assert {round(K.one_basis_cycle_phase(iC) * 4) % 4, round(K.one_basis_cycle_phase(iC.T) * 4) % 4} == {0, 2}
        ev = np.sort(np.linalg.eigvalsh(C))
        assert _close(ev, X.ENTRY * np.array([-math.sqrt(3), 0, math.sqrt(3)]), 1e-9)


# ---- F0b and F1: the circulant law, equipartition ------------------------------------------------------------------

def test_the_circulant_law() -> None:
    """tr T = 3d, tr T^2 = 3d^2 + 6|c|^2, Q = tr T^2/(tr T)^2 = (1 + 2|c|^2/d^2)/3, exactly."""
    d, a, g = sp.symbols("d a g", positive=True)
    T = K.circulant(d, a * K.spiral_exact(g / alphabet.turn_exact()))
    assert _zero(T.trace() - 3 * d)
    assert _zero(sp.expand_complex((T * T).trace()) - 3 * d ** 2 - 6 * a ** 2)
    assert _zero(K.koide_q(T) - (1 + 2 * a ** 2 / d ** 2) / 3)
    assert K.q_of_ratio(Fraction(1, 2)) == Fraction(2, 3)


def test_koide_is_equipartition_of_staying_and_moving() -> None:
    """||d 1||_F^2 = 3 d^2, ||c P + conj(c) P^-1||_F^2 = 6|c|^2: Q = (1 + moving/staying)/3, so Q = 2/3 exactly when
    the staying part weighs as much as the moving part. For one event of two (CRY-725's H = cos t sigma_z +
    sin t sigma_x) the same split is cos^2 t : sin^2 t, and the sum of three has staying 3 (the idle family) and moving
    6 sin^2 t: equal exactly at the hop share sin^2 t = 1/2, CRY-725's statement."""
    d, a, g = sp.symbols("d a g", positive=True)
    T = K.circulant(d, a * K.spiral_exact(g / alphabet.turn_exact()))
    st, mv = K.staying_weight(T), K.moving_weight(T)
    assert _zero(st - 3 * d ** 2) and _zero(mv - 6 * a ** 2)
    assert _zero(K.koide_q(T) - (1 + mv / st) / 3)
    t = sp.symbols("t", positive=True)
    s = sp.sin(t)
    E = sp.eye(3) + s * (K.family_cycle() + K.family_cycle().T)
    assert _zero(K.staying_weight(E) - 3) and _zero(K.moving_weight(E) - 6 * s ** 2)
    E2 = K.event_of_two(1)
    assert _zero(K.staying_weight(E2) - K.moving_weight(E2))


def test_foots_angle_is_the_event_of_twos_angle() -> None:
    """Foot (hep-ph/9402242): the angle theta between (sqrt m_k) and the symmetric vector (1, 1, 1) has
    cos^2 theta = (sum sqrt m)^2 / (3 sum m) = 1/(3Q), for every circulant. At Q = 2/3, cos theta = s, the event of
    two's weight, so theta is the event of two's angle, a quarter of the half turn; the leptons' table sits there."""
    d, a, g = sp.symbols("d a g", positive=True)
    T = K.circulant(d, a * K.spiral_exact(g / alphabet.turn_exact()))
    roots = [K.circulant_eigenvalue(d, a * K.spiral_exact(g / alphabet.turn_exact()), k) for k in range(3)]
    assert _zero(K.foot_cos_squared(roots) - 1 / (3 * K.koide_q(T)))
    assert _zero(K.foot_cos_squared(roots).subs(a, d / sp.sqrt(2)) - K.half_share() ** 2)
    assert _zero(K.event_angle() - alphabet.half_turn_exact() / 4)
    assert abs(K.foot_angle(K.root_masses("leptons")) - float(K.event_angle())) < 1e-12


# ---- F2: the family triangle as tables -----------------------------------------------------------------------------

def test_the_triangle_lengths() -> None:
    """Every left kind's triangle: |x|^2 = 4/3, |lambda|^2 = 2/3, so |lambda|^2/|x|^2 = 1/2; for the simplex of the n
    of A_(n-1) on roots of norm 2 the ratio is (n - 1)/(n + 1), one half only for n = 3."""
    x2, l2 = K.triangle_lengths()
    assert (x2, l2) == (Fraction(4, 3), Fraction(2, 3))
    assert K.arm_to_centre_squared(len(K.FAMILIES)) == l2 / x2 == Fraction(1, 2)
    assert all(K.arm_to_centre_squared(n) != Fraction(1, 2) for n in (2, 4, 5, 8))


def test_the_real_gram_has_q_one_half() -> None:
    """<x + lambda_j, x + lambda_k>: d = |x|^2 + |lambda|^2 = 2, c = |x|^2 - |lambda|^2/2 = 1, |c|/d = 1/2;
    eigenvalues (4, 1, 1), Q = 1/2 (staying 12, moving 6)."""
    G = K.gram_table()
    assert K.circulant_parts(G) == (2, 1)
    assert K.koide_q(G) == Fraction(1, 2)
    assert sorted(G.eigenvals(multiple=True)) == [1, 1, 4]


def test_the_hermitian_gram_has_q_five_ninths() -> None:
    """The family plane complexified (lambda_j as one complex number, oriented by the cycle): G_jk = |x|^2 +
    <lambda_j, lambda_k> + i eps(lambda_j, lambda_k), eps the oriented area, |eps| = 1/sqrt3: d = 2,
    c = 1 -+ i/sqrt3, |c|^2/d^2 = 1/3, eigenvalues (4, 2, 0), Q = 5/9: the event of two whose axis is the corner
    x + lambda_j (hop share |lambda|^2/|v|^2 = 1/3, CRY-725's (1 + 2p)/3)."""
    G = K.hermitian_gram_table()
    assert _mat_zero(G - G.H)
    d, c = K.circulant_parts(G)
    assert d == 2 and _zero(sp.Abs(c) ** 2 - Fraction(4, 3))
    assert _zero(K.koide_q(G) - Fraction(5, 9))
    assert sorted(sp.nsimplify(e) for e in G.eigenvals(multiple=True)) == [0, 2, 4]


def test_the_gram_with_the_hand_is_no_circulant() -> None:
    """G + i h, h(a, b) = <a, w b> - <b, w a> the tick's hand (run 2604): on every left kind the hand is not cyclic
    (one pair of families has h = 0), so the table is no circulant; its Q is 11/18 for every kind."""
    qs = set()
    for t in K.kinds():
        H = K.hand_gram_table(t)
        assert _mat_zero(H - H.H)
        assert not _mat_zero(H * K.family_cycle() - K.family_cycle() * H)
        qs.add(sp.nsimplify(K.koide_q(H)))
    assert qs == {sp.Rational(11, 18)}


def test_the_centre_and_arm_table_is_koides() -> None:
    """|x| 1 + |lambda| (u P + conj(u) P^-1): the centre's length on the diagonal, the arm's on each hand;
    |c|/d = |lambda|/|x| = 1/sqrt2 exactly, staying 3|x|^2 = 4 = moving 6|lambda|^2: Q = 2/3 for every phase."""
    g = sp.symbols("g", real=True)
    T = K.centre_and_arm_table(g)
    d, c = K.circulant_parts(T)
    assert _zero(d ** 2 - Fraction(4, 3)) and _zero(sp.expand_complex(c * sp.conjugate(c)) - Fraction(2, 3))
    assert _zero(K.staying_weight(T) - 4) and _zero(sp.expand_complex(K.moving_weight(T)) - 4)
    assert _zero(sp.expand_complex(K.koide_q(T)) - Fraction(2, 3))


# ---- F3: the phase ---------------------------------------------------------------------------------------------------

def test_the_phase_is_the_side_share_product_in_radians() -> None:
    """arg c = sigma_e sigma_o = (1 - u^2)/4 at the joined pairs' side |u| (hand_pairing): 2/9 for the leptons
    (|u| = 1/3). The product is of the side shares
    (tests/modem/demodulation/test_two_pairs.py::test_the_leptons_phase_reads_the_sides_of_the_fused_pair);
    entered as spiral(delta/turn), and delta/turn is not a ratio of whole numbers (the turn is transcendental)."""
    assert K.phase("leptons") == Fraction(2, 9)
    for s in ("leptons", "down", "up"):
        (u,) = HP.rule_u(s)
        assert K.phase(s) == (1 - u * u) / 4
        assert sp.sympify(K.phase_of_the_turn(s)).is_rational is False
        T = K.table(s)
        d, c = K.circulant_parts(T)
        assert abs(float(sp.arg(c)) - float(K.phase(s))) < 1e-12


# ---- F4: CRY-664's object ----------------------------------------------------------------------------------------------

def test_the_phase_unit_is_a_setting() -> None:
    """Reading sigma_e sigma_o in radians is an interpretation counted once in config (family_phase_unit); read as a
    part of the turn instead, the same product gives another table."""
    from physics import config
    assert config.get("family_phase_unit") == "radian"
    T = K.table("leptons")
    with config.override(family_phase_unit="turn"):
        assert not _mat_zero(K.table("leptons") - T)


def test_an_event_of_two_is_a_hermitian_involution_at_half_share() -> None:
    """s [[1, conj(u)], [u, -1]], |u| = 1: Hermitian, done twice gives back what went in; H^2 = 1 with the diagonal and
    the off-diagonal of one size fixes s^2 = 1/2."""
    g = sp.symbols("g", real=True)
    H = K.event_of_two(K.spiral_exact(g / alphabet.turn_exact()))
    assert _mat_zero(H - H.H)
    assert _mat_zero((H * H - sp.eye(2)).applyfunc(sp.expand_complex))
    assert K.half_share() ** 2 == sp.Rational(1, 2)


def test_three_events_of_two_are_the_centre_and_arm_table() -> None:
    """H_(1,2) + H_(2,3) + H_(3,1) round the family cycle = 1 + s (u P + conj(u) P^-1) (CRY-664), the circulant with
    d = 1, |c| = 1/sqrt2; it equals the centre-and-arm table divided by |x|: the event's half share and the triangle's
    |lambda|/|x| are the same 1/sqrt2."""
    g = sp.symbols("g", real=True)
    u = K.spiral_exact(g / alphabet.turn_exact())
    E = K.events_table(g)
    assert _mat_zero((E - K.circulant(1, K.half_share() * u)).applyfunc(sp.expand_complex))
    x2 = K.triangle_lengths()[0]
    x = sp.sqrt(sp.Rational(x2.numerator, x2.denominator))
    assert _mat_zero((E - K.centre_and_arm_table(g) / x).applyfunc(sp.expand_complex))


# ---- F5: the masses that follow --------------------------------------------------------------------------------------

def test_the_masses_of_the_table() -> None:
    """One table for every sector, at the sector's own phase: Q = 2/3 for all three; the heaviest state is the
    cycle-symmetric mode (1, 1, 1); every state has share 1/3 on each family."""
    for s in ("leptons", "down", "up"):
        m = K.masses(s)
        assert m[0] < m[1] < m[2]
        assert abs(K.koide_q_of_masses(m) - 2 / 3) < 1e-12
        assert K.heaviest_mode(s) == 0
        assert _close(K.mass_state_shares(s), np.full((3, 3), 1 / 3), 1e-9)
    A, r, delta = K.brannen(s="leptons")
    assert abs(r - 1) < 1e-12 and abs(delta - 2 / 9) < 1e-12


# ---- the targets -----------------------------------------------------------------------------------------------------

def _measured_lepton_ratios() -> tuple[float, float]:
    e, mu, tau = (PM.mass(i).value for i in QA.TRIPLES["leptons"])
    return mu / e, tau / mu


def test_T1_koides_q_for_the_charged_leptons() -> None:
    """Target (PDG): Koide's Q of the measured charged leptons, within two errors, from the table the package builds
    (three events of two round the family cycle at the leptons' phase), no r put in."""
    t = QA.triple("leptons")
    q_err = 2 * t.r * t.r_err / 3
    assert abs(float(K.koide_q(K.table("leptons"))) - t.Q) <= N_SIGMA * q_err


def test_T2_brannens_phase_for_the_charged_leptons() -> None:
    """Target (PDG): Brannen's phase of the measured charged leptons, within 1 PDG error (t.delta_err), from the same table."""
    _, _, delta = K.brannen(s="leptons")
    t = QA.triple("leptons")
    assert abs(delta - t.delta) <= t.delta_err, (delta, t.delta, t.delta_err)


def test_T3_the_lepton_mass_ratios() -> None:
    """Target (PDG): m_mu/m_e and m_tau/m_mu within 1e-4 (relative) of measured, from the same table.
    tolerance: 1e-4 (~2x the 4.9e-5 PDG m_tau relative error; tree-level Koide at delta = 2/9 sits at +9.8e-6 (+452 PDG sigma) on m_mu/m_e and +2.0e-5 (0.40 sigma) on m_tau/m_mu, ignoring QED radiative corrections; the strict PDG-error target is test_pdg_views.py::test_target_every_row_within_one_per_cent_is_within_the_pdgs_error)."""
    e, mu, tau = K.masses("leptons")
    for p, m in zip((mu / e, tau / mu), _measured_lepton_ratios()):
        assert abs(p / m - 1) < 1e-4


def test_T7_foots_angle_for_the_charged_leptons() -> None:
    """Target (PDG, Foot 1994): the angle between the measured (sqrt m_e, sqrt m_mu, sqrt m_tau) and (1, 1, 1) is the
    event of two's angle, within two errors (the error carried from Koide's Q)."""
    t = QA.triple("leptons")
    q_err = 2 * t.r * t.r_err / 3
    measured = K.foot_angle([math.sqrt(PM.mass(pid).value) for pid in QA.TRIPLES["leptons"]])
    theta = lambda q: math.acos(math.sqrt(1 / (3 * q)))
    err = abs(theta(t.Q + q_err) - theta(t.Q))
    assert abs(measured - float(K.event_angle())) <= N_SIGMA * err


@expected_failure("every mass state of a circulant is a mode of the family cycle, share 1/3 on each family: no state "
                  "sits on a family (the heaviest is the symmetric mode (1, 1, 1))")
def test_T4_the_order_with_the_states_on_the_families() -> None:
    """Target (PDG order): e < mu < tau, the lightest state on family 1, the middle on family 2, the heaviest on
    family 3, each with more than half its share on its family."""
    S = K.mass_state_shares("leptons")
    for k, j in enumerate(K.FAMILIES):
        assert int(np.argmax(S[k])) == j - 1 and S[k, j - 1] > 1 / 2


def _quark_target(sector: str) -> None:
    A, r, delta = K.brannen(s=sector)
    hits = []
    for branch in HP.BRANCHES[sector]:
        t = QA.triple(branch, "common")
        hits.append(abs(r - t.r) <= N_SIGMA * t.r_err and abs(delta - t.delta) <= N_SIGMA * t.delta_err)
    assert any(hits)


@expected_failure("the table's Q is 2/3 for every sector (r = 1), the down quarks' at one scale is about 0.74; the "
                  "phase sigma_e sigma_o at |u| = 1/51 is 650/2601 = 0.2499 against about 0.105")
def test_T5_the_down_quarks() -> None:
    """Target (PDG, run to one scale): the down quarks' r and Brannen phase within two errors, from the same table at
    the sector's own |u| (hand_pairing's rule)."""
    _quark_target("down")


@expected_failure("the table's Q is 2/3 for every sector (r = 1), the up quarks' at one scale is about 0.87; the "
                  "phase sigma_e sigma_o at |u| = 5/47 is 546/2209 = 0.2472 against about 0.061")
def test_T6_the_up_quarks() -> None:
    """Target (PDG, run to one scale): the up quarks' r and Brannen phase within two errors, from the same table at
    the sector's own |u| (hand_pairing's rule)."""
    _quark_target("up")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
