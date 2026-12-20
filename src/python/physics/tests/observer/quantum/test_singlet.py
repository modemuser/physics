"""Tests for physics.observer.quantum.singlet: the singlet's correlation -a.b read at a meeting (run 2220, CRY-2037).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that
   asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

The chapter. The target is Bell's (1964): two spin-1/2 in the singlet, read along unit directions a and b of space,
give the outcomes x, y = +-1 with

    P(x, y | a, b) = (1 - x y a.b)/4,     E(a, b) = sum x y P = -a.b,     P(x | a) = 1/2,

and CHSH reaches Tsirelson's 2 sqrt2. Stated on the package's own objects: two chronons (alphabet's quaternions), the
event of two's difference channel at their meeting, the modem's Hopf square h(q) = Im(conj(q) e_x q) as the reading
direction, and Born's rule as a quadratic form (observer.quantum.born). The facts beside it: the difference channel is the
singlet and singles out no direction; the reading chronon's Hopf square is the direction; without the one i the
direction e_y is dead (CRY-2037 H); and the rebit's cos 2(a - b) (quantum.correlation, CRY-100) is the same law on the
great circle through e_x and e_z, the polarisation angle a being the sphere angle 2a.

Run: python -m physics.tests.observer.quantum.test_singlet
"""
from __future__ import annotations

import math
import sys

import numpy as np

from physics.math import alphabet
from physics import config
from physics.observer import quantum
from physics.observer.quantum import singlet as S
from physics.tests.targets import run_module


def _unit(rng: np.random.Generator) -> np.ndarray:
    v = rng.normal(size=3)
    return v / np.linalg.norm(v)


def test_the_singlets_correlation_is_minus_a_dot_b() -> None:
    """Target (Bell 1964): for unit directions a, b of space the singlet gives P(x, y | a, b) = (1 - x y a.b)/4,
    E(a, b) = -a.b and marginals 1/2, for every pair of directions, here read from the package's pair at a meeting
    (CRY-2037)."""
    rng = np.random.default_rng(2220)
    for _ in range(200):
        a, b = _unit(rng), _unit(rng)
        P = S.joint(a, b)
        for x in (1, -1):
            for y in (1, -1):
                assert abs(P[(x, y)] - (1 - x * y * float(a @ b)) / 4) < 1e-12, (a, b, x, y)
            assert abs(P[(x, 1)] + P[(x, -1)] - 1 / 2) < 1e-12
            assert abs(P[(1, x)] + P[(-1, x)] - 1 / 2) < 1e-12
        assert abs(S.correlation(a, b) + float(a @ b)) < 1e-12


def test_chsh_reaches_tsirelsons_bound_on_the_singlet() -> None:
    """Target (Tsirelson 1980, reached by Aspect and since): with a, a' along e_x, e_z and b, b' between them the
    singlet's CHSH sum is 2 sqrt2 in size (CRY-2037; the bound itself is CRY-097's Lean lemma)."""
    ex, ez = np.array([1.0, 0.0, 0.0]), np.array([0.0, 0.0, 1.0])
    b, b2 = -(ex + ez) / math.sqrt(2), -(ex - ez) / math.sqrt(2)
    s = S.correlation(ex, b) + S.correlation(ex, b2) + S.correlation(ez, b) - S.correlation(ez, b2)
    assert abs(abs(s) - 2 * math.sqrt(2)) < 1e-12


def test_the_difference_channel_is_the_singlet_and_turns_with_no_direction() -> None:
    """Fact (CRY-2037 A): the event of two's difference channel on two chronons, (q1 x q2 - q2 x q1)/sqrt2, kept by the
    one i, is the package's pair; turning both chronons by one unit chronon g (q -> q conj g, the sphere turned by
    g . g^-1) leaves it as it is, so the law depends on a.b alone; and it is antisymmetric under the swap."""
    pair = S.pair()
    assert abs(float(pair @ pair) - 1) < 1e-12
    d = S.difference(alphabet.CHRONON_UNITS[0], alphabet.CHRONON_UNITS[2])
    kept = d - np.kron(S.left(alphabet.CHRONON_UNITS[1]), S.left(alphabet.CHRONON_UNITS[1])) @ d
    assert np.abs(kept / np.linalg.norm(kept) - pair).max() < 1e-12
    rng = np.random.default_rng(1)
    for _ in range(20):
        g = rng.normal(size=4)
        g = g / np.linalg.norm(g)
        U = S.turn(g)
        assert np.abs(np.kron(U, U) @ pair - pair).max() < 1e-12
    swap = np.zeros((16, 16))
    for i in range(4):
        for j in range(4):
            swap[4 * i + j, 4 * j + i] = 1
    assert np.abs(swap @ pair + pair).max() < 1e-12


def test_the_reading_chronon_has_the_direction_as_its_hopf_square() -> None:
    """Fact (CRY-2037 B, C): the reading along n is a symmetric involution A_n = -L(e_x) R(n) of the chronon's four
    numbers, with <q, A_n q> = h(q).n for the Hopf square h(q) = Im(conj(q) e_x q); h's e_x part is the modem's
    u = omega - alpha (omega = q0^2 + q1^2, alpha = q2^2 + q3^2, the complex form's two parts); a turn of the chronon by
    g turns h by g . g^-1, so a sphere turn by an angle is a chronon turn by half that angle."""
    rng = np.random.default_rng(3)
    for _ in range(20):
        n = _unit(rng)
        A = S.reading(n)
        assert np.abs(A - A.T).max() < 1e-12 and np.abs(A @ A - np.eye(4)).max() < 1e-12
        q = rng.normal(size=4)
        assert abs(float(q @ A @ q) - float(np.array(S.hopf(q)) @ n)) < 1e-12
        h = S.hopf(q)
        omega, alpha = q[0] ** 2 + q[1] ** 2, q[2] ** 2 + q[3] ** 2
        assert abs(h[0] - (omega - alpha)) < 1e-12
        assert abs(sum(t * t for t in h) - float(q @ q) ** 2) < 1e-12
    # exact on whole numbers: h(1) = e_x, h(e_y) = -e_x
    assert S.hopf((1, 0, 0, 0)) == (1, 0, 0) and S.hopf((0, 0, 1, 0)) == (-1, 0, 0)


def test_the_meeting_share_is_the_hopf_squares_dot_product() -> None:
    """Fact, exact (sympy polynomial identity, CRY-2037 D): for any two chronons, the share the pair gives at a meeting
    is |<q_A x q_B, pair>|^2 = (|q_A|^2 |q_B|^2 - h(q_A).h(q_B))/4; with h = x a and y b this is (1 - x y a.b)/4."""
    import sympy as sp
    qa, qb = sp.symbols("a0:4", real=True), sp.symbols("b0:4", real=True)
    share = S.meeting_share(qa, qb)
    ha, hb = S.hopf(qa), S.hopf(qb)
    na, nb = sum(t * t for t in qa), sum(t * t for t in qb)
    assert sp.expand(share - (na * nb - sum(x * y for x, y in zip(ha, hb))) / 4) == 0


def test_without_the_one_i_the_direction_e_y_is_dead() -> None:
    """Fact (CRY-2037 H): the difference channel over the real numbers alone, without the one i (config one_i), reads
    E(a, b) = -a_x b_x - a_z b_z: the direction e_y, the one off the chronons 1, e_y's real circle, gives nothing."""
    rng = np.random.default_rng(4)
    with config.override(one_i=False):
        for _ in range(20):
            a, b = _unit(rng), _unit(rng)
            assert abs(S.correlation(a, b) + a[0] * b[0] + a[2] * b[2]) < 1e-12
    assert config.get("one_i") is True


def test_a_mirror_at_the_far_end_turns_the_sign_of_e_y() -> None:
    """Fact (CRY-2037 put-in 1): the law -a.b needs the same turn of axes at both ends (config
    reading_direction_is_hopf_image); with a mirror at the far end it reads -a_x b_x + a_y b_y - a_z b_z."""
    rng = np.random.default_rng(5)
    with config.override(reading_direction_is_hopf_image="a mirror at the far end"):
        for _ in range(20):
            a, b = _unit(rng), _unit(rng)
            assert abs(S.correlation(a, b) + a[0] * b[0] - a[1] * b[1] + a[2] * b[2]) < 1e-12


def test_the_rebits_cos_2_a_minus_b_is_the_singlet_at_twice_the_angle() -> None:
    """Fact (CRY-2037 F, CRY-100): the rebit (quantum.A, quantum.PSI) lives on the chronons 1 and e_y. Its observable
    A(a) is the reading along n(a) = cos 2a e_x + sin 2a e_z: a polarisation angle a is a spin direction at 2a (the
    Hopf square doubles the angle). Its pair PSI is the difference channel with A's chronon turned by the half turn
    J = R(e_y). So the rebit's correlation cos 2(a - b) is the singlet's law: -n(a').n(b) with n(a') the half turn of
    n(a) about e_y, and the singlet read at n(a), n(b) gives -cos 2(a - b)."""
    span = [0, 2]                                        # the chronons 1 and e_y: the rebit's real plane
    on = lambda M: M[np.ix_(span, span)]
    J = on(S.right(alphabet.CHRONON_UNITS[2]))
    assert np.abs(J - quantum.J).max() == 0
    D = S.difference(alphabet.CHRONON_UNITS[0], alphabet.CHRONON_UNITS[2]).reshape(4, 4)[np.ix_(span, span)].ravel()
    assert np.abs(np.kron(J, np.eye(2)) @ D - quantum.PSI).max() < 1e-12
    half = alphabet.half_turn()
    for a in np.linspace(0, half, 7):
        n = np.array([math.cos(2 * a), 0.0, math.sin(2 * a)])
        assert np.abs(on(S.reading(n)) - quantum.A(a)).max() < 1e-12
    for a, b in ((0.0, half / 8), (half / 5, -half / 3), (0.3, 1.1)):
        na = np.array([math.cos(2 * a), 0.0, math.sin(2 * a)])
        nb = np.array([math.cos(2 * b), 0.0, math.sin(2 * b)])
        flipped = np.array([-na[0], na[1], -na[2]])       # J's half turn about e_y
        assert abs(quantum.correlation(a, b) - math.cos(2 * (a - b))) < 1e-12
        assert abs(quantum.correlation(a, b) - S.correlation(flipped, nb)) < 1e-12
        assert abs(S.correlation(na, nb) + math.cos(2 * (a - b))) < 1e-12


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
