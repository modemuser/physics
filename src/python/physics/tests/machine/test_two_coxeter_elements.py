"""The tick and E8's own Coxeter element: two elements of order DAY, the same three clocks read two ways (run 2597).

The tick w = s_0 s_1 ... s_8 is E9's Coxeter element: the nine reflections of affine E8 once each (machine.tick). E8's
own Coxeter element c = s_1 ... s_8 is the eight reflections once each. Both have order DAY = 30; they are not
conjugate (CRY-1863; Lean, Physics/Tick/TwoThirtiesApart). The chapter:

  (a) w = s_theta c': the tick is E8's Coxeter element in the tick's own order times the reflection of E9's node;
  (b) w turns by the angles 0, 1/2, 1/3, 2/3 and the fifths; c by the units mod DAY; w's rings on the roots have the
      lengths 2, 3, 5, 6, 10, 15, DAY, c's are eight rings of a day; w^15 negates two roots, c^15 negates all;
  (c) w keeps hypercharge's direction (the forces' frame CS5 read with (2, 2, 2, -3, -3)), parallel to the day
      vector; c keeps no direction;
  (d) w's polynomial is Phi_1 Phi_2 Phi_3 Phi_5, Carter's class A4 + A2 + A1: conjugate in W(E8) to the product of
      the Coxeter elements of the hub's three arms; c's is Phi_30, the Coxeter class E8;
  (e) the Chinese remainder theorem, DAY = 2 x 3 x 5: w is the three clocks side by side (a sum of parts, plus the
      steady part), c is the three clocks multiplied (a tensor product): c is conjugate in GL_8(Z) to
      c_2 (x) c_3 (x) c_5 built from w's own clocks; c's angles are the sums of one angle of each of w's clocks,
      w's are their union; both are g = g^15 g^10 g^6, for w on three orthogonal parts, for c on all eight
      directions at once; the modem's carriers (Ramanujan's sums) read w on d = 1, 2, 3, 5 and c on d = 30 alone.

And the switch `tick_element` (config): "nine reflections" is the tick, "eight reflections" pipes the package
through c (machine.tick.tick_matrix reads it at call time).

Run: python -m physics.tests.machine.test_two_coxeter_elements
"""
from __future__ import annotations

import sys
from fractions import Fraction
from math import gcd

import numpy as np
import sympy as sp

from physics import config
from physics.math.e8 import CARTAN, I8, ROOTS, S, THETA, act, inner, matrix_order, orbits, word
from physics.machine import tick
from physics.math.e8 import orbits
from physics.modem.stack import levels
from physics.modem import readout
from physics.modem import day_sums
from physics.machine.tick import DAY, order_in_use

NINE, EIGHT = "nine reflections", "eight reflections"
X = sp.symbols("x")
CLOCKS = (2, 3, 5)                        # the primes of DAY


def _w() -> np.ndarray:
    with config.override(tick_element=NINE):
        return tick.tick_matrix()


def _c_prime() -> np.ndarray:
    """E8's Coxeter element in the tick's own order: the nine reflections with node 0 left out."""
    return word([k for k in order_in_use() if k != 0])


def _c() -> np.ndarray:
    """E8's Coxeter element in node order, s_1 first."""
    return word(range(1, 9))


def _charpoly(M: np.ndarray) -> sp.Poly:
    return sp.Matrix(M.tolist()).charpoly(X)


def _cyclotomic_parts(M: np.ndarray) -> dict[int, int]:
    """{n: m}: the characteristic polynomial is the product of Phi_n^m (raises if it is not a product of them)."""
    poly, out = _charpoly(M).as_expr(), {}
    for n in range(1, DAY + 1):
        phi = sp.cyclotomic_poly(n, X)
        while sp.rem(poly, phi, X) == 0:
            poly = sp.quo(poly, phi, X)
            out[n] = out.get(n, 0) + 1
    assert sp.simplify(poly - 1) == 0, poly
    return out


def _angles(M: np.ndarray) -> list[Fraction]:
    """The eigen-angles in fractions of a turn, with multiplicity, read exactly from the cyclotomic factors."""
    out: list[Fraction] = []
    for n, m in _cyclotomic_parts(M).items():
        out += [Fraction(j, n) for j in range(n) if gcd(j, n) == 1] * m
    return sorted(out)


def _phi_of(n: int, M: np.ndarray) -> np.ndarray:
    coeffs = sp.Poly(sp.cyclotomic_poly(n, X), X).all_coeffs()
    acc = np.zeros_like(M)
    for a in coeffs:
        acc = acc @ M + int(a) * np.eye(M.shape[0], dtype=np.int64)
    return acc


def _krylov(M: np.ndarray, v: np.ndarray, n: int) -> np.ndarray:
    cols = [np.asarray(v, dtype=np.int64)]
    for _ in range(n - 1):
        cols.append(M @ cols[-1])
    return np.array(cols).T


def _clock_block(w: np.ndarray, d: int) -> np.ndarray:
    """w on its clock d, as a whole-number matrix: w on Z[w] u, u = prod_(e != d) Phi_e(w) applied to a root."""
    P = I8.copy()
    for e in (1,) + CLOCKS:
        if e != d:
            P = _phi_of(e, w) @ P
    u = next(P @ np.array(r) for r in ROOTS if (P @ np.array(r)).any())
    deg = sp.degree(sp.cyclotomic_poly(d, X), X)
    K = sp.Matrix(_krylov(w, u, deg).tolist())
    B = (K.T * K).inv() * K.T * sp.Matrix(w.tolist()) * K
    assert all(x.is_integer for x in B)
    return np.array(B.tolist(), dtype=np.int64)


# ---- (a) ------------------------------------------------------------------------------------------------------------

def test_a_the_tick_is_e8s_coxeter_element_times_the_reflection_of_e9s_node() -> None:
    """w = s_theta c' with c' the eight reflections in the tick's order (node 0 is applied last), and c' is a Coxeter
    element of E8: order DAY, polynomial Phi_30, conjugate to c = s_1 ... s_8 (same polynomial; all Coxeter elements
    of a tree diagram are conjugate). So c = s_theta w: E8's Coxeter element is the tick with E9's node taken back."""
    w, cp = _w(), _c_prime()
    assert order_in_use()[-1] == 0
    assert (w == S[0] @ cp).all()
    assert (S[0] @ w == cp).all()
    assert matrix_order(cp) == matrix_order(_c()) == matrix_order(w) == DAY
    assert _cyclotomic_parts(cp) == _cyclotomic_parts(_c()) == {DAY: 1}
    assert round(np.linalg.det(w)) == -1 and round(np.linalg.det(cp)) == 1


# ---- (b) ------------------------------------------------------------------------------------------------------------

def test_b_angles_and_rings() -> None:
    """w: angles k/DAY for k = 0; 6, 24; 10, 20; 12, 18; 15 (a steady part and the clocks of 5, 3, 5, 2); rings of
    lengths 2, 3, 5, 6, 10, 15, DAY (23 rings). c: the eight k prime to DAY, eight rings of DAY. w^15 negates two
    roots (a reflection); c^15 = -1 (Euler's half turn on every root)."""
    w, c = _w(), _c_prime()
    assert [a * DAY for a in _angles(w)] == [0, 6, 10, 12, 15, 18, 20, 24]
    assert [a * DAY for a in _angles(c)] == [k for k in range(DAY) if gcd(k, DAY) == 1]
    ring_w = sorted(len(o) for o in orbits(w))
    assert sorted(set(ring_w)) == [2, 3, 5, 6, 10, 15, DAY] and len(ring_w) == 23
    assert [len(o) for o in orbits(c)] == [DAY] * 8
    half = DAY // 2
    wh, ch = np.linalg.matrix_power(w, half), np.linalg.matrix_power(c, half)
    assert sum(1 for r in ROOTS if act(wh, r) == -r) == 2
    assert (ch == -I8).all()
    assert _cyclotomic_parts(wh) == {1: 7, 2: 1}


# ---- (c) ------------------------------------------------------------------------------------------------------------

def test_c_the_tick_keeps_hypercharge_and_c_keeps_nothing() -> None:
    """Hypercharge's direction in the forces' frame, h_Y = sum_i (2, 2, 2, -3, -3)_i CS5_i, is -5 b (b the day vector):
    w h_Y = h_Y. c - 1 is invertible over the whole numbers (det 1): c keeps no direction, hypercharge's least."""
    from physics.math.kind import CS5
    w, c = _w(), _c_prime()
    hY = sum((y * np.array(v, dtype=np.int64) for y, v in zip((2, 2, 2, -3, -3), CS5)), np.zeros(8, dtype=np.int64))
    with config.override(tick_element=NINE):
        b = np.array(day_sums.day_vector(), dtype=np.int64)
    assert (w @ hY == hY).all() and (hY == -5 * b).all()
    assert (c @ hY != hY).any()
    assert round(np.linalg.det(c - I8)) == 1
    assert sp.Matrix((c - I8).tolist()).nullspace() == []


# ---- (d) ------------------------------------------------------------------------------------------------------------

def _to_dominant(v: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """(v's dominant image, the Weyl element u with u v = it), by reflecting in simple roots with negative pairing."""
    u = I8.copy()
    while True:
        p = v @ CARTAN
        k = next((i for i in range(8) if p[i] < 0), None)
        if k is None:
            return v, u
        v, u = S[k + 1] @ v, S[k + 1] @ u


def test_d_carter_class_of_the_tick() -> None:
    """w's polynomial is Phi_1 Phi_2 Phi_3 Phi_5; the day vector's dominant image is the hub's weight omega_4, and the
    Weyl element u taking it there conjugates w into the hub's stabiliser, the parabolic of the arms {2}, {1, 3},
    {5, 6, 7, 8} (A1 + A2 + A4): u w u^-1 keeps each arm's span and turns it by Phi_2, Phi_3, Phi_5, a Coxeter element of
    each arm (a transposition, a three-cycle, a five-cycle). Carter's class A4 + A2 + A1. c is the Coxeter class E8."""
    w, c = _w(), _c_prime()
    assert _cyclotomic_parts(w) == {1: 1, 2: 1, 3: 1, 5: 1}
    assert _cyclotomic_parts(c) == {DAY: 1}
    with config.override(tick_element=NINE):
        b = np.array(day_sums.day_vector(), dtype=np.int64)
    dom, u = _to_dominant(b)
    assert (dom @ CARTAN == I8[3]).all()                       # omega_4, the hub's weight
    uinv = np.array(sp.Matrix(u.tolist()).inv().tolist(), dtype=np.int64)
    V = u @ w @ uinv
    assert (V @ dom == dom).all()
    arms = ((1,), (0, 2), (4, 5, 6, 7))                       # nodes 2; 1, 3; 5..8 (zero-based)
    for arm, n in zip(arms, CLOCKS):
        block = V[np.ix_(arm, arm)]
        others = [i for i in range(8) if i not in arm and i != 3]
        assert not V[np.ix_(others, arm)].any()               # the arm's span goes to itself
        assert not V[3, list(arm)].any()
        assert _cyclotomic_parts(block) == {n: 1}


# ---- (e) ------------------------------------------------------------------------------------------------------------

def test_e_c_is_the_tensor_product_of_the_ticks_three_clocks() -> None:
    """w on its clocks 2, 3, 5 gives whole-number blocks w_2, w_3, w_5 (1, 2, 4 directions). Their Kronecker product
    K = w_2 (x) w_3 (x) w_5 has polynomial Phi_30, and an explicit whole-number P with P c = K P exists (det +-1): c's cyclic vector
    is the lowest root -theta (its Krylov basis is a basis of E8), K's a root as well. So c is the tick's three clocks
    multiplied, as matrices over the whole numbers."""
    w, c = _w(), _c_prime()
    blocks = [_clock_block(w, d) for d in CLOCKS]
    K = np.kron(blocks[0], np.kron(blocks[1], blocks[2]))
    assert _cyclotomic_parts(K) == {DAY: 1}

    def cyclic(M: np.ndarray) -> np.ndarray:
        for r in ROOTS:
            Kr = _krylov(M, np.array(r), 8)
            if abs(round(np.linalg.det(Kr))) == 1:
                return Kr
        raise AssertionError("no cyclic root")
    Kc = _krylov(c, -np.array(THETA), 8)
    assert abs(round(np.linalg.det(Kc))) == 1
    P = sp.Matrix(cyclic(K).tolist()) * sp.Matrix(Kc.tolist()).inv()
    assert all(x.is_integer for x in P) and abs(P.det()) == 1
    assert (P * sp.Matrix(c.tolist()) - sp.Matrix(K.tolist()) * P).is_zero_matrix


def test_e_angles_sum_against_union() -> None:
    """w's angles are the UNION of a steady 0 and its three clocks' angles; c's are their SUMS mod a turn, one angle
    from each clock: 1/2 + {1/3, 2/3} + {1/5, .., 4/5} = the eight units mod DAY (15 + 10 + 6 = 31 = 1 mod DAY)."""
    w, c = _w(), _c_prime()
    clock = {d: [Fraction(j, d) for j in range(1, d)] for d in CLOCKS}
    union = sorted([Fraction(0)] + [a for d in CLOCKS for a in clock[d]])
    sums = sorted((x + y + z) % 1 for x in clock[2] for y in clock[3] for z in clock[5])
    assert _angles(w) == union
    assert _angles(c) == sums
    assert not set(_angles(c)) & set(_angles(w))


def test_e_both_split_by_the_chinese_remainder_theorem() -> None:
    """g = g^15 g^10 g^6 for both (15 + 10 + 6 = 1 mod DAY), the three factors of orders 2, 3, 5, commuting. For w
    they act on orthogonal parts (polynomials Phi_1^7 Phi_2, Phi_1^6 Phi_3, Phi_1^4 Phi_5: a reflection, a turn of a
    plane, a turn of four directions); for c each acts on all eight (Phi_2^8 = -1, Phi_3^4, Phi_5^2)."""
    w, c = _w(), _c_prime()
    e2, e3, e5 = DAY // 2, DAY // 3, DAY // 5
    assert (e2 + e3 + e5) % DAY == 1
    for g, parts in ((w, ({1: 7, 2: 1}, {1: 6, 3: 1}, {1: 4, 5: 1})), (c, ({2: 8}, {3: 4}, {5: 2}))):
        f = [np.linalg.matrix_power(g, e) for e in (e2, e3, e5)]
        assert (f[0] @ f[1] @ f[2] == g).all()
        assert all((f[i] @ f[j] == f[j] @ f[i]).all() for i in range(3) for j in range(3))
        assert [matrix_order(m) for m in f] == list(CLOCKS)
        assert [_cyclotomic_parts(m) for m in f] == list(parts)


def test_e_the_modems_carriers_read_w_on_1_2_3_5_and_c_on_30_alone() -> None:
    """The modem's carrier projectors P_d = (1/DAY) sum_t c_d(t) g^t (Ramanujan's sums, modem.modulation) for every
    d | DAY: for w the nonzero ones are d = 1, 2, 3, 5 with ranks 1, 1, 2, 4; for c only d = DAY, P_30 = 1. They add to
    1 in both. The modem sees w as a steady part and three carriers, c as one carrier of a whole day."""
    from physics.modem.modulation import ramanujan
    divisors = [d for d in range(1, DAY + 1) if DAY % d == 0]
    for g, lit in ((_w(), {1: 1, 2: 1, 3: 2, 5: 4}), (_c_prime(), {DAY: 8})):
        powers = [np.linalg.matrix_power(g, t) for t in range(DAY)]
        total = np.zeros((8, 8), dtype=np.int64)
        ranks = {}
        for d in divisors:
            acc = sum((ramanujan(d, t) * p for t, p in enumerate(powers)), np.zeros((8, 8), dtype=np.int64))
            total += acc
            if acc.any():
                ranks[d] = int(np.trace(acc)) // DAY
        assert (total == DAY * I8).all()
        assert ranks == lit


# ---- the switch -----------------------------------------------------------------------------------------------------

def test_the_switch_pipes_the_tick_through_c() -> None:
    """config tick_element: "nine reflections" gives w (the default), "eight reflections" gives c' = s_theta w; the
    bits, the day vector and the rings follow at call time (no stale cache). Under c the day vector is nought (c keeps
    no direction), so every day sum is nought, and the rings are eight of a day; restored to nine reflections,
    day_vector() agrees with sum_(t<DAY) w^-t theta."""
    assert config.DEFAULTS["tick_element"].value == NINE
    w = _w()
    winv = np.linalg.matrix_power(w, DAY - 1)
    acc = np.zeros(len(THETA), dtype=np.int64)
    v = np.array(THETA, dtype=np.int64)
    for _ in range(DAY):
        acc += v
        v = winv @ v
    b_expected = tuple(int(x) for x in acc)
    with config.override(tick_element=EIGHT):
        assert (tick.tick_matrix() == _c_prime()).all()
        assert day_sums.day_vector() == (0,) * 8
        assert all(day_sums.day_sum(r) == 0 for r in ROOTS)
        assert [len(r) for r in orbits(tick.tick_matrix())] == [DAY] * 8
        bits_c = readout.bits(ROOTS[0])
        assert levels.level_after_a_day(ROOTS[0]) == 0
    with config.override(tick_element=NINE):
        assert (tick.tick_matrix() == w).all()
        assert readout.bits(ROOTS[0]) != bits_c
        assert day_sums.day_vector() == b_expected
    assert inner(THETA, THETA) == 2


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
