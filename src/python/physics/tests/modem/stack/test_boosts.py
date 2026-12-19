"""Boosts from E12 (run 2788): the integral Lorentz group of E12's form on its four links, and what it does to bodies.

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that
   asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

Run 2786 found that no element of E8's Weyl group is a boost of the body of four (modem.body). Here the boosts come from
E12 instead: the links' lattice L = Z^4 with E12's form B(x, y) = x . y - (sum x)(sum y), Q(d) = B(d, d) = |x|^2 -
(3/4) T^2 (modem.stack.headings.form), and its isometries that map whole d to whole d, O(L).

The targets:
  L1  (Einstein 1905; every textbook) rest mass is Lorentz invariant: E12's boosts on the links keep m^2 = -Q(d) of
      every body, and they are boosts (they move the rest frame);
  L2  a body at rest, boosted, reaches every velocity the census of four chronons shows (modem.body.census);
  L3  (Einstein 1905, section 5) velocities along one line add as v (+) w = (v + w) / (1 + v w);
and what the structure says on the way: the group's generators (Vinberg 1972, Math. USSR Sb. 16, 17-35, doi
10.1070/SM1972v016n01ABEH001346: the reflections of a lattice of signature (n, 1) and his algorithm for its chamber),
its stabiliser of the rest frame, and whether the four at rest, (6, 6, 6, 6), boosted, is still four chronons.

Run: python -m physics.tests.modem.stack.test_boosts
"""
from __future__ import annotations

import itertools
import sys
from fractions import Fraction

import numpy as np

from physics.math import e8
from physics.modem import body as B
from physics.modem.day_sums import day_sum
from physics.modem.stack import boosts as L
from physics.modem.stack import headings as H
from physics.tests.targets import expected_failure, run_module

REST = (1, 1, 1, 1)


# ================================================================================================ the group


def test_the_links_lattice_is_even_of_signature_three_one_and_determinant_minus_three() -> None:
    """L = Z^4 with Gram 1 - J: Q(d) = -2 e_2(d) is even; eigenvalues 1, 1, 1 (space, sum d = 0) and -3 (time,
    (1, 1, 1, 1)); det = -3. The space at rest, sum d = 0, is the A3 (fcc) net with Q = |d|^2."""
    G = L.gram()
    assert (G == np.eye(4, dtype=np.int64) - 1).all()
    assert round(np.linalg.det(G)) == -3
    assert sorted(np.round(np.linalg.eigvalsh(G)).astype(int).tolist()) == [-3, 1, 1, 1]
    for d in itertools.product(range(-3, 4), repeat=4):
        assert L.form(d) == H.form(d) and L.form(d) % 2 == 0
        if sum(d) == 0:
            assert L.form(d) == sum(x * x for x in d)


def test_the_four_simple_reflections_are_integral_isometries() -> None:
    """The simple roots: e_1 - e_2, e_2 - e_3, e_3 - e_4 (norm 2: the frames' exchanges, S4) and r_0 = (-2, 1, 1, 1)
    (norm 6; its reflection x - (2 B(x, r) / 6) r is whole because B(e_i, r_0) = r_0,i - 1 is a multiple of 3). Each
    reflection keeps the form, maps Z^4 onto Z^4, and squares to one."""
    roots = L.simple_roots()
    assert [tuple(r) for r in roots] == [(1, -1, 0, 0), (0, 1, -1, 0), (0, 0, 1, -1), (-2, 1, 1, 1)]
    assert [L.form(r) for r in roots] == [2, 2, 2, 6]
    G = L.gram()
    for s in L.simple_reflections():
        assert s.dtype == np.int64
        assert (s.T @ G @ s == G).all()
        assert (s @ s == np.eye(4, dtype=np.int64)).all()
        assert abs(round(np.linalg.det(s))) == 1


def test_the_coxeter_diagram_is_six_three_three() -> None:
    """The angles between the walls: r_0 and e_1 - e_2 meet at pi/6 (B = -3, cos = -sqrt 3 / 2), the S4 chain at pi/3,
    the rest at right angles: the linear diagram [6, 3, 3], the Coxeter group of the hexagonal-tiling honeycomb
    {6, 3, 3} (the over-extended G2's Weyl group). The products of two simple reflections have orders 6, 3, 3, 2, 2, 2."""
    assert L.coxeter_matrix() == ((1, 6, 2, 2), (6, 1, 3, 2), (2, 3, 1, 3), (2, 2, 3, 1))


def test_the_rest_frame_is_kept_by_the_tetrahedron_only() -> None:
    """The stabiliser of the rest frame (1, 1, 1, 1) in O(L) is S4, the 24 exchanges of the frames (the tetrahedron's
    symmetries, rotations and mirrors); space's inversion P d = (sum d / 2)(1, 1, 1, 1) - d is not whole, so it is not
    in O(L); -1 (time and space reversed together) is."""
    stab = L.rest_stabiliser()
    assert len(stab) == 24
    perms = {tuple(map(tuple, np.eye(4, dtype=np.int64)[list(p)].T)) for p in itertools.permutations(range(4))}
    assert {tuple(map(tuple, g)) for g in stab} == perms
    assert not L.is_isometry(L.space_inversion_matrix())
    assert L.is_isometry(-np.eye(4, dtype=np.int64))


def test_every_whole_isometry_found_is_made_of_the_four_reflections() -> None:
    """Vinberg's check, by search: every whole isometry of L whose images of the four links have time at most TMAX
    (found from scratch: four null vectors with pairwise B = -1) is +-1 times a word in the four simple reflections
    (the descent to the chamber ends at the identity). So O(L) = W x {+-1}, W the Coxeter group [6, 3, 3]: E12's own
    discrete Lorentz group on the links. It is infinite: it moves the rest frame."""
    found = L.isometries(tmax=6)
    assert len(found) > 24
    for g in found:
        word, sign = L.word(g)
        assert (sign * L.from_word(word) == g).all()


# ================================================================================================ L1: rest mass


def test_target_rest_mass_is_invariant_under_e12s_boosts() -> None:
    """L1. Every generator keeps m^2 = -Q(d) of every body of four in the census's pinned set, and the group holds
    boosts: elements that move the rest frame (1, 1, 1, 1) to a moving four of the same m^2 = 12."""
    pins = tuple(range(0, len(e8.ROOTS), 12))
    bodies = B.body_indices(pins)
    f = B.day_sums_under(np.eye(8, dtype=np.int64))
    D = f[bodies]
    m2 = lambda X: X.sum(axis=1) ** 2 - (X * X).sum(axis=1)
    for s in L.simple_reflections():
        assert (m2(D @ s.T) == m2(D)).all()
    g = L.line_boost((1, -1, 0, 0))
    moved = tuple(int(x) for x in g @ np.array(REST))
    assert moved != REST and L.form(moved) == L.form(REST) == -12
    assert L.speed_squared(moved) > 0


# ================================================================================================ L2: from rest


@expected_failure(lambda: "of the {n} time-like four-vectors the census of four distinct chronons shows (up to the "
                  "order of the frames and sign), E12's boosts take the rest frame to {r} only; the rest have no "
                  "whole rest frame (their primitive vector is not in the orbit of (1, 1, 1, 1), Q = -12); the "
                  "proton's (-1, -1, -1, 0), m^2 = 6, needs sqrt 2 (run 2788)".format(**L.velocities_from_rest()))
def test_target_a_body_at_rest_boosted_reaches_every_velocity_the_census_shows() -> None:
    """L2. For every time-like four-vector four distinct chronons can show (every day sum in -6 .. 6), some boost of
    E12 takes the rest frame onto its ray: the velocity is reached from rest."""
    v = L.velocities_from_rest()
    assert v["r"] == v["n"]


def test_a_body_is_brought_as_close_to_rest_as_its_chamber_point() -> None:
    """The descent to the chamber lowers T (the energy in the rest frame) step by step; the chamber point is the least
    T in the orbit, so the slowest a boost can make a body. The rest frame is in the chamber; the proton's
    (1, 1, 1, 0) (sign turned to the future) is its own chamber point: no boost slows it below v^2 = 1/9."""
    assert L.chamber_point(REST) == REST
    assert L.chamber_point((1, 1, 1, 0)) == (0, 1, 1, 1)
    assert L.speed_squared((0, 1, 1, 1)) == Fraction(1, 9)
    for d in [(17, -7, 5, 5), (2, 0, 1, 1), (3, 6, 0, 0), (5, 1, -1, 2)]:
        c = L.chamber_point(d)
        assert L.form(c) == L.form(d) and 0 < sum(c) <= sum(d)


# ================================================================================================ L3: velocity addition


def test_target_velocities_add_relativistically_along_a_line() -> None:
    """L3 (Einstein 1905). The smallest whole pure boost g along the line n = e_1 - e_2 through the rest frame (it keeps
    every vector at right angles to the plane of (1, 1, 1, 1) and n) has gamma = 5: (1, 1, 1, 1) -> (17, -7, 5, 5),
    v^2 = 24/25. On the plane, d = a (1, 1, 1, 1) + b n moves at v = (b / a) sqrt(kappa), kappa = Q(n) / 12; a body
    moving at v, boosted by g^k (speed w), moves at (v + w) / (1 + v w), exactly, for every power and every body on
    the line (verified symbolically on the plane, and on the grid below). The same along the axis between two opposite
    edges, n = (1, 1, -1, -1) (gamma = 7: (19, 19, -5, -5))."""
    import sympy as sp
    a_sym, b_sym, v_sym, w_sym, k_sym = sp.symbols("a b v w kappa")
    boost_mat = lambda vel: sp.Matrix([[1, k_sym * vel], [vel, 1]])
    boosted = boost_mat(w_sym) * sp.Matrix([a_sym, b_sym])
    assert sp.simplify((boosted[1] / boosted[0]).subs(b_sym, a_sym * v_sym) - (v_sym + w_sym) / (1 + k_sym * v_sym * w_sym)) == 0
    prod = boost_mat(v_sym) * boost_mat(w_sym)
    assert sp.simplify(prod[1, 0] / prod[0, 0] - (v_sym + w_sym) / (1 + k_sym * v_sym * w_sym)) == 0
    assert sp.simplify(prod[0, 1] / prod[1, 1] - k_sym * (v_sym + w_sym) / (1 + k_sym * v_sym * w_sym)) == 0
    assert sp.simplify(prod[0, 0] - prod[1, 1]) == 0
    u_vec = np.array(REST, dtype=np.int64)
    for n in ((1, -1, 0, 0), (1, 1, -1, -1)):
        g = L.line_boost(n)
        assert L.is_isometry(g) and g.dtype == np.int64
        kappa = Fraction(L.form(n), 12)
        n_vec = np.array(n, dtype=np.int64)
        for p in sp.Matrix(np.column_stack([u_vec, n_vec])).T.nullspace():
            assert sp.Matrix(g.tolist()) * p == p
        gu_a = Fraction(int((g @ u_vec) @ u_vec), int(u_vec @ u_vec))
        gu_b = Fraction(int((g @ u_vec) @ n_vec), int(n_vec @ n_vec))
        gn_a = Fraction(int((g @ n_vec) @ u_vec), int(u_vec @ u_vec))
        gn_b = Fraction(int((g @ n_vec) @ n_vec), int(n_vec @ n_vec))
        assert gu_a == gn_b and gn_a == kappa * gu_b and gu_a ** 2 - kappa * gu_b ** 2 == 1
        assert (g @ u_vec == gu_a * u_vec + gu_b * n_vec).all() and (g @ n_vec == gn_a * u_vec + gn_b * n_vec).all()
        if n == (1, -1, 0, 0):
            assert tuple(int(x) for x in g @ np.array(REST)) == (17, -7, 5, 5)
            assert L.speed_squared((17, -7, 5, 5)) == Fraction(24, 25)
        for start in (REST, tuple(int(x) for x in (np.array(REST) * 1 + np.array(n)))):
            for j in range(0, 3):
                for k in range(1, 3):
                    v = L.rapidity_ratio(np.linalg.matrix_power(g, j) @ np.array(start), n)
                    w = L.rapidity_ratio(np.linalg.matrix_power(g, k) @ np.array(REST), n)
                    vw = L.rapidity_ratio(np.linalg.matrix_power(g, j + k) @ np.array(start), n)
                    assert vw == (v + w) / (1 + kappa * v * w)
                    assert kappa * vw * vw < 1


def test_no_boost_moves_the_rest_frame_toward_a_link() -> None:
    """Toward a corner of the tetrahedron, n = (3, -1, -1, -1) (a link's own direction in space), no whole isometry moves
    the rest frame at all: g u = a u + b n whole needs 4 a = T and 4 b whole, and Q(g u) = -12 gives T^2 - (4 b)^2 = 16,
    so T = 5, 4 b = +-3, g u = (7/2, 1/2, 1/2, 1/2): not whole (by hand); the search finds none below T = 2000, nor
    toward a face, n = (5, -1, -2, -2)."""
    assert L.line_boost((3, -1, -1, -1)) is None
    assert L.line_boost((5, -1, -2, -2)) is None
    assert L.line_boost((2, -1, -1, 0), tmax=3000) is not None


# ================================================================================================ the four at rest


def test_the_four_at_rest_boosted_is_no_longer_four_chronons() -> None:
    """(6, 6, 6, 6), four roots of the largest day sum at rest, m^2 = 432: the boosts take it to moving fours of the
    same m^2, 6 (17, -7, 5, 5) and on, but every moving image has T > 24 (proved symbolically: for whole y = g u with
    Q(y) = -12 and T > 0, 3 T(y)^2 = 48 + sum_{i<j} (y_i - y_j)^2 > 48 off the rest ray, so T(y) >= 5 and
    T(6 y) >= 30 > 24; also checked on L.isometries(tmax=6)), so some day sum is above 6, the most a chronon shows:
    no four chronons read a moving (6, 6, 6, 6)."""
    import sympy as sp
    y = sp.symbols("y0:4")
    basis = [tuple(int(i == j) for j in range(4)) for i in range(4)]
    G = sp.Matrix(4, 4, lambda i, j: (
        L.form(basis[i]) if i == j else sp.Rational(
            L.form(tuple(basis[i][k] + basis[j][k] for k in range(4)))
            - L.form(basis[i]) - L.form(basis[j]), 2
        )
    ))
    y_vec = sp.Matrix(y)
    assert L.form((1, 1, 1, 1)) == -12
    assert sp.expand(4 * (y_vec.T * G * y_vec)[0] + 3 * sum(y) ** 2 - sum((y[i] - y[j]) ** 2 for i in range(4) for j in range(i + 1, 4))) == 0
    six = np.array((6, 6, 6, 6))
    for g in L.isometries(tmax=6):
        x = g @ six
        if sum(x) < 0:
            x = -x
        assert L.form(x) == -432
        if tuple(x) != (6, 6, 6, 6):
            assert sum(x) > 24 and max(abs(int(t)) for t in x) > 6
    assert max(abs(day_sum(r)) for r in e8.ROOTS) == 6


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
