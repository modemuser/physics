"""The bulk and its boundary quasicrystal (run 2730, CRY-NEW-526).

Source: Boyle, Dickens and Flicker, "Conformal Quasicrystals and Holography", Phys. Rev. X 10, 011009 (2020),
doi 10.1103/PhysRevX.10.011009 (BDF). A regular {p, q} tessellation of the hyperbolic plane (q p-gons at a vertex,
1/p + 1/q < 1/2) carries on its boundary a self-similar quasicrystal: one layer of vertex completion (add every tile
that shares a vertex with the patch) is an inflation of the boundary's cells with det 1 and a Pisot-Vijayaraghavan
largest eigenvalue
    lambda_+ = gamma + (gamma^2 - 1)^(1/2),   gamma = (p - 2)(q - 2)/2 - 1                 (BDF eqs. 10, 11).
The storeys (physics.math.e8.series): E8 positive (a crystal), E9 degenerate (the screen), E10 and up Lorentzian: Weyl
groups acting on the hyperbolic space H^(n-1), whose Coxeter element is a boost stretching by a Salem number lambda_n.

The targets, each with its source:
    1. BDF eqs. 6, 7, 10, 11 for {7,3}, {5,4}, {4,5}; and their construction: vertex completion on the tessellation
       built from the Coxeter group [p, q] grows ring by ring by the cell inflation of BDF eqs. 8, 9.
    2. Coxeter 1954 / Vinberg: [p, q] and [3,5,3] are hyperbolic (Gram signature (2,1), (3,1)); Kac 1990 (ch. 4, 5):
       E10 is hyperbolic, its chamber a simplex of finite volume with one ideal vertex; from E11 no longer.
    3. Cannon and Wagreich 1992, McMullen 2002, Kellerhals and Liechti 2022: the growth rate of the (2,3,7) triangle
       group is Lehmer's number, the stretch of E10. Floyd 1992: a cusped planar Coxeter group grows by a Pisot number, a cocompact one by a Salem
       number. Bombieri and Taylor 1986/87, Solomyak 1997: a self-similar tiling of the line has pure point
       diffraction (a quasicrystal) only if its inflation is Pisot.
    4. BDF sec. II: a tau quasicrystal is self-same under its inflation, and the deflation is local and lossless.
    5. BDF sec. VI, eqs. 12-14: the global coordinate of hyperbolic space and the Weyl transformation f -> f/Omega.

Run:  PYTHONPATH=src/python python -m physics.tests.math.e8.test_bulk_boundary
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

import numpy as np
import sympy as sp

from physics.math import alphabet
from physics.math.e8 import bulk as B, series as S
from physics.tests.targets import expected_failure, run_module

TILINGS = ((7, 3), (5, 4), (4, 5))               # BDF's examples: Fig. 2, 3 are {7,3}


def bdf_gamma(p: int, q: int) -> Fraction:
    """BDF eq. 11, as published."""
    return Fraction((p - 2) * (q - 2), 2) - 1


def bdf_lambda(p: int, q: int) -> float:
    """BDF eq. 10, as published: the largest eigenvalue."""
    g = float(bdf_gamma(p, q))
    return g + math.sqrt(g * g - 1)


def bdf_letter_matrix(p: int, q: int) -> list[list[int]]:
    """BDF eq. 7, as published: the substitution matrix of the letters A, B."""
    return [[-1, q - 2], [2 - p, (p - 2) * (q - 2) - 1]]


def bdf_cell_matrix(p: int, q: int) -> list[list[int]]:
    """BDF eqs. 8, 9 counted, as published: the cell inflation's matrix on the two cell types of a convex patch
    (types 1, 2 when q > 3; types 2, 3 when q = 3); column j holds the cells that cell type j becomes."""
    if q == 3:          # 2 -> 3^(1/2) 2^(p-5) 3^(1/2),  3 -> 3^(1/2) 2^(p-6) 3^(1/2)
        return [[p - 5, p - 6], [1, 1]]
    # 1 -> 1^((q-4)/2) (2 1^(q-3))^(p-3) 2 1^((q-4)/2),  2 -> 1^((q-4)/2) (2 1^(q-3))^(p-4) 2 1^((q-4)/2)
    return [[(q - 4) + (q - 3) * (p - 3), (q - 4) + (q - 3) * (p - 4)], [p - 2, p - 3]]


# ------------------------------------------------------------------------------ 1. BDF's inflation, reproduced

def test_bdf_letter_inflation_has_det_one_and_a_pisot_eigenvalue() -> None:
    """Target (BDF eqs. 6, 7, 10, 11): the letter inflation A -> A^-1 B^(2-p), B -> B^(p-3) A (B^(p-2) A)^(q-3),
    counted, is eq. 7's matrix; det 1, trace 2 gamma, largest eigenvalue lambda_+ a Pisot unit, for {7,3}, {5,4},
    {4,5}. {7,3} gives phi^2, {5,4} and {4,5} give 2 + sqrt3."""
    for p, q in TILINGS:
        M = B.letter_inflation_matrix(p, q)
        assert M == bdf_letter_matrix(p, q), (p, q, M)
        assert round(np.linalg.det(np.array(M, dtype=float))) == 1
        assert M[0][0] + M[1][1] == 2 * bdf_gamma(p, q)
        lam = B.largest_eigenvalue(M)
        assert abs(lam - bdf_lambda(p, q)) < 1e-12, (p, q, lam)
        assert B.is_pisot(B.charpoly(M)), (p, q)
    assert abs(B.largest_eigenvalue(B.letter_inflation_matrix(7, 3)) - alphabet.phi() ** 2) < 1e-12
    assert abs(B.largest_eigenvalue(B.letter_inflation_matrix(5, 4)) - (2 + math.sqrt(3))) < 1e-12


def test_vertex_completion_on_the_coxeter_groups_tessellation_grows_by_bdfs_cell_inflation() -> None:
    """Target (BDF secs. III to V, eqs. 8, 9, 10): the tessellation {p, q} built from its Coxeter group [p, q] (tiles
    the cosets of <s0, s1>, vertices the cosets of <s1, s2>, exact arithmetic in Z[2 cos(pi/p), 2 cos(pi/q)]); from
    one tile, each layer of vertex completion adds a ring of tiles, each of type n = its vertices on the patch; the
    ring's type counts are the previous ring's times BDF's cell matrix, and the rings grow by lambda_+."""
    for p, q in TILINGS:
        rings = B.vertex_completion_rings(p, q, layers=7)
        M = np.array(bdf_cell_matrix(p, q), dtype=np.int64)
        types = (1, 2) if q > 3 else (2, 3)
        vecs = [np.array([r.get(t, 0) for t in types], dtype=np.int64) for r in rings]
        assert all(sum(r.values()) == sum(v) for r, v in zip(rings, vecs)), (p, q, rings)   # only two types
        for a, b in zip(vecs, vecs[1:]):
            assert (M @ a == b).all(), (p, q, a, b)
        ratio = sum(vecs[-1]) / sum(vecs[-2])
        assert abs(ratio - bdf_lambda(p, q)) < 1e-3, (p, q, ratio)
    assert [sum(r.values()) for r in B.vertex_completion_rings(7, 3, layers=4)] == [7, 21, 56, 147]


# ------------------------------------------------------------------------------ 2. the hyperbolic Coxeter groups

def test_bdfs_tessellation_groups_are_hyperbolic_and_353_is_compact() -> None:
    """Target (Coxeter 1954, Vinberg; BDF sec. III and VIII): the group [p, q] of {7,3}, {5,4}, {4,5} has a Gram
    matrix of signature (2, 1); the {3,5,3} honeycomb's group [3,5,3] has (3, 1), and every vertex of its chamber
    has a finite group (the chamber is compact): the icosahedral cells [3,5] and vertex figures [5,3]."""
    for p, q in TILINGS:
        assert B.gram_signature((p, q)) == (2, 1, 0), (p, q)
    assert B.gram_signature((3, 5, 3)) == (3, 1, 0)
    assert B.vertex_groups_finite((3, 5, 3))
    assert B.finite_group_order((3, 5)) == B.finite_group_order((5, 3)) == 120


def test_e10s_chamber_has_finite_volume_with_one_ideal_vertex_and_e11s_does_not() -> None:
    """Target (Kac 1990, ch. 4, 5; Vinberg's criterion): E10 = T(2,3,7) is hyperbolic: its Weyl group acts on H^9
    with a simplex chamber of finite volume, one vertex ideal (removing the last node leaves E9, affine), nine
    finite. From E11 the chamber has a vertex beyond the boundary (removing the last node leaves E10): infinite
    volume. Up to E8 the group is finite; E9 acts on flat space."""
    assert B.chamber_vertices(10) == {"finite": 9, "ideal": 1, "beyond": 0}
    for n in range(11, 15):
        v = B.chamber_vertices(n)
        assert v["beyond"] >= 1, (n, v)
    assert [n for n in range(3, 15) if B.chamber_has_finite_volume(n)] == [10]


@expected_failure("every label of E_n's diagram is 3 (simply laced) and the diagram is a T, never a path: no storey's "
                  "Weyl group is the symmetry group [p, q, ...] of a regular tessellation of its hyperbolic space; "
                  "the storey meets {n-3, 3} through its growth, not as a subgroup (next tests)")
def test_target_a_storeys_weyl_group_is_the_group_of_a_regular_tessellation() -> None:
    """Target (BDF's bulk): a storey E_n (n >= 10) acts on its hyperbolic space as the symmetry group of a regular
    tessellation: its Coxeter diagram a path with a label p >= 4 (the diagram of [p, q, ...])."""
    assert any(B.storey_is_regular_tessellation_group(n) for n in range(10, 15))


def test_the_storeys_stretch_is_the_growth_of_the_triangle_group_with_its_arms() -> None:
    """Target (Cannon and Wagreich 1992; McMullen 2002; Kellerhals and Liechti 2022, doi 10.1007/s00031-022-09715-x:
    the growth rates of planar hyperbolic Coxeter groups are spectral radii of Coxeter transformations): the (2,3,7)
    triangle group, the symmetry group of {7,3}, grows by Lehmer's number, E10's stretch. For every storey: the
    growth series of Delta(2,3,m) (Steinberg's formula) has the denominator (t - 1) P_(m+3)(t), the Coxeter polynomial
    of E_(m+3) = T(2,3,m): the storey's arms are the triangle's angles, its stretch the growth of the tiling {m, 3}.
    Checked as rational functions for m = 7..13 and as an identity in xm = t^m for every m."""
    for n in range(10, 17):
        m = n - 3
        assert abs(B.triangle_growth_rate(2, 3, m) - S.stretch_exact(n)) < 1e-12, n
        assert B.triangle_growth_denominator_matches_storey(m), n
    assert B.triangle_identity_for_every_m()


def test_the_cusped_limit_grows_by_the_plastic_number() -> None:
    """Target (Floyd 1992: a cusped planar Coxeter group grows by a Pisot number, the limit of the Salem growths of
    its cocompact neighbours): Delta(2, 3, oo), the group of the Farey tiling {oo, 3}, grows by the plastic number
    x^3 = x + 1, the limit of the storeys' stretches (math.e8.series.stretch_limit), the smallest Pisot number."""
    assert abs(B.triangle_growth_rate(2, 3, None) - S.stretch_limit()) < 1e-12
    t = sp.Symbol("t")
    assert B.is_pisot(sp.Poly(t ** 3 - t - 1, t))


# ------------------------------------------------------------------------------ 3. Salem against Pisot

def test_the_storeys_stretch_is_salem_and_bdfs_inflation_is_pisot() -> None:
    """Facts: lambda_n is a Salem number for n = 10..16 (math.e8.series), with conjugates on the unit circle, so not a
    Pisot number; BDF's lambda_+ of the storey's own tiling {n - 3, 3} is a Pisot unit, gamma = (n - 7)/2: E10 phi^2,
    E11 2 + sqrt3, E12 (5 + sqrt21)/2."""
    for n in range(10, 17):
        f = S.salem_factor(n)
        assert S.is_salem(f) and not B.is_pisot(f), n
        M = B.letter_inflation_matrix(n - 3, 3)
        assert bdf_gamma(n - 3, 3) == Fraction(n - 7, 2)
        assert B.is_pisot(B.charpoly(M)), n
    assert abs(B.largest_eigenvalue(B.letter_inflation_matrix(9, 3)) - (5 + math.sqrt(21)) / 2) < 1e-12


@expected_failure("the storeys' stretches are Salem numbers (conjugates on the unit circle), never Pisot; a "
                  "self-similar tiling whose inflation is not Pisot has no Bragg peaks (Solomyak 1997), so the "
                  "stretch inflates no quasicrystal; the Pisot inflation of the storey's tiling {n-3, 3} is BDF's "
                  "lambda_+, a different count (vertex completion, not word length)")
def test_target_the_storeys_stretch_inflates_a_quasicrystal_on_its_boundary() -> None:
    """Target (Bombieri and Taylor 1986/87; Solomyak 1997; BDF sec. II): the storey's boundary under its Coxeter
    element's stretch is a tau quasicrystal: the stretch lambda_n is a Pisot number."""
    assert any(B.is_pisot(S.salem_factor(n)) for n in range(10, 17))


# ------------------------------------------------------------------------------ 4. self-sameness from E8

def test_e8s_golden_multiplication_squared_is_bdfs_inflation_of_e10s_tiling() -> None:
    """Target (BDF Fig. 3: the {7,3} cells inflate as (2, 3) -> (223, 23), self-same under it, BDF sec. II): E8's
    multiplication by phi (math.e8.icosian, an integer matrix with Phi^2 = Phi + 1) squared, on the Z[phi]-line of a root
    e (basis Phi e, e), is BDF's {7,3} cell matrix [[2, 1], [1, 1]] exactly; the {7,3} tiling is E10's (the
    previous tests). Its inverse is integral (det 1): the deflation is lossless."""
    M2 = B.golden_line_inflation(2)
    assert M2 == bdf_cell_matrix(7, 3)
    assert all(B.golden_line_inflation(2, root=i) == M2 for i in range(8))
    inv = B.golden_line_inflation(-2)
    assert (np.array(M2) @ np.array(inv) == np.eye(2, dtype=int)).all()
    assert all(isinstance(x, int) for row in inv for x in row)


def test_the_353_rings_grow_by_phi_to_the_eighth() -> None:
    """Target (BDF sec. VIII; Nemeth 2017): vertex completion in the {3,5,3} honeycomb from one icosahedron grows by
    N_(k+1)/N_k -> phi^8 (phi^8 + phi^-8 = 47), a power of the golden ratio, a Pisot number. Computed on the Coxeter
    group [3,5,3] over Z[phi]; phi^8 is the eigenvalue of E8's Phi^8."""
    rings = B.honeycomb_rings((3, 5, 3), layers=3)
    n = [sum(r.values()) for r in rings]
    target = alphabet.phi() ** 8
    assert abs(n[-1] / n[-2] - target) / target < 1e-3, n
    assert abs(B.largest_eigenvalue(B.golden_line_inflation(8)) - target) < 1e-9


@expected_failure("[3,5,3]'s form is over Q(sqrt5): signature (3, 1), its Galois conjugate (4, 0); restricted to Q it "
                  "is an 8-dimensional form of signature (7, 1), as H4's (4, 0) and (4, 0) restrict to E8's (8, 0) "
                  "(the icosians); no storey has signature (7, 1) (E8 (8, 0), E9 (8, 0, 1), E10 (9, 1)): not reached "
                  "this way, not excluded (a (7, 1) sublattice of E10's lattice is not looked for)")
def test_target_the_353_group_acts_on_a_storey_as_h4_on_e8() -> None:
    """Target (the brief's question; BDF sec. VIII): the {3,5,3} honeycomb's group acts on a storey as H4 acts on E8
    through the icosians: the restriction of scalars of its Q(sqrt5) form is a storey's form."""
    assert B.restricted_signature((3, 5, 3)) in {S.inertia(n) for n in range(1, 15)}


# ------------------------------------------------------------------------------ 5. the Weyl transformation

def test_bdfs_global_coordinate_is_the_modems_projection() -> None:
    """Target (BDF eq. 12): ds^2 = (d rho^2 + sin^2 rho dOmega^2)/cos^2 rho is the hyperbolic metric
    dr^2 + sinh^2 r dOmega^2 with cos rho cosh r = 1, sin rho = tanh r: the modem's u = sin theta = tanh phi
    (modem.projection) with theta = rho and phi = r, the geodesic depth."""
    from physics.modem import projection as P
    for u in np.linspace(-0.95, 0.95, 39):
        rho, r = P.theta_of_u(float(u)), P.phi_of_u(float(u))
        assert abs(math.cos(rho) * math.cosh(r) - 1) < 1e-12
        assert abs(math.sinh(r) - math.tan(rho)) < 1e-9                       # sin^2 rho / cos^2 rho = sinh^2 r
        h = 1e-6
        dr = (P.phi_of_u(math.sin(rho + h)) - P.phi_of_u(math.sin(rho - h))) / (2 * h)
        assert abs(dr - 1 / math.cos(rho)) < 1e-5                             # d rho^2 / cos^2 rho = dr^2


def test_bdfs_weyl_transformation_is_a_shift_of_the_modems_depth() -> None:
    """Target (BDF eqs. 13, 14): approaching the boundary at rho = turn/4 - eps f(x), the profile f -> f/Omega
    multiplies the induced metric by Omega^2. In the modem's terms: the depth phi -> phi + ln Omega; the surface's
    metric sinh^2 phi grows by Omega^2 as phi -> oo, and the clock N = exp(-2 phi) falls by Omega^2."""
    from physics.modem import projection as P
    for Om in (1.5, 2.0, alphabet.phi() ** 2):
        for u in (0.999, 0.99999, 0.9999999):
            r = P.phi_of_u(u)
            r2 = r + math.log(Om)
            assert abs(math.sinh(r2) ** 2 / math.sinh(r) ** 2 / Om ** 2 - 1) < 4 * (1 - u)
            eps, eps2 = math.acos(u), math.acos(math.tanh(r2))               # turn/4 - rho = arccos(sin rho)
            assert abs(eps / eps2 / Om - 1) < 4 * (1 - u)
    h = P.from_counts(1, 4)                                                    # E = 1, Q = 4: u = 3/5
    assert h.N is not None and abs(float(h.N) - math.exp(-2 * h.phi)) < 1e-12


@expected_failure("the lens's step ln lambda_12 is not a step of BDF's scale symmetry on E12's tiling {9,3}: that "
                  "symmetry's scales are powers of lambda_+ = (5 + sqrt21)/2 (degree 2), and lambda_12 has degree 10")
def test_target_the_lens_step_is_a_discrete_weyl_transformation_of_e12s_boundary() -> None:
    """Target (BDF secs. VI, VII): the observer's depth step at E12, y -> y + ln lambda_12 (physics.observer,
    structural_observer: y = y0 + k ln lambda_n), is a discrete Weyl transformation of a conformal quasicrystal on the
    storey's boundary: lambda_12^a = lambda_+^b for whole a, b >= 1, lambda_+ the inflation of E12's tiling {9, 3}
    (a power of lambda_12 then lies in lambda_+'s quadratic field)."""
    from physics import observer
    step = observer.structural_observer(12, k=1).y - observer.structural_observer(12, k=0).y
    assert abs(math.exp(step) - S.stretch_exact(12)) < 1e-9
    assert S.salem_degree(12) == B.charpoly(B.letter_inflation_matrix(9, 3)).degree()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
