"""The screen in E8's algebra: the layered Penrose screen as the shadow of the algebra itself (the owner, 16 Dec: "I wonder
if that screen somehow lives in E8 in the algebra, because then it would be literally true how the whole net comes from
E8, like the part is the whole and the whole is the part").

What stands (records): the layered screen is E8's lattice cut and projected onto the tick's five-fold plane, point for
point the vertex set of a Penrose rhombus tiling, a holon's depth its class in A4*/A4 = Z/5 (CRY-NEW-525); screen and
window are Galois conjugates swapped by a Weyl element, and the depths carry 40 roots at depth 0 and 50 at each of
depths 1 to 4, as Georgi and Glashow's 10, 5bar, 5, 10bar (CRY-NEW-542); E8's algebra is built in the package, with E9's
level-one module (math.e8.bracket, CRY-NEW-524). The targets below state the screen as the algebra's own objects: the depth as
a grading of the 248, the screen's points as the weights of E9's basic module, each with its multiplicity. Awaited
module: physics.modem.screen.screen_algebra.
"""
from __future__ import annotations

from physics.tests.targets import expected_failure, run_module


def _sa():
    from physics.modem.screen import screen_algebra  # type: ignore[attr-defined]
    return screen_algebra


def test_one_holon_spans_every_point() -> None:
    """The part is the whole, as a lattice: E8's Cartan matrix has determinant 1, so the lattice the 240 roots of one
    holon span is its own dual and holds the weights of every representation (Conway and Sloane, SPLAG ch. 4 sec. 8.1):
    every point the screen can show is a sum of one holon's roots."""
    from physics.math.e8 import CARTAN, exact_inverse
    inv = exact_inverse(CARTAN)
    assert all(x.denominator == 1 for row in inv for x in row)


def test_the_depth_is_a_grading_of_the_algebra() -> None:
    """Kac, Infinite-dimensional Lie algebras (3rd ed.) ch. 8: an inner automorphism of order 5 of e8 with fixed algebra
    su(5) + su(5); its eigenspaces on the 248 have dimensions 48 (depth 0: 40 roots and the 8 Cartan directions) and 50 at
    each of the four other depths (Slansky, Phys. Rep. 79 (1981) table: 248 = (24,1) + (1,24) + (10,5bar) + (5,10) +
    (5bar,10bar) + (10bar,5)). The package's automorphism, from the tick, with these dimensions, and its grading of the
    roots equal to modem.screen.screen_depth's depth."""
    sa = _sa()
    assert sa.eigenspace_dimensions() == {0: 48, 1: 50, 2: 50, 3: 50, 4: 50}
    assert sa.grading_agrees_with_screen_depth()


def test_the_screen_points_are_the_basic_modules_weights() -> None:
    """Frenkel and Kac, Invent. Math. 62 (1980) 23; Kac ch. 12: the weights of affine E8's basic module are Lambda_0 +
    lambda - (n + |lambda|^2/2) delta for every lambda in E8's lattice, the multiplicity at n steps below the top p_8(n) =
    1, 8, 44, 192, 726, 2464 (the coefficients of prod (1 - q^k)^-8). The package's multiplicities, point by point."""
    sa = _sa()
    assert [sa.weight_multiplicity_below_top(n) for n in range(6)] == [1, 8, 44, 192, 726, 2464]


def test_the_layered_screen_is_the_modules_shadow() -> None:
    """The layered Penrose screen of CRY-NEW-525 (de Bruijn's pentagrid set, point for point) equals the cut-and-project
    shadow of the basic module's weights at one grade, each point's depth its weight's class in A4*/A4, inside a disc of
    radius 6 on the screen."""
    assert _sa().screen_from_module_equals_layered_screen(radius=6)


# ------------------------------------------------------------------------------------- added by run 2756 (CRY-NEW-551)
def test_the_grading_is_an_automorphism_of_order_five() -> None:
    """Kac ch. 8: theta = exp(2 pi i ad h) keeps the bracket: on every nonzero structure constant [b_i, b_j] -> b_k the
    grades add mod 5; its fixed roots are two orthogonal A4 of 20 roots each, E8's roots in V_5 and in V_4."""
    sa = _sa()
    assert sa.is_automorphism()
    assert sa.fixed_components() == [20, 20]
    assert sa.fixed_roots_are_the_ticks_split()


def test_the_grading_is_forced_up_to_the_galois_relabelling() -> None:
    """The torus elements of order 5 fixing the split's roots are (A4 + A4')*/E8 = Z/5 (index 5); the non-trivial ones
    grade the roots by c . depth, c in (Z/5)*: the chronon's shadow is c = 1."""
    sa = _sa()
    assert sa.split_index() == 5
    assert sa.gradings_are_the_galois_relabellings()


def test_the_kac_coordinates_are_one_on_the_node_of_mark_five() -> None:
    """Kac, Infinite-dimensional Lie algebras, Thm 8.6 and Table Aff 1: the inner automorphisms of order 5 of e8 with
    fixed algebra su(5) + su(5) have Kac coordinates 1 on the node of mark 5 of affine E8 and 0 elsewhere."""
    from physics.math.e8 import THETA
    s = _sa().kac_coordinates()
    assert sum(s) == 1 and s[0] == 0 and THETA[s.index(1) - 1] == 5


def test_the_grades_from_the_weights_are_the_theta_quotient() -> None:
    """Frenkel and Kac 1980: dim of grade n of the basic module = coefficient of Theta_E8 / eta^8 (1, 248, 4124, 34752);
    here summed over the lattice's points, each with its multiplicity from Freudenthal's formula."""
    from physics.math.e8 import bracket
    assert _sa().grade_dimensions_from_weights(3) == bracket.level_one_dimensions(3)


def test_freudenthal_holds_point_by_point() -> None:
    """Kac (11.14.1) at non-dominant weights Lambda_0 + lambda - d delta (lambda nought, roots, norm-4 vectors; and a
    norm-8 vector, outside the support at small d, multiplicity nought) agrees with the affine-Weyl value p_8(d - |lambda|^2/2)."""
    sa = _sa()
    for lam in [(0,) * 8, (1, 0, 0, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 0, 0, -1), (2, 3, 4, 6, 5, 4, 3, 2),
                (2, 0, 0, 0, 0, 0, 0, 0), (1, 0, 1, 0, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0, 0, 1), (0, 1, 0, 0, 0, 0, 0, -1)]:
        for d in range(0, 4):
            if d or any(lam):
                assert sa.freudenthal_at(lam, d) == sa.weight_multiplicity(lam, d)


def test_e8s_theta_is_five_glued_products() -> None:
    """Conway and Sloane, SPLAG ch. 4 (E8 = A4 + A4 glued by Z/5); in the module's language the conformal embedding
    SU(5)_1 x SU(5)_1 in (E8)_1 (Kac ch. 12): Theta_E8 = sum_k Theta_(A4 + k) Theta_(A4' + sigma(k)), the depth k on the
    screen paired one to one with a coset of A4'."""
    sa = _sa()
    assert sa.glue_is_a_bijection()
    assert sa.glued_theta(3) == sa.e8_theta(3)


@expected_failure("the module's weight on a five-fold point is a function of |s|^2 + |h|^2 and the depth only, kept by "
                  "the star map: the pentagonal windows are the lattice's Delone cells, not read off the module (run 2756)")
def test_the_windows_are_the_modules_own() -> None:
    """The owner (16 Dec): the screen lives in E8's algebra, the part is the whole. As a target on the module: the windows of
    the cut-and-project are the module's own, which needs the module's states on a point of A4* to tell the screen
    plane from the window plane: some point whose weight changes under the star map sigma_2 (modem.screen.screen_depth)."""
    assert _sa().star_map_changes_a_weight(radius=4, grade=10)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
