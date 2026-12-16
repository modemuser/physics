"""The screen in E8's algebra: the layered Penrose screen as the shadow of the algebra itself (Tom, 16 Dec: "I wonder
if that screen somehow lives in E8 in the algebra, because then it would be literally true how the whole net comes from
E8, like the part is the whole and the whole is the part").

What stands (records): the layered screen is E8's lattice cut and projected onto the tick's five-fold plane, point for
point the vertex set of a Penrose rhombus tiling, a holon's depth its class in A4*/A4 = Z/5 (CRY-NEW-525); screen and
window are Galois conjugates swapped by a Weyl element, and the depths carry 40 roots at depth 0 and 50 at each of
depths 1 to 4, as Georgi and Glashow's 10, 5bar, 5, 10bar (CRY-NEW-542); E8's algebra is built in the package, with E9's
level-one module (e8.bracket, CRY-NEW-524). The targets below state the screen as the algebra's own objects: the depth as
a grading of the 248, the screen's points as the weights of E9's basic module, each with its multiplicity. Awaited
module: physics.modem.screen_algebra.
"""
from __future__ import annotations

from physics.tests.targets import expected_failure, run_module


def _sa():
    from physics.modem import screen_algebra  # type: ignore[attr-defined]
    return screen_algebra


def test_one_holon_spans_every_point() -> None:
    """The part is the whole, as a lattice: E8's Cartan matrix has determinant 1, so the lattice the 240 roots of one
    holon span is its own dual and holds the weights of every representation (Conway and Sloane, SPLAG ch. 4 sec. 8.1):
    every point the screen can show is a sum of one holon's roots."""
    from physics.e8 import CARTAN, exact_inverse
    inv = exact_inverse(CARTAN)
    assert all(x.denominator == 1 for row in inv for x in row)


@expected_failure("the depth is computed on the lattice (modem.screen_depth), not yet as an automorphism of the algebra")
def test_the_depth_is_a_grading_of_the_algebra() -> None:
    """Kac, Infinite-dimensional Lie algebras (3rd ed.) ch. 8: an inner automorphism of order 5 of e8 with fixed algebra
    su(5) + su(5); its eigenspaces on the 248 have dimensions 48 (depth 0: 40 roots and the 8 Cartan directions) and 50 at
    each of the four other depths (Slansky, Phys. Rep. 79 (1981) table: 248 = (24,1) + (1,24) + (10,5bar) + (5,10) +
    (5bar,10bar) + (10bar,5)). The package's automorphism, from the tick, with these dimensions, and its grading of the
    roots equal to modem.screen_depth's depth."""
    sa = _sa()
    assert sa.eigenspace_dimensions() == {0: 48, 1: 50, 2: 50, 3: 50, 4: 50}
    assert sa.grading_agrees_with_screen_depth()


@expected_failure("the weights of E9's basic module and their multiplicities are not computed point by point; "
                  "e8.bracket.level_one_dimensions gives only the total of each grade")
def test_the_screen_points_are_the_basic_modules_weights() -> None:
    """Frenkel and Kac, Invent. Math. 62 (1980) 23; Kac ch. 12: the weights of affine E8's basic module are Lambda_0 +
    lambda - (n + |lambda|^2/2) delta for every lambda in E8's lattice, the multiplicity at n steps below the top p_8(n) =
    1, 8, 44, 192, 726, 2464 (the coefficients of prod (1 - q^k)^-8). The package's multiplicities, point by point."""
    sa = _sa()
    assert [sa.weight_multiplicity_below_top(n) for n in range(6)] == [1, 8, 44, 192, 726, 2464]


@expected_failure("the layered screen is not yet read off the algebra's module")
def test_the_layered_screen_is_the_modules_shadow() -> None:
    """The layered Penrose screen of CRY-NEW-525 (de Bruijn's pentagrid set, point for point) equals the cut-and-project
    shadow of the basic module's weights at one grade, each point's depth its weight's class in A4*/A4, inside a disc of
    radius 6 on the screen."""
    assert _sa().screen_from_module_equals_layered_screen(radius=6)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
