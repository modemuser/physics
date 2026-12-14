"""The cube of physics in code: constants as exponent vectors, laws at corners, corner laws multiply by XOR (run 2545)."""
from __future__ import annotations

from fractions import Fraction

from physics import cube as C


def test_the_four_constants_are_independent_and_one_square_root_short_of_the_units() -> None:
    """Over (M, L, T, Theta) the rows c, hbar, G, k_B have determinant 2: no product of them is a pure number, and the
    units need one square root (the Planck units' 1/2). With Lambda the kernel is one line: Lambda hbar G / c^3."""
    assert C.determinant(("c", "hbar", "G", "k_B")) == 2
    assert C.pure_numbers(("c", "hbar", "G", "k_B")) == []
    assert C.pure_numbers(("c", "hbar", "G", "k_B", "Lambda")) == [{"c": -3, "hbar": 1, "G": 1, "Lambda": 1}]


def test_corner_laws_and_in_between_laws() -> None:
    """A corner law: every dimensionless group's primitive exponent vector over (hbar, G, k_B) has entries in -1, 0, 1.
    The in-between laws are the four that integrate over a continuum: Stefan-Boltzmann (the spectrum), Hawking's
    luminosity and lifetime (the mass lost), the thermal wavelength (phase space)."""
    between = {name for name in C.LAWS if not C.is_corner_law(name)}
    assert between == {"Stefan-Boltzmann", "Hawking luminosity", "Hawking lifetime", "thermal wavelength"}, between
    assert C.corner("Hawking temperature") == C.corner("Bekenstein-Hawking") == (1, 1, 1)
    assert C.corner("Unruh") == (1, 0, 1) and C.corner("Chandrasekhar") == (1, 1, 0) and C.corner("Jeans") == (0, 1, 1)


def test_smarr_hawkings_temperature_times_the_entropy_is_classical_with_one_half() -> None:
    """T_H S_BH = (hbar c^3/(8 pi G M k_B)) (4 pi k_B G M^2/(hbar c)) = M c^2/2: hbar, G, k_B cancel, the corner is the
    origin, (1,1,1) XOR (1,1,1) = (0,0,0), and the pure number left is 1/2."""
    e, coeff = C.product("Hawking temperature", "Bekenstein-Hawking")
    assert e == (0, 0, 0) and coeff == (Fraction(1, 2), 0)


def test_corner_groups_multiply_by_xor() -> None:
    """For every pair of corner groups, a product or quotient that is again a corner group sits at the XOR of their
    corners (parity is additive, and for entries in -1, 0, 1 parity is the support)."""
    closed, total = C.xor_closures()
    assert total > 0 and all(ok for ok in closed.values()), [k for k, ok in closed.items() if not ok]


def test_the_rotated_cube_the_constants_are_diagonals_of_length_mass_temperature() -> None:
    """With c = 1 the links are length, mass and temperature, and the constants are their diagonals:
    hbar = L M, G = L / M, k_B = M / Theta (roots e_i +- e_j of D3 = A3). hbar and G are the two diagonals of the
    length-mass face, at right angles; the Planck units are the half sums (l_P^2 = hbar G, m_P^2 = hbar / G,
    T_P^2 = hbar / (G k_B^2)): the 1/2 in them is the turn by 45 degrees. Of the 24 corner laws 23 sit on a root or on
    a doubled link. Of the six positive roots five hold laws: hbar, G, k_B, hbar/k_B (Unruh, Wien, Bekenstein's bound) and
    hbar/(G k_B) (Hawking, Bekenstein-Hawking); the sixth, G k_B (L / Theta), holds none of the 28, and Jeans (k_B / G)
    is the one corner law on neither."""
    assert C.over_links("hbar") == (1, 1, 0) and C.over_links("G") == (1, -1, 0) and C.over_links("k_B") == (0, 1, -1)
    assert C.gram(("hbar", "G", "k_B")) == ((2, 0, 1), (0, 2, -1), (1, -1, 2))
    places = {n: C.place_on_links(n) for n in C.LAWS if C.is_corner_law(n)}
    assert {n for n, p in places.items() if p == "neither"} == {"Jeans"}, places
    assert places["Hawking temperature"] == places["Unruh"] == "root" and places["Planck length"] == "doubled link"
    assert sorted(C.positive_roots_filled()) == [(0, 0, 1), (0, 1, 0), (1, -1, -1), (1, 0, -1), (1, 0, 0)]
    assert C.over_links((0, 1, 1)) == (1, 0, -1)                     # G k_B: the empty root


def main() -> int:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
