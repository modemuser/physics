"""The cube of physics in code: constants as exponent vectors, laws at corners, corner laws multiply by XOR (run 2545)."""
from __future__ import annotations

from fractions import Fraction

from physics.math import cube as C


def test_the_four_constants_are_independent_and_one_square_root_short_of_the_units() -> None:
    """Over the base units (M, L, T, bit) the rows c, hbar, G, k_B have determinant -2 (+2 over the SI's (M, L, T, K)):
    no product of them is a pure number, and the units need one square root (the Planck units' 1/2). With Lambda the
    kernel is one line: Lambda hbar G / c^3."""
    assert C.determinant(("c", "hbar", "G", "k_B")) == -2
    assert C.pure_numbers(("c", "hbar", "G", "k_B")) == []
    assert C.pure_numbers(("c", "hbar", "G", "k_B", "Lambda")) == [{"c": -3, "hbar": 1, "G": 1, "Lambda": 1}]


def test_the_cube_over_mass_length_time_and_the_bit() -> None:
    """Target (run 2769, 16 Dec): the base units are (M, L, T, bit). Entropy is counted in bits, so k_B = (0,0,0,1)
    is the bit's own axis (k_B ln 2 = one bit in J/K), and temperature is derived, an energy per bit, eps = k_B T ln 2:
    the kelvin is M L^2 T^-2 bit^-1. The determinant 2 sits whole in c, hbar, G over (M, L, T): -2 there, times 1."""
    assert C.UNITS == ("M", "L", "T", "bit")
    assert C.CONSTANTS["k_B"] == (0, 0, 0, 1)
    assert C.KELVIN == (1, 2, -2, -1)
    assert C.determinant(("c", "hbar", "G"), units=("M", "L", "T")) == -2
    assert C.determinant(("c", "hbar", "G", "k_B")) == C.determinant(("c", "hbar", "G"), units=("M", "L", "T")) * 1


def test_in_bits_k_B_leaves_every_law_and_two_in_between_laws_move_to_hbar() -> None:
    """Target (run 2769): written in bits (S in bits, eps = k_B T ln 2 for k_B T) every law loses k_B, its power going
    into a power of ln 2 (k_B^n -> (ln 2)^-n), and the cube folds onto the hbar-G face. Before: four in between
    (Stefan-Boltzmann k_B^4/hbar^3, the thermal wavelength hbar^2/k_B, Hawking's luminosity and lifetime). After: the
    first two are hbar^-3 and hbar^2, the corner hbar; only Hawking's luminosity and lifetime (G^2) stay in between.
    The ideal gas, Boltzmann's factor and equipartition move to the origin: pure counting, p V = N eps / ln 2."""
    for name in C.LAWS:
        for (e, coeff, ln2) in C.in_bits(name):
            assert e[2] == 0, name
    assert C.in_bits("Stefan-Boltzmann")[0][2] == -4 and C.in_bits("Hawking temperature")[0][2] == 1
    before = {n for n in C.LAWS if not C.is_corner_law(n)}
    after = {n for n in C.LAWS if not C.is_corner_law(n, bits=True)}
    assert before == {"Stefan-Boltzmann", "Hawking luminosity", "Hawking lifetime", "thermal wavelength"}
    assert after == {"Hawking luminosity", "Hawking lifetime"}
    assert C.corner("Stefan-Boltzmann", bits=True) == C.corner("thermal wavelength", bits=True) == (1, 0, 0)
    assert {n for n in C.LAWS if C.corner(n, bits=True) == (0, 0, 0)} == {"ideal gas", "Boltzmann factor",
                                                                          "equipartition"}
    assert all(C.corner(n, bits=True)[2] == 0 for n in C.LAWS)
    assert C.corner("Hawking temperature", bits=True) == C.corner("Bekenstein-Hawking", bits=True) == (1, 1, 0)
    assert C.corner("Jeans", bits=True) == (0, 1, 0) and C.corner("Unruh", bits=True) == (1, 0, 0)


def test_smarr_in_bits_the_ln_2_cancels() -> None:
    """eps_H S_bits = (ln 2 hbar c^3/(8 pi G M)) (4 pi G M^2/(hbar c ln 2)) = M c^2 / 2: origin, 1/2, no ln 2 left."""
    e, coeff, ln2 = C.product_in_bits("Hawking temperature", "Bekenstein-Hawking")
    assert e == (0, 0, 0) and coeff == (Fraction(1, 2), 0) and ln2 == 0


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


def test_the_rotated_cube_the_constants_over_length_mass_and_the_bit() -> None:
    """With c = 1 the base units are length, mass and the bit: hbar = L M and G = L / M are roots e_i +- e_j, the two
    diagonals of the length-mass face at right angles (the Planck units their half sums, l_P^2 = hbar G,
    m_P^2 = hbar / G); k_B = bit is an axis of length one, not a root (over the SI's (L, M, K) it was the root M/K of
    D3). In bits every law lies on the length-mass face, and every corner law sits on a root, a doubled axis or the
    origin: Jeans (k_B/G before, on neither) is G alone, Unruh and Wien hbar; Hawking's temperature and the
    Bekenstein-Hawking entropy hbar/G = M^2, the doubled mass axis; the ideal gas, Boltzmann's factor and
    equipartition the origin. The roots holding laws: hbar and G."""
    assert C.over_axes("hbar") == (1, 1, 0) and C.over_axes("G") == (1, -1, 0) and C.over_axes("k_B") == (0, 0, 1)
    assert C.gram(("hbar", "G", "k_B")) == ((2, 0, 0), (0, 2, 0), (0, 0, 1))
    places = {n: C.place_on_axes(n, bits=True) for n in C.LAWS if C.is_corner_law(n, bits=True)}
    assert not {n for n, p in places.items() if p == "neither"}, places
    assert places["Jeans"] == places["Unruh"] == places["Stefan-Boltzmann"] == "root"
    assert places["Planck length"] == places["Hawking temperature"] == places["Bekenstein-Hawking"] == "doubled axis"
    assert {n for n, p in places.items() if p == "origin"} == {"ideal gas", "Boltzmann factor", "equipartition"}
    assert sorted(C.positive_roots_filled(bits=True)) == [(0, 1, 0), (1, 0, 0)]


def test_the_rotated_cube_over_the_sis_length_mass_and_kelvin() -> None:
    """Before (run 2545, the SI's frame, the kelvin a base unit): hbar = L M, G = L / M, k_B = M / K, roots of D3; of
    the 28 corner laws Jeans (k_B / G) was the one on neither; five of six positive roots held laws."""
    assert C.over_axes("k_B", frame="SI") == (0, 1, -1)
    assert C.gram(("hbar", "G", "k_B"), frame="SI") == ((2, 0, 1), (0, 2, -1), (1, -1, 2))
    places = {n: C.place_on_axes(n, frame="SI") for n in C.LAWS if C.is_corner_law(n)}
    assert {n for n, p in places.items() if p == "neither"} == {"Jeans"}, places
    assert sorted(C.positive_roots_filled(frame="SI")) == [(0, 0, 1), (0, 1, 0), (1, -1, -1), (1, 0, -1), (1, 0, 0)]


def test_the_frames_are_named_by_their_axes() -> None:
    """Each frame is read over its own named axes: (L, M, bit), the SI's (L, M, Theta), and (tick, bit); a constant
    has one exponent per axis, and a frame that is neither is refused (before, any other word was read as 'bit')."""
    assert set(C.FRAMES) == {"bit", "SI"}
    assert C.FRAMES["bit"] == (C.FRAME_AXES, C.ON_FRAME_AXES) and C.FRAMES["SI"] == (C.SI_FRAME_AXES, C.ON_SI_FRAME_AXES)
    for axes, on in C.FRAMES.values():
        assert all(len(v) == len(axes) for v in on.values()), (axes, on)
        assert len(C.over_axes((1, 1, 1), frame="SI" if axes is C.SI_FRAME_AXES else "bit")) == len(axes)
    assert all(len(v) == len(C.TICK_AND_BIT) for v in C.ON_TICK_AND_BIT.values())
    assert len(C.over_tick_and_bit("G")) == len(C.TICK_AND_BIT)
    try:
        C.over_axes("hbar", frame="no such frame")
    except ValueError as err:
        assert "no such frame" in str(err), err
    else:
        raise AssertionError("an unknown frame was read as the bit's")


def main() -> int:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
