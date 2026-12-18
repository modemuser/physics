"""The one 2 (run 2784; the owner, 17 Dec: "It's the only 2. It's weird. ... Or did it just dissolve in the modem?").
LEVEL 1 (laws and guards, fast; CODATA pins for the five textbook forms).

Every stray 2 of the package, traced to its source. The test of one source: scale E8's form so <theta, theta> = N,
<x, y>_N = (N/2) <x, y> (the tick's Cartan integers do not see N); a 2 that moves with N is <theta, theta>. A second
probe: the number of space directions d (3 observed: d = n - 9 at n = 12); a 2 that moves with d is d - 1, the
dimension of a horizon.

Targets (the list comes first; a miss stays an expected failure stating the target):
  1  the census: every 2 of a law or a reading traced to its source in code
  2  which 2s are <theta, theta>: the modem's (the size-two bit, the half-norm One, the mirror level, spin 1/2)
  3  the five textbook forms under the whole and the cosine reading: lambda_C r_s = 2 l_P^2, S = A/(4 l_P^2),
     T_H via Smarr, Landauer's k_B T ln 2, m_p = m_P sqrt(alpha_G)
  4  where in the modem the 2 is absorbed and where it passes to the observer
  5  the owner's one 2: every stray 2 is <theta, theta> and one reading collapses them
"""
from __future__ import annotations

import math
from fractions import Fraction

from physics import config
from physics.data import codata
from physics.math import alphabet
from physics.math import cube as C
from physics.math.counts import DAY
from physics.math.e8 import CARTAN, ROOTS, THETA, inner, reflection
from physics.tests.targets import expected_failure, run_module

NORMS = (1, 2, 3, 4, 6)


def _value(name: str) -> float:
    return codata.value(name)[0]


def _unc(name: str) -> float:
    return codata.value(name)[1]


def _hbar() -> float:
    return _value("Planck constant") / alphabet.turn()


def _row(name: str):
    from physics.modem import twos
    (row,) = [r for r in twos.census() if r.name == name]
    return row


# ---------------------------------------------------------------- 1: the census

def test_the_census_traces_every_two() -> None:
    """Target (the brief's census): every factor 2 or 1/2 in a law or a reading of the package, with the value it has
    at the package's norm (N = 2) and in three space directions, and its source decided by the two probes: a 2 that
    moves with N is <theta, theta>; one that moves with d is d - 1; the rest carry their own source (the reflection's
    integer, a borrowed coefficient, the full turn, a count of two), each traced by a test of this module."""
    from physics.modem import twos
    rows = twos.census()
    names = {r.name for r in rows}
    for must in ("size-two bit, raw", "the half-norm One", "the mirror level", "the stack's jump at the size-two tick",
                 "whole over cosine", "spin 1/2 under theta's su(2)", "det(c, hbar, G)", "G's tick exponent",
                 "Gram determinant of hbar and G", "Smarr's 1/2", "the mass scale's 1/2", "lambda_C r_s = 2 l_P^2",
                 "S = A/(4 l_P^2)", "hbar = h/(2 pi)", "Landauer's ln 2", "u = 2 omega - 1",
                 "two carriers of the size-two bit a tick", "Heisenberg's 1/2", "equipartition's 1/2"):
        assert must in names, must
    for r in rows:
        assert r.source in twos.SOURCES, r
        assert r.value in (2, 4), r                         # a 2, a 1/2 read as its 2, or a 2 squared
        assert r.test.startswith("test_"), r
        assert r.test in globals(), r
        if r.moves_with_norm:
            assert r.source == "<theta, theta>", r
        elif r.moves_with_directions:
            assert r.source == "d - 1", r


# ---------------------------------------------------------------- 2: which 2s are <theta, theta>

def test_the_tick_does_not_see_the_root_norm() -> None:
    """Target (any reflection group): the reflections and the tick are the same for every scale of the form: the Cartan
    integers 2 <a_i, a_j>_N / <a_i, a_i>_N are E8's Cartan matrix for every N, and the reflection
    x -> x - 2 (<x, v>_N / <v, v>_N) v is the package's x -> x - <x, v> v. So the 2 of a reflection is in every N; at
    N = 2 it is <v, v>, and the package writes it there."""
    from physics.modem import twos
    for n in NORMS:
        assert twos.cartan_integers(n) == tuple(tuple(int(x) for x in row) for row in CARTAN), n
        for v in (THETA, ROOTS[0], ROOTS[17]):
            assert (twos.reflection_at(v, n) == reflection(v)).all(), (n, v)


def test_the_raw_size_two_bit_is_theta_theta() -> None:
    """Target (Cauchy-Schwarz on E8's roots): the raw read-out <w^t alpha, theta>_N is (N/2) g, its largest size
    <theta, theta>_N = N, only where w^t alpha = +-theta: the size-two bit moves with the norm; it IS <theta, theta>."""
    from physics.modem import twos
    for n in NORMS:
        assert twos.size_two_raw(n) == n, n
    assert _row("size-two bit, raw").moves_with_norm and _row("size-two bit, raw").source == "<theta, theta>"


def test_the_stacks_jump_keeps_its_two_for_every_norm() -> None:
    """Target (E9's stack, s_0 (alpha, n) = (s_theta alpha, n + <alpha, theta>)): the level jumps by the reflection's
    integer 2 <x, theta>_N / <theta, theta>_N, the package's whole bit g, for every N; at theta it is 2 = <theta,
    theta^vee>, the Cartan matrix's diagonal. The whole bit is N-free; its 2 is the reflection's."""
    from physics.modem import readout
    from physics.modem import twos
    for n in NORMS:
        assert all(twos.weight_bits(r, n) == readout.bits(r) for r in ROOTS), n
        assert twos.size_two_weight(n) == 2
    assert _row("the stack's jump at the size-two tick").source == "the reflection's 2"


def test_the_cosine_reading_is_spin_under_thetas_su2() -> None:
    """Target (su(2) of the highest root: e_theta, f_theta, h_theta = theta^vee): every root lies in a theta-string of
    spin j, and its h_theta-weight is 2m = <x, theta^vee> = g: the whole bit is the weight 2m, the cosine reading
    h = g/2 is the spin projection m, and every root is the top or bottom of its string, j = |h|. Spin 1/2 on the 112
    roots with g odd, spin 1 on +-theta (the adjoint's triplet with theta^vee), spin 0 on 126. So spin's 1/2 and the
    factor between the two readings are one 2, the Cartan diagonal <theta, theta^vee> = 2."""
    from physics.modem import twos
    from physics.modem.stack import bit_readings as BR
    spins = {}
    for r in ROOTS:
        h = Fraction(inner(r, THETA), 2)
        assert twos.theta_string_spin(r) == abs(h), r
        assert twos.spin_bits_of(r, 4) == h == BR.velocity(inner(r, THETA), "cosine"), r
        spins[abs(h)] = spins.get(abs(h), 0) + 1
    assert spins == {Fraction(1, 2): 112, Fraction(1): 2, Fraction(0): 126}


def test_the_one_is_the_norm_in_thetas_unit() -> None:
    """Target (CRY-NEW-556: 1 = <alpha, alpha>/2 = h^2 + tau^2): the One of a chronon is its norm in theta's unit,
    <alpha, alpha>_N / <theta, theta>_N = 1 for every N; the half-norm <alpha, alpha>_N / 2 is the One only at N = 2.
    The 2 of the half-norm is <theta, theta>; and h^2 + tau^2 = 1 on every root for every N with
    tau^2 = <x_perp, x_perp>_N / <theta, theta>_N."""
    from physics.modem import twos
    for n in NORMS:
        for r in ROOTS:
            assert twos.norm_in_thetas_unit(r, n) == 1
            assert twos.half_norm(r, n) == Fraction(n, 2)
            h, tau2 = twos.along_and_across_at(r, n)
            assert h * h + tau2 == 1, (n, r)
    assert _row("the half-norm One").moves_with_norm


# ---------------------------------------------------------------- 2b: the 2s that ride on G are d - 1

def test_the_cubes_two_is_the_horizons_dimension() -> None:
    """Target (Newton's law in d space directions, F = G m^2 / r^(d - 1)): det(c, hbar, G) over (M, L, T) is 1 - d,
    G's tick exponent d - 1, the Gram determinant of hbar and G over (L, M) (d - 1)^2; at d = 3 (the space directions
    of E12, n - 9 at n = 12) the package's -2, 2 and 4. The cube's 2 is the dimension of a horizon."""
    from physics.observer.spacetime.higher import space_dim
    for d in range(2, 8):
        assert C.determinant_in(d) == 1 - d
        assert C.tick_exponent_of_newton(d) == d - 1
        assert C.gram_determinant_in(d) == (d - 1) ** 2
    d = space_dim(12)
    assert C.determinant_in(d) == C.determinant(("c", "hbar", "G"), units=("M", "L", "T")) == -2
    assert C.tick_exponent_of_newton(d) == C.over_the_tick("G") == 2
    assert C.gram_determinant_in(d) == 4
    for name in ("det(c, hbar, G)", "G's tick exponent", "Gram determinant of hbar and G"):
        assert _row(name).moves_with_directions and not _row(name).moves_with_norm, name


def test_smarrs_half_is_the_horizons_dimension() -> None:
    """Target (Smarr 1973: M = 2 T S for a Schwarzschild hole; in d space directions (d - 1) T S = (d - 2) M): Euler's
    theorem on S ~ M^((d - 1)/(d - 2)) gives T S / M = (d - 2)/(d - 1), the textbook product T_H S_BH = M c^2/2 at
    d = 3: Smarr's 2 is d - 1."""
    for d in range(3, 8):
        assert C.smarr_ratio(d) == Fraction(d - 2, d - 1)
    e, coeff = C.product("Hawking temperature", "Bekenstein-Hawking")
    assert e == (0, 0, 0) and coeff == (C.smarr_ratio(3), 0)
    assert _row("Smarr's 1/2").source == "d - 1"


def test_the_mass_scales_half_is_the_horizons_dimension() -> None:
    """Target (alpha_G = G m^2/(hbar c); in d directions G m^(d - 1)): m/m_P = alpha_G^(1/(d - 1)), so the package's
    127/2 halvings at the hinge are the 127 of alpha_G over d - 1 = 2."""
    from physics.modem.modulation import mass_scale
    for d in range(2, 8):
        assert C.mass_power_in_alpha_G(d) == d - 1
    assert mass_scale.halvings_exponent(Fraction(-1, 4)) * C.mass_power_in_alpha_G(3) == 127
    assert _row("the mass scale's 1/2").source == "d - 1"


# ---------------------------------------------------------------- 2c: the 2s with their own sources

def test_the_two_of_u_is_the_two_shares() -> None:
    """Target (the projection, u = omega - alpha): with alpha + omega = 1, u = 2 omega - 1, so the reading point
    omega = 3/8 gives u = -1/4; the 2 is the count of the shares (a tick empty or carrying a bit), and the shares are
    counts of g != 0, the same under every reading of the bit and every N."""
    from physics.modem import readout
    from physics.modem import twos
    from physics.modem.stack import bit_readings as BR
    assert alphabet.u_from_shares(Fraction(5, 8), Fraction(3, 8)) == Fraction(-1, 4)
    assert twos.u_slope() == 2
    for r in ROOTS:
        e, q = readout.counts(r)
        for reading in BR.READINGS:
            with config.override(bit_reading=reading):
                assert sum(1 for g in readout.bits(r) if BR.velocity(g) != 0) == q
        for n in NORMS:
            assert sum(1 for g in twos.raw_bits(r, n) if g != 0) == q
            assert sum(1 for g in twos.weight_bits(r, n) if g != 0) == q
        assert e + q == DAY
    assert _row("u = 2 omega - 1").source == "the count of two"
    assert _row("Landauer's ln 2").source == "the count of two"


def test_the_two_of_hbar_is_the_full_turn() -> None:
    """Target (Planck: h = 2 pi hbar): the 2 of 2 pi is a full turn over a half turn, the model's unit."""
    assert alphabet.turn() / alphabet.half_turn() == 2
    assert _row("hbar = h/(2 pi)").source == "the full turn"


def test_the_borrowed_coefficients_do_not_read_the_bit() -> None:
    """Target (Schwarzschild, Heisenberg, equipartition as the textbooks write them, cube.LAWS): their 2s are the
    textbooks' coefficients; lambda_C r_s / l_P^2 is Schwarzschild's 2 for every flip rate, so for every reading of
    the bit, and the 4 tick-squares a nat of horizon are its square."""
    for nu in (Fraction(1, 2), Fraction(1, 4), Fraction(7, 5)):
        assert math.isclose(C.compton_links(nu) * C.schwarzschild_links(nu), 2, rel_tol=1e-14)
    assert C.horizon_area_per_nat() == C.two_lengths_coefficient() ** 2 == 4
    for name in ("lambda_C r_s = 2 l_P^2", "S = A/(4 l_P^2)", "Heisenberg's 1/2", "equipartition's 1/2"):
        assert _row(name).source == "a borrowed coefficient" and not _row(name).moves_with_norm, name


# ---------------------------------------------------------------- 3: the five textbook forms under both readings

def _both_readings(check) -> None:
    for reading in ("whole", "cosine"):
        with config.override(bit_reading=reading):
            from physics.modem.stack import bit_readings as BR
            assert BR.velocity(2) == (2 if reading == "whole" else 1)        # the override reaches the modem
            check()


def test_lambda_c_r_s_is_two_planck_areas_under_both_readings() -> None:
    """Target (Compton; Schwarzschild; CODATA 2022): lambda_C r_s = 2 l_P^2, the electron's reduced Compton wavelength
    times r_s = 2 G m_e / c^2 over CODATA's Planck length squared, and the package's (2/pi)/nu times pi nu for the
    electron's bits per tick read by the ledger's reading."""
    from physics.modem import readout
    from physics.observer import dictionary

    def check():
        from physics.modem.stack import bit_readings as BR
        roots = dictionary.body_roots("electron")
        nu = sum(abs(Fraction(BR.velocity(g))) for r in roots for g in readout.bits(r)) / 30
        assert math.isclose(C.compton_links(nu) * C.schwarzschild_links(nu), 2, rel_tol=1e-14)
        c, G = _value("speed of light in vacuum"), _value("Newtonian constant of gravitation")
        lc, me, lp = _value("reduced Compton wavelength"), _value("electron mass"), _value("Planck length")
        r_s = 2 * G * me / c ** 2
        rel_err = math.hypot(_unc("reduced Compton wavelength") / lc, _unc("Newtonian constant of gravitation") / G,
                             _unc("electron mass") / me, 2 * _unc("Planck length") / lp)
        assert math.isclose(lc * r_s / lp ** 2, 2, rel_tol=rel_err)
    _both_readings(check)


def test_bekenstein_hawking_is_a_quarter_area_under_both_readings() -> None:
    """Target (Bekenstein 1973, Hawking 1975): S = A/(4 l_P^2) nats, l_P CODATA's Planck length; the package's
    entropy in bits (observer.matter.thermo.bits) times ln 2 for a hole of a solar mass's order."""
    from physics.observer.matter.thermo import bits

    def check():
        m = 2.0e30
        c, G, lp = _value("speed of light in vacuum"), _value("Newtonian constant of gravitation"), _value("Planck length")
        area = 4 * alphabet.half_turn() * (2 * G * m / c ** 2) ** 2
        nats = bits.bekenstein_hawking_entropy(m) * math.log(2)
        rel_err = math.hypot(2 * _unc("Newtonian constant of gravitation") / G, 2 * _unc("Planck length") / lp)
        assert math.isclose(nats, area / (4 * lp ** 2), rel_tol=rel_err)
    _both_readings(check)


def test_hawking_via_smarr_under_both_readings() -> None:
    """Target (Hawking 1975; Smarr 1973): eps_H S_bits = M c^2/2 for any mass, with CODATA's c, G, hbar."""
    from physics.observer.matter.thermo import bits

    def check():
        c = _value("speed of light in vacuum")
        for m in (1.0e12, 2.0e30):
            got = bits.hawking_energy_per_bit(m) * bits.bekenstein_hawking_entropy(m)
            assert math.isclose(got, m * c ** 2 / 2, rel_tol=1e-12), m
    _both_readings(check)


def test_landauer_under_both_readings() -> None:
    """Target (Landauer 1961): erasing a bit at temperature T costs at least k_B T ln 2, CODATA's k_B."""
    from physics.observer.matter.thermo import bits

    def check():
        for t in (1.0, 300.0):
            got = bits.landauer_heat(1, bits.energy_per_bit(t))
            assert math.isclose(got, _value("Boltzmann constant") * t * math.log(2), rel_tol=1e-12)
    _both_readings(check)


def test_the_proton_mass_is_planck_mass_times_root_alpha_g_under_both_readings() -> None:
    """Target (CODATA 2022): m_p = m_P sqrt(alpha_G), alpha_G = G m_p^2/(hbar c), m_P CODATA's Planck mass."""
    from physics.modem.modulation import mass_scale

    def check():
        c, G, m_p = _value("speed of light in vacuum"), _value("Newtonian constant of gravitation"), _value("proton mass")
        m_P = _value("Planck mass")
        alpha_g = G * m_p ** 2 / (_hbar() * c)
        rel_err = math.hypot(0.5 * _unc("Newtonian constant of gravitation") / G,
                             _unc("proton mass") / m_p, _unc("Planck mass") / m_P)
        assert math.isclose(mass_scale.body_over_planck(alpha_g) * m_P, m_p, rel_tol=rel_err)
    _both_readings(check)


# ---------------------------------------------------------------- 4: where the modem absorbs the 2

def test_where_the_modem_absorbs_the_two() -> None:
    """Target (the modem's three readings: the read-out g, the stack n, the projection u): read whole, the size-two
    bit passes to the stack, whose level n jumps by 2 at the tick a root stands on theta; read in the cosine it is
    h = 1, the One (h^2 = 1, tau^2 = 0: the tick light-like), and the mirror level l = n + <alpha, theta>/2 moves in
    halves, never by more than one. The stack itself does not read the ledger's reading: under either, n jumps by 2.
    The projection's u = 2 omega - 1 reads the shares, which no reading of the bit changes."""
    from physics.modem.stack import bit_readings as BR
    from physics.modem.stack import levels
    from physics.modem.stack import size_two as S2
    from physics.modem import readout
    root, t, g = S2.size_two()[0]
    assert abs(g) == 2
    jumps = [levels.stack_level_after(root, s + 1) - levels.stack_level_after(root, s) for s in range(30)]
    assert max(abs(j) for j in jumps) == 2
    assert BR.velocity(g, "cosine") in (1, -1) and BR.own_time_squared(g, "cosine") == 0
    assert BR.own_time_squared(g, "whole") == -3
    steps = S2.mirror_level_steps(root)
    assert max(abs(x) for x in steps) <= 1 and {x.denominator for x in steps} <= {1, 2}
    for reading in ("whole", "cosine"):
        with config.override(bit_reading=reading):
            assert [levels.stack_level_after(root, s + 1) - levels.stack_level_after(root, s) for s in range(30)] == jumps
            assert readout.counts(root) == (sum(1 for x in readout.bits(root) if x == 0),
                                            sum(1 for x in readout.bits(root) if BR.velocity(x) != 0))
    assert _row("the size-two step as the places read it").source == "the reflection's 2"


# ---------------------------------------------------------------- 5: the owner's one 2

@expected_failure("the 2s split into five sources: <theta, theta> (the reflection's 2: the size-two bit, the half-norm "
                  "One, the mirror level, spin 1/2), d - 1 (det(c, hbar, G), G at tick^2, Smarr's 1/2, the mass "
                  "scale's 1/2), a borrowed coefficient (Schwarzschild's 2 in lambda_C r_s and S = A/4, Heisenberg's "
                  "and equipartition's 1/2), the full turn (2 pi) and the count of two (u = 2 omega - 1, ln 2)")
def test_every_two_is_theta_theta() -> None:
    """Target (the owner, 17 Dec: "It's the only 2"): every stray 2 of the census is <theta, theta> = 2, one source."""
    from physics.modem import twos
    assert twos.families() == {"<theta, theta>"}


@expected_failure("the cube's 2 moves with the number of space directions (det = 1 - d) and not with the root norm: "
                  "it is the dimension of a horizon, d - 1 = n - 10 at n = 12, the same number as <theta, theta> at "
                  "d = 3 only")
def test_the_cubes_two_is_theta_theta() -> None:
    """Target (run 2777's lead): the 2 of det(c, hbar, G), G at tick^2, is <theta, theta>: it moves with the root
    norm N."""
    assert _row("det(c, hbar, G)").moves_with_norm


@expected_failure("Schwarzschild's 2 is the textbook's coefficient (r_s = 2 G M/c^2, escape at v^2/2 = G M/r); "
                  "lambda_C r_s = 2 l_P^2 holds for every flip rate, so for every reading of the bit, and reads no "
                  "root norm")
def test_schwarzschilds_two_is_theta_theta() -> None:
    """Target (the owner, 16 Dec, CRY-NEW-561): the 2 of lambda_C r_s = 2 l_P^2 and the 4 of S = A/(4 l_P^2) are
    <theta, theta> and its square: they move with the root norm N."""
    assert _row("lambda_C r_s = 2 l_P^2").moves_with_norm and _row("S = A/(4 l_P^2)").moves_with_norm


@expected_failure("the 2 of u = 2 omega - 1 is the two shares, alpha + omega = 1, and the shares count the ticks with "
                  "g != 0, the same under every reading and every N; Landauer's ln 2 is the bit's two values")
def test_the_projections_two_is_theta_theta() -> None:
    """Target (the brief: "u = 2 omega - 1 carries a 2 ... Is that the same 2?"): the 2 of the projection's
    u = 2 omega - 1 (u = -1/4 at omega = 3/8) is <theta, theta>: it moves with N."""
    assert _row("u = 2 omega - 1").moves_with_norm


@expected_failure("the observer's 2s (d - 1, the borrowed coefficients, the full turn, the count of two) read no "
                  "bit, so every reading keeps them; and the cosine absorbs the modem's 2 at the places only (the "
                  "size-two step becomes the One): the stack's level still jumps by 2 (s_0 adds <alpha, theta> to n), "
                  "so all five sources are left under whole, cosine and sign, the five textbook forms green under each")
def test_one_reading_collapses_the_twos() -> None:
    """Target (the brief): some reading of the bit (whole, cosine, sign) keeps every textbook form green and leaves
    one source for all the 2s it does not absorb."""
    from physics.modem import twos
    assert any(len(twos.sources_left(reading)) <= 1 for reading in ("whole", "cosine", "sign"))


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
