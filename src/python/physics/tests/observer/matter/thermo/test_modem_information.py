"""Area and information inside the modem's layers: the holon, the waves, the projection, the screen, the lens, and
holons together (run 2534)."""
from __future__ import annotations

import math
import sys
from collections import Counter
from fractions import Fraction

from physics.math import alphabet, e8
from physics.math.alphabet import DALETH, clock
from physics.modem.screen import reflect as F
from physics.modem.projection import lens
from physics.modem import modulation as Mod, projection as P
from physics.observer.spacetime import gravity, net
from physics.observer.matter.thermo import entropy as Ent, modem_information as MI
from physics.modem.projection.reading_point import reading_point

ROOTS = [e8.Root(r) for r in e8.ROOTS]


# ---------------------------------------------------------------------------------------------------------- area
def test_area_of_one_holon_is_its_ruler_squared() -> None:
    """One holon's area is its ruler squared, psi^2 = (2 omega)^2 = (2 E_e/B)^2 places a link: the seven values
    (1 + u)^2, u in {0, +-1/19, +-1/5, +-1/3}, with 1 on the 128 roots at rest; times the clock it is the mass share,
    N psi^2 = 4 E_e E_o/B^2 = m^2/B^2. It lies in [4/9, 16/9] and N in [1/2, 2]: one holon holds no horizon (N = 0)."""
    values = Counter(MI.holon_ruler_squared(a) for a in ROOTS)
    us = (Fraction(0), Fraction(1, 19), Fraction(1, 5), Fraction(1, 3))
    assert set(values) == {(1 + s * u) ** 2 for u in us for s in (1, -1)}
    assert values[Fraction(1)] == 128
    for a in ROOTS:
        ev, od = F.sides(a)
        B = ev + od
        psi2 = MI.holon_ruler_squared(a)
        N = Fraction(od, ev)
        assert N * psi2 == Fraction(4 * ev * od, B * B)
        assert Fraction(4, 9) <= psi2 <= Fraction(16, 9) and Fraction(1, 2) <= N <= 2


def test_area_in_the_waves_the_carrier_cells_fill_e8_to_index_a_day() -> None:
    """The waves' areas: the lattice of each carrier, L_d = E8 cap P_d(R^8), has squared cell (Gram determinant) 30, 2,
    3, 5 for the steady part and the clocks 2, 3, 5; each is squarefree, so the bases are whole (saturated). The three
    clock's plane has cell area sqrt 3. The product is 900 = DALETH^2, and E8 is unimodular: the four carrier lattices
    fill E8 to index DALETH. Pure roots on each part: 0, 2, 6, 20 (none steady; A1, A2, A4)."""
    cells = {d: MI.carrier_cell(d) for d in Mod.CARRIERS}
    assert cells == {1: DALETH, 2: 2, 3: 3, 5: 5}
    for d, c in cells.items():
        assert len(MI.carrier_lattice(d)) == Mod.rank(d)
        assert all(c % (k * k) for k in range(2, c + 1) if k * k <= c)          # squarefree: no finer lattice
    assert math.prod(cells.values()) == DALETH ** 2
    assert MI.carrier_index() == DALETH
    pure = {d: sum(1 for a in ROOTS if Mod.brightness(a)[d] == 2) for d in Mod.CARRIERS}
    assert pure == {1: 0, 2: 2, 3: 6, 5: 20}


def test_area_on_the_screen_a_shell_of_r_steps_holds_6r2_plus_2_places() -> None:
    """On the four-link net the places r steps from a place are those with max|x_i| = r: 6 r^2 + 2 of them for r >= 1
    (counted by walking the links of net.box(32), r < 8), the ball holds V_r = (r+1)^3 + r^3. Gauss on the screen: the outflux of
    the box Green function, sum over the ball of (1 - P) G, is (pi/2)(1 - V_r/n) at every r, to 1e-12; on the infinite
    net pi/2 through every shell, with G -> 1/r (CRY-NEW-263): the shell's 6 r^2 places carry the field's 1/r^2."""
    lat = net.box(32)
    dist = MI.step_distances(lat)
    shells = Counter(int(d) for d in dist)
    assert shells[0] == MI.shell_places(0) == 1
    for r in range(1, 8):
        assert shells[r] == MI.shell_places(r) == 6 * r * r + 2
        assert sum(shells[k] for k in range(r + 1)) == MI.ball_places(r) == (r + 1) ** 3 + r ** 3
    g = gravity.net_green_box(32)
    for r in range(8):
        flux = MI.ball_outflux(lat, g, dist, r)
        assert abs(flux - (alphabet.turn() / 4) * (1 - MI.ball_places(r) / lat.n)) < 1e-12     # pi/2, the quarter turn


def test_area_at_the_lens_is_the_horizon_area_over_1_minus_e_minus_4y_squared() -> None:
    """At depth y (u = tanh y = M/(2 rho), N = e^{-2y}) the areal radius R = rho psi^2 is 2M/(1 - N^2), exactly in
    Fractions for rational u; so the sphere's area is A = 16 pi M^2/(1 - e^{-4y})^2, falling to the horizon's 16 pi M^2 as
    y -> infinity and to pi M^2/y^2 for small y. It does not scale as e^{2y} (A e^{-2y} varies); the e^{2y} is the
    ruler's, psi^2 = e^{2y} sech^2 y (lens.ruler_at_depth). 4 pi is two turns, 16 pi eight, pi a half."""
    T = alphabet.turn()
    for M in (Fraction(1), Fraction(5, 2)):
        for u in (Fraction(1, 7), Fraction(1, 3), Fraction(9, 10), Fraction(99, 100)):
            rho = M / (2 * u)
            assert gravity.u_of(M, rho) == u
            assert gravity.areal_radius(M, rho) == MI.areal_radius_from_clock(M, clock(u))
        for y in (0.05, 0.4, 1.0, 3.0):
            u = math.tanh(y)
            rho = float(M) / (2 * u)
            R = rho * (1 + u) ** 2
            assert abs(2 * T * R * R / MI.sphere_area_at_depth(float(M), y) - 1) < 1e-12
            assert abs(lens.ruler_at_depth(y) - math.exp(2 * y) / math.cosh(y) ** 2) < 1e-12
        A_H = 8 * T * float(M) ** 2
        assert abs(MI.sphere_area_at_depth(float(M), 20.0) / A_H - 1) < 1e-15
        assert abs(MI.sphere_area_at_depth(float(M), 1e-4) * 1e-8 / (T / 2 * float(M) ** 2) - 1) < 1e-3
        ratios = [MI.sphere_area_at_depth(float(M), y) * math.exp(-2 * y) for y in (0.5, 1.0, 2.0)]
        assert max(ratios) / min(ratios) > 2


# ---------------------------------------------------------------------------------------------------------- information
def test_information_in_the_waves_three_clocks_tell_all_240_apart() -> None:
    """The waves lose no bit: the four pieces add back to the root (sum_d P_d = 1). One carrier tells 13, 5, 13, 51
    states apart (steady, 2, 3, 5: H = 3.46, 1.53, 2.85, 5.20 bits); two clocks tell 29, 115, 183; the three clocks
    together tell all 240 roots apart, log2 240 bits, with the steady part left over."""
    for a in ROOTS:
        total = [sum((Mod.piece(a, d)[i] for d in Mod.CARRIERS), Fraction(0)) for i in range(8)]
        assert total == list(a)
    assert {d: MI.told_apart((d,)) for d in Mod.CARRIERS} == {1: 13, 2: 5, 3: 13, 5: 51}
    assert {ds: MI.told_apart(ds) for ds in ((2, 3), (2, 5), (3, 5))} == {(2, 3): 29, (2, 5): 115, (3, 5): 183}
    assert MI.told_apart((2, 3, 5)) == len(ROOTS) == 240
    H = {d: MI.wave_bits((d,)) for d in Mod.CARRIERS}
    assert [round(H[d], 2) for d in Mod.CARRIERS] == [3.46, 1.53, 2.85, 5.20]
    assert abs(MI.wave_bits((2, 3, 5)) - math.log2(240)) < 1e-12


def test_information_through_the_projection_keeps_the_sides_and_drops_the_rest() -> None:
    """The projection's maps are bijective: (alpha, omega) -> u = omega - alpha, N = alpha/omega, psi = 2 omega, theta,
    phi all invert (omega = 1/(1 + N) exactly), so nothing is lost between the shares and the clock and ruler. What
    crosses of a root is its shares: the clock and ruler see u, 7 values, H = 2.10 bits; with the energy B the sides,
    11 classes, H = 2.97 bits; of log2 240 = 7.91 bits, 4.94 stay behind (which root within its sides)."""
    for a in ROOTS[::7]:
        ev, od = F.sides(a)
        se, so = Fraction(ev, ev + od), Fraction(od, ev + od)   # the side shares sigma_e, sigma_o
        u = se - so
        assert P.omega_from_N(so / se) == se and (1 + u) / 2 == se
        assert abs(math.sin(P.theta_of_u(float(u))) - float(u)) < 1e-15
        assert abs(math.tanh(P.phi_of_u(float(u))) - float(u)) < 1e-15
    assert MI.projection_classes("u") == 7 and MI.projection_classes("sides") == 11
    assert round(MI.projection_bits("u"), 2) == 2.10 and round(MI.projection_bits("sides"), 2) == 2.97
    assert round(math.log2(240) - MI.projection_bits("sides"), 2) == 4.94


def test_information_at_the_lens_is_fishers_sech_squared() -> None:
    """At the lens one tick's bit is a draw of omega(y) = 1/(1 + e^{-2y}); its Fisher information about the depth is
    I(y) = (d omega/dy)^2/(alpha omega) = 4 alpha omega = 1 - u^2 = sech^2 y, the two-carrier's focus weight; and the
    lens entropy falls as dh/dy = -y I(y). So n ticks fix the depth to dy >= cosh y/sqrt n (Cramer-Rao)."""
    import sympy as sp
    y = sp.Symbol("y", real=True)
    om = 1 / (1 + sp.exp(-2 * y))
    al = 1 - om
    fisher = sp.diff(om, y) ** 2 / (al * om)
    assert sp.simplify((fisher - 4 * al * om).rewrite(sp.exp)) == 0
    assert sp.simplify((fisher - 1 / sp.cosh(y) ** 2).rewrite(sp.exp)) == 0
    for yv in (0.0, 0.3, 1.2, 2.5):
        assert abs(MI.depth_fisher(yv) - lens.focus_weight(2, yv)) < 1e-15
        assert abs(MI.depth_fisher(yv) - (1 - math.tanh(yv) ** 2)) < 1e-15
        assert abs(Ent.lens_entropy_slope(yv) + yv * MI.depth_fisher(yv)) < 1e-15
        for n in (1, 8, 30):
            assert abs(1 / math.sqrt(n * MI.depth_fisher(yv)) - math.cosh(yv) / math.sqrt(n)) < 1e-12


def test_information_of_holons_adds_and_a_hole_of_their_mass_overtakes_past_n_star() -> None:
    """Holons' information adds: the bits of eight ticks tell every ordered pair of the 240 roots apart, 240^2 states,
    2 log2 240 bits; N holons carry N ln 240 nats. A hole of N protons holds 4 pi N^2 alpha_G nats (alpha_G = 2^-127 put
    in, run 2530): it holds less than its holons below N* = ln 240/(4 pi alpha_G) = 2^127 ln 240/(4 pi), more above."""
    eight = {a: MI.eight_bits(a) for a in ROOTS}
    assert len(set(eight.values())) == len(ROOTS)
    pairs = {(eight[a], eight[b]) for a in ROOTS[::3] for b in ROOTS}
    assert len(pairs) == len(ROOTS[::3]) * len(ROOTS)
    aG = P.gravitational_coupling(reading_point())
    assert aG == Fraction(1, 2 ** 127)
    n_star = MI.holons_hole_crossing()
    assert abs(n_star / (2 ** 127 * math.log(240) / (2 * alphabet.turn())) - 1) < 1e-12
    assert abs(MI.hole_nats(n_star) / MI.holons_nats(n_star) - 1) < 1e-12
    assert MI.hole_nats(n_star / 2) < MI.holons_nats(n_star / 2) and MI.hole_nats(2 * n_star) > MI.holons_nats(2 * n_star)


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
