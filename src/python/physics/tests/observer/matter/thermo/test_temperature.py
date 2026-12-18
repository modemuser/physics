"""Temperature in the holon, the waves, the screen, the lens, and its Newtonian limit (runs 2460, 2465)."""
from __future__ import annotations

import math
import sys
from collections import Counter
from fractions import Fraction

from physics.math import e8
from physics.modem.screen import reflect as F
from physics.machine import tick
from physics.modem import readout
from physics.modem import day_sums
from physics.modem import modulation as M
from physics.modem.screen.places import Places
from physics.observer.matter.thermo import temperature as Temp
from physics.observer import dictionary

ROOTS = [e8.Root(r) for r in e8.ROOTS]


def test_CRY_NEW_260_temperature_in_the_holon_and_waves() -> None:
    """Holds on all 240 roots: the seesaw's ratio E_o/E_e equals (15 E - f s2)/(15 E + f s2) from the waves (steady x
    two), flips under one tick w, and is 1 (1/T = 0) on the 128 rest roots. Tick counts (E_0, Q) give w-invariant
    ratios in 7 classes (21/19 across all 240 roots)."""
    w = tick.tick_matrix()
    ratios = Counter()
    tot_e0, tot_q = 0, 0
    for a in ROOTS:
        ev, od = F.sides(a)
        E = ev + od
        f, s2 = day_sums.day_sum(a), day_sums.alternating_sum(a)
        r_side = Temp.seesaw_temp_ratio(a)
        r_wave = Temp.wave_temp_ratio(a)
        assert r_side == Fraction(od, ev)
        assert r_wave == Fraction(15 * E - f * s2, 15 * E + f * s2) == r_side
        assert abs(Temp.seesaw_inv_temperature(a) - math.log(od / ev)) < 1e-14
        assert abs(Temp.wave_inv_temperature(a) - Temp.seesaw_inv_temperature(a)) < 1e-14
        wa = e8.act(w, a)
        assert Temp.seesaw_temp_ratio(wa) == 1 / r_side
        ratios[r_side] += 1

        e0, q = readout.counts(a)
        tot_e0 += e0
        tot_q += q
        assert Temp.tick_count_ratio(a) == Fraction(e0, q)
        assert Temp.tick_count_ratio(wa) == Temp.tick_count_ratio(a)

    assert ratios == Counter({
        Fraction(1): 128,
        Fraction(1, 2): 6,
        Fraction(2): 6,
        Fraction(2, 3): 20,
        Fraction(3, 2): 20,
        Fraction(9, 10): 30,
        Fraction(10, 9): 30,
    })
    assert Fraction(tot_e0, tot_q) == Fraction(21, 19)


def test_no_linear_combination_of_clock_brightnesses_equals_tick_count_Q() -> None:
    """Result (CRY-NEW-260): over all 240 E8 roots, no linear combination of the four clock brightnesses
    b_d = |P_d a|^2 equals the tick's bit-carrying count Q. On (W, gluon, ring, e) the 4x4 brightness matrix is
    invertible (det != 0), uniquely fixing weights (1, 15, 10, 6); that unique combination E = b_1 + 15 b_2 + 10 b_3
    + 6 b_5 agrees with Q on 180 roots and differs by E - Q = 3 on all 60 Q and Qbar roots (each has one tick w
    with |g_t| = 2)."""
    import sympy as sp
    from physics.math import kind as P

    diff = Counter()
    for a in ROOTS:
        _, q = readout.counts(a)
        b = M.brightness(a)
        E = b[1] + 15 * b[2] + 10 * b[3] + 6 * b[5]
        diff[E - q] += 1
    assert diff == Counter({Fraction(0): 180, Fraction(3): 60})

    reps = [next(p.root for p in P.all_particles() if dictionary.name(p) == nm) for nm in ("W", "gluon", "ring", "e")]
    Bmat = sp.Matrix([[sp.Rational(M.brightness(r)[d]) for d in M.CARRIERS] for r in reps])
    Qvec = sp.Matrix([readout.counts(r)[1] for r in reps])
    assert Bmat.det() != 0
    weights = Bmat.LUsolve(Qvec)
    assert list(weights) == [1, 15, 10, 6]


def test_CRY_NEW_261_temperature_on_the_screen_and_lens() -> None:
    """Holds. On the screen over 60 ticks in 't mod 4', (c_0 + c_2)/(c_1 + c_3) equals E_o/E_e for every root;
    under the default order over a year (120 ticks) it is 1 (1/T = 0). At the lens of depth y, 1/T = -2y and Tolman's
    local temperature is T_loc = T_inf e^{2y}."""
    import sympy as sp
    from physics import observer
    from physics.observer.matter.thermo import information

    for a in ROOTS:
        ev, od = F.sides(a)
        m = Places()
        m.links = "t mod 4"
        m.add([a])
        m.step(60)
        c = m.places[0].energy
        assert c[0] + c[2] == 2 * od and c[1] + c[3] == 2 * ev
        assert Temp.screen_temp_ratio(a, order="t mod 4", ticks=60) == Fraction(od, ev)
        assert abs(Temp.screen_inv_temperature(a, order="t mod 4", ticks=60) - math.log(od / ev)) < 1e-14
        assert Temp.screen_temp_ratio(a, order="forward then mirror", ticks=120) == Fraction(1)
        assert Temp.screen_inv_temperature(a, order="forward then mirror", ticks=120) == 0.0

    y, t_inf = sp.symbols("y T_inf", real=True)
    alpha_y = 1 / (1 + sp.exp(2 * y))
    omega_y = 1 / (1 + sp.exp(-2 * y))
    assert sp.simplify(sp.log(alpha_y / omega_y) + 2 * y) == 0
    assert sp.simplify(t_inf / (alpha_y / omega_y) - t_inf * sp.exp(2 * y)) == 0

    for yv in (0.0, 0.25, math.log(2) / 2, 1.2):
        obs = observer.Observer(yv)
        inv_t, t_loc = Temp.lens_temperature(yv, t_inf=2.5)
        assert abs(inv_t - (-2.0 * yv)) < 1e-14
        assert abs(inv_t - math.log(obs.alpha / obs.omega)) < 1e-14
        assert abs(t_loc - 2.5 * math.exp(2.0 * yv)) < 1e-13
        assert abs(t_loc - information.local_eps(eps=2.5) * (obs.omega / obs.alpha)) < 1e-13


def test_CRY_NEW_270_temperature_newtonian() -> None:
    """Holds: in the slow/weak-field limit, 1/T = ln((1-u)/(1+u)) = -2u + O(u^3) and Tolman's
    T = T_inf (2 rho + M)/(2 rho - M) = T_inf (1 + M/rho) + O(M^2)."""
    import sympy as sp
    from physics.modem import translation as D, projection as J
    from physics.observer.spacetime import gravity

    u, M, rho, T_inf = sp.symbols("u M rho T_inf", positive=True)
    assert sp.simplify(sp.series(sp.log((1 - u) / (1 + u)), u, 0, 3).removeO() + 2 * u) == 0
    assert sp.simplify(sp.series(T_inf * (2 * rho + M) / (2 * rho - M), M, 0, 2).removeO() - T_inf * (1 + M / rho)) == 0

    for u_val in (Fraction(1, 1000), Fraction(1, 10000)):
        a, w = J.alpha_omega_from_u(u_val)
        inv_t_exact = D.inverse_temperature(a, w)
        assert abs(inv_t_exact - Temp.weak_inv_temperature(float(u_val))) < 3.0 * float(u_val) ** 3

    M_f, rho_f = Fraction(1), Fraction(10000)
    t_exact = 3.0 / float(gravity.clock(M_f, rho_f))
    assert abs(t_exact - Temp.weak_tolman(3.0, float(M_f), float(rho_f))) < 1e-7


def test_CRY_NEW_320_temperature_of_two_holons() -> None:
    """Holds. Two holons keep one pair of sides, the sums (E_e^a + E_e^b, E_o^a + E_o^b), so the pair has one
    temperature 1/T = ln((E_o^a + E_o^b)/(E_e^a + E_e^b)): the mediant of the two ratios, so it lies between the two
    holons' temperatures, equal to both when theirs are equal, and 1/T = 0 for a pair of opposites. A recoil keeps both
    column sums, so it keeps the pair's temperature (every recoil of the sample)."""
    S = ROOTS[::4]
    equal = recoils = 0
    for a in S:
        for b in S:
            ra, rb = Temp.seesaw_temp_ratio(a), Temp.seesaw_temp_ratio(b)
            rp = Temp.pair_temp_ratio(a, b)
            ea, eb = F.sides(a), F.sides(b)
            assert rp == Fraction(ea[1] + eb[1], ea[0] + eb[0])
            assert min(ra, rb) <= rp <= max(ra, rb)
            assert abs(Temp.pair_inv_temperature(a, b) - math.log(float(rp))) < 1e-14
            if ra == rb:
                assert rp == ra
                equal += 1
            elif ra != rb:
                assert min(ra, rb) < rp < max(ra, rb)
            if b == -a:
                assert Temp.pair_inv_temperature(a, b) == Temp.seesaw_inv_temperature(a)
            if b in (a, -a):
                continue
            for _, a2, b2 in F.recoils(a, b):
                assert Temp.pair_temp_ratio(a2, b2) == rp
                recoils += 1
    assert equal > 0 and recoils > 0




def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
