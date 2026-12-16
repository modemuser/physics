"""Entropy in the waves and at the lens, and its Newtonian limit (runs 2461, 2465)."""
from __future__ import annotations

import math
import sys
from collections import Counter
from fractions import Fraction

from physics.math import e8
from physics import observer
from physics.modem.screen import reflect as F
from physics.machine import tick
from physics.modem import readout
from physics.modem import day_sums
from physics.modem.projection import lens
from physics.modem import modulation as M
from physics.observer.matter.thermo import entropy as Ent, information

ROOTS = [e8.Root(r) for r in e8.ROOTS]


def test_CRY_NEW_262_entropy_in_the_waves_and_lens() -> None:
    """Holds. In the waves: clock shares q_d = b_d/2 add to 1 on all 240 roots, with H_clk = -sum q_d log2 q_d zero
    on the 28 single-clock roots (f = 0: W, gluon, ring) and positive on all 212 others; seesaw wave entropy
    h((1+u)/2) with u = f s2/(15E) equals binary_entropy(E_e/E, 'nat'), maximal (ln 2) on the 128 rest roots.
    At the lens: h(y) = ln(2 cosh y) - y tanh y, dh/dy = -y sech^2 y (clock-2 lens weight), dh/domega = -2y."""
    import sympy as sp

    pure = 0
    max_rest = 0
    by_name = Counter()
    for a in ROOTS:
        q = Ent.clock_shares(a)
        assert sum(q.values()) == Fraction(1)
        assert all(q[d] == M.brightness(a)[d] / 2 for d in M.CARRIERS)
        h_clk = Ent.clock_entropy(a)
        if day_sums.day_sum(a) == 0:
            assert abs(h_clk) < 1e-15
            pure += 1
        else:
            assert h_clk > 0.0
        by_name[round(h_clk, 12)] += 1

        ev, od = F.sides(a)
        E = ev + od
        h_wave = Ent.seesaw_wave_entropy(a)
        assert abs(h_wave - information.binary_entropy(ev / E, "nat")) < 1e-14
        if ev == od:
            assert abs(h_wave - math.log(2.0)) < 1e-14
            max_rest += 1
        else:
            assert h_wave < math.log(2.0) - 1e-4

    assert pure == 28 and max_rest == 128 and len(by_name) >= 5

    y = sp.Symbol("y", real=True)
    alpha_y = 1 / (1 + sp.exp(2 * y))
    omega_y = 1 / (1 + sp.exp(-2 * y))
    h_sym = -alpha_y * sp.log(alpha_y) - omega_y * sp.log(omega_y)
    h_closed = sp.log(2 * sp.cosh(y)) - y * sp.tanh(y)
    assert sp.simplify(sp.diff(h_sym - h_closed, y).rewrite(sp.exp)) == 0 and sp.simplify((h_sym - h_closed).subs(y, 0)) == 0
    assert sp.simplify(sp.diff(h_closed, y) - (-y / sp.cosh(y) ** 2)) == 0
    assert sp.simplify((sp.diff(h_closed, y) / sp.diff(omega_y, y) + 2 * y).rewrite(sp.exp)) == 0

    for yv in (0.0, 0.3, math.log(2) / 2, 1.5):
        obs = observer.Observer(yv)
        assert abs(Ent.lens_entropy(yv) - information.binary_entropy(obs.omega, "nat")) < 1e-14
        assert abs(Ent.lens_entropy_slope(yv) - (-yv * lens.focus_weight(2, yv))) < 1e-14


def test_CRY_NEW_271_entropy_newtonian() -> None:
    """Holds: in the weak-field limit, binary entropy h((1+u)/2) = ln 2 - u^2/2 + O(u^4) (and h(y) = ln 2 - y^2/2 +
    O(y^4)), with first law dE = T dS (dH_bits = dE / (T k_B ln 2))."""
    import sympy as sp

    u, y = sp.symbols("u y", real=True)
    w = (1 + u) / 2
    a = (1 - u) / 2
    h_u = -w * sp.log(w) - a * sp.log(a)
    h_y = sp.log(2 * sp.cosh(y)) - y * sp.tanh(y)
    assert sp.simplify(sp.series(h_u, u, 0, 4).removeO() - (sp.log(2) - u ** 2 / 2)) == 0
    assert sp.simplify(sp.series(h_y, y, 0, 4).removeO() - (sp.log(2) - y ** 2 / 2)) == 0

    for u_val in (0.001, 0.01, -0.005):
        h_exact = float(information.binary_entropy(0.5 * (1.0 + u_val), unit="nat"))
        assert abs(h_exact - Ent.weak_binary_entropy(u_val)) < 0.2 * (u_val ** 4) + 1e-15

    T_imp = information.implied_temperature(eps=1.5, k_B=1.0)
    dS_nat = 2.0 * math.log(2.0)
    assert abs(information.first_law(2.0, eps=1.5) - T_imp * dS_nat) < 1e-13


def test_CRY_NEW_321_entropy_of_two_holons() -> None:
    """Holds. Two holons: the pair's seesaw entropy S = E h(E_e/E) on the summed sides is at least the two parts'
    E_a h_a + E_b h_b (h concave); the gain, the entropy of mixing, is zero exactly when the two have one temperature
    (equal E_o/E_e) and positive otherwise. The ways of two independent days multiply, W = C(30, Q_a) C(30, Q_b), so
    their entropies add, ln W = ln W_a + ln W_b."""
    S = ROOTS[::2]
    zero = pos = 0
    for a in S:
        for b in S:
            gain = Ent.pair_mixing_entropy(a, b)
            ea, eb = F.sides(a), F.sides(b)
            assert gain >= -1e-12
            assert abs(Ent.pair_side_entropy(a, b) - gain - Ent.pair_side_entropy(a, a) / 2 - Ent.pair_side_entropy(b, b) / 2) < 1e-9
            if Fraction(ea[1], ea[0]) == Fraction(eb[1], eb[0]):
                assert gain < 1e-12
                zero += 1
            else:
                assert gain > 1e-9
                pos += 1
            qa, qb = readout.counts(a)[1], readout.counts(b)[1]
            assert Ent.pair_ways(a, b) == math.comb(30, qa) * math.comb(30, qb)
            assert abs(math.log(Ent.pair_ways(a, b)) - math.log(math.comb(30, qa)) - math.log(math.comb(30, qb))) < 1e-9
    assert zero > 0 and pos > 0




def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
