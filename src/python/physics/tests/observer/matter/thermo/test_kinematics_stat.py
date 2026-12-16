"""Statistical views of momentum, mass and velocity (run 2464)."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.math import e8
from physics.modem.screen import reflect as F
from physics.observer.matter.thermo import information, kinematics as Kin

ROOTS = [e8.Root(r) for r in e8.ROOTS]


def test_CRY_NEW_267_momentum_statistical() -> None:
    """Holds: on the 240 E8 roots under Jaynes weights p_i propto 2^{-E_i/eps}, <p> = 0 for all eps > 0 and
    <p^2> -> 3 as eps -> inf. In the slow limit E = m + p^2/(2m) of E = m cosh phi, Jaynes gives P(p) propto
    exp(-p^2/(2mT)) with <p> = 0 and <p^2> = mT; boosted E - v p = (m/cosh y) cosh(phi - y)."""
    import sympy as sp

    m_sym, T_sym, sym = Kin.maxwell_boltzmann_moments_symbolic()
    phi, y = sp.symbols("phi y", real=True)
    assert sp.simplify(sym["mean_p"]) == 0
    assert sp.simplify(sym["mean_p2"] - m_sym * T_sym) == 0
    assert sp.simplify((m_sym * sp.cosh(phi) - sp.tanh(y) * m_sym * sp.sinh(phi)
                        - (m_sym / sp.cosh(y)) * sp.cosh(phi - y)).rewrite(sp.exp)) == 0

    for eps in (0.5, 2.0, 10.0, 100.0):
        ens = Kin.root_momentum_ensemble(eps)
        assert abs(ens["mean_p"]) < 1e-14
        assert ens["mean_p2"] > 0.0
    assert Kin.root_high_T_p2() == Fraction(3)
    for m_val, T_val in ((2.5, 0.8), (1.7, 1.3)):
        mom = Kin.maxwell_boltzmann_moments(m_val, T_val)
        disc = Kin.discrete_boltzmann_moments(m_val, T_val)
        assert abs(mom["mean_p"]) < 1e-15 and abs(mom["mean_p2"] - m_val * T_val) < 1e-14
        assert abs(disc["mean_p"]) < 1e-12 and abs(disc["mean_p2"] - m_val * T_val) < 1e-10


def test_CRY_NEW_268_mass_statistical() -> None:
    """Holds: over all 240 roots, (m/B)^2 = 4 sigma_e sigma_o = Var(+-1) exact (the side shares); 1 on 128 rest roots, < 1 on 112 moving
    roots, 0 at u = +-1. In the slow Jaynes ensemble, <E> = m + T/2 and m = <p^2>/T."""
    import sympy as sp

    m_sym, T_sym, sym = Kin.maxwell_boltzmann_moments_symbolic()
    assert sp.simplify(sym["mean_E"] - (m_sym + T_sym / 2)) == 0
    assert sp.simplify(sym["mean_p2"] / T_sym - m_sym) == 0

    rest = moving = 0
    for a in ROOTS:
        ev, od = F.sides(a)
        B = ev + od
        so, se = Fraction(od, B), Fraction(ev, B)           # the side shares sigma_o, sigma_e
        m2_over_B2, _var_u = Kin.stream_mass_variance(B, so, se)
        assert m2_over_B2 == Fraction(4 * ev * od, B * B) == 4 * so * se
        if ev == od:
            assert m2_over_B2 == 1
            rest += 1
        else:
            assert m2_over_B2 < 1
            moving += 1
    assert rest == 128 and moving == 112
    assert Kin.stream_mass_variance(30, Fraction(0), Fraction(1))[0] == 0
    for m_val, T_val in ((3.0, 0.4), (2.2, 0.9)):
        mom = Kin.maxwell_boltzmann_moments(m_val, T_val)
        disc = Kin.discrete_boltzmann_moments(m_val, T_val)
        assert abs(mom["mean_E"] - (m_val + 0.5 * T_val)) < 1e-14
        assert abs(mom["mean_p2"] / T_val - m_val) < 1e-14
        assert abs(disc["mean_E"] - (m_val + 0.5 * T_val)) < 1e-10
        assert abs(disc["mean_p2"] / T_val - m_val) < 1e-10


def test_CRY_NEW_269_velocity_statistical() -> None:
    """Holds: on a stream of B ticks, Var(u_hat) = (1 - u^2)/B = 4 alpha omega / B exact on all 240 roots and matches
    simulate_stream_window. In the slow Boltzmann ensemble, P(v) propto exp(-m v^2/(2T)) gives <v> = 0, <v^2> = T/m."""
    import sympy as sp

    m_sym, T_sym, sym = Kin.maxwell_boltzmann_moments_symbolic()
    assert sp.simplify(sym["mean_v"]) == 0
    assert sp.simplify(sym["mean_v2"] - T_sym / m_sym) == 0

    for a in ROOTS:
        ev, od = F.sides(a)
        B = ev + od
        so, se = Fraction(od, B), Fraction(ev, B)           # the side shares sigma_o, sigma_e
        u = se - so
        _m2, var_u = Kin.stream_mass_variance(B, so, se)
        assert var_u == Fraction(1 - u * u, B) == 4 * so * se / B
    sim = information.simulate_stream_window(alpha=0.4, omega=0.6, window_ticks=30, n_windows=10)
    assert abs(float(Kin.stream_mass_variance(30, Fraction(2, 5), Fraction(3, 5))[1]) - 4.0 * sim["exact_window_var"]) < 1e-15
    for m_val, T_val in ((2.5, 0.5), (1.8, 0.7)):
        mom = Kin.maxwell_boltzmann_moments(m_val, T_val)
        disc = Kin.discrete_boltzmann_moments(m_val, T_val)
        assert abs(mom["mean_v"]) < 1e-15 and abs(mom["mean_v2"] - T_val / m_val) < 1e-14
        assert abs(disc["mean_v"]) < 1e-12 and abs(disc["mean_v2"] - T_val / m_val) < 1e-10


def test_CRY_NEW_333_distance_statistical() -> None:
    """Holds (run 2510). The ruler psi = 2 omega read from B ticks, psi_hat = 2 omega_hat with omega_hat a binomial
    share: unbiased, Var(psi_hat) = 4 alpha omega / B = (1 - u^2)/B, and relative to the ruler Var(psi_hat)/psi^2 = N/B
    with N = alpha/omega the clock. Checked by summing the binomial law exactly (B = 6 draws) on all 240 roots, with
    the roots' own shares; the relative error is e^(-phi)/sqrt(B): the further the observer's depth phi, the sharper."""
    from math import comb
    for a in ROOTS:
        ev, od = F.sides(a)
        B = ev + od
        so, se = Fraction(od, B), Fraction(ev, B)           # the side shares sigma_o, sigma_e
        n = 6
        pmf = [comb(n, k) * se ** k * so ** (n - k) for k in range(n + 1)]
        psi = 2 * se
        mean = sum(p * 2 * Fraction(k, n) for k, p in enumerate(pmf))
        var = sum(p * (2 * Fraction(k, n) - mean) ** 2 for k, p in enumerate(pmf))
        v, rel = Kin.ruler_variance(n, so, se)
        assert mean == psi and var == v == Fraction(1 - (se - so) ** 2, n) and rel == var / psi ** 2 == so / (se * n)
        assert abs(math.sqrt(float(rel * n)) - math.exp(-0.5 * math.log(float(se / so)))) < 1e-12


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
