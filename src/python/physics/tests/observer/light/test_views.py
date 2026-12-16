"""Charge in the relativistic, statistical and Newtonian views (run 2471)."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics import config
from physics.math import e8
from physics.observer import light
from physics.observer.light import views as LV
from physics.observer.spacetime import net

ROOTS = [e8.Root(r) for r in e8.ROOTS]


def test_CRY_NEW_282_charge_relativistic() -> None:
    """Holds (with Maxwell's covariant field equations borrowed, alpha put in):
    1. On E12's four null links (observer.light.exchange), a comoving pair with link shares s moving at speed v obeys
       -2 <s, s> = (3/2)(1 - v^2) exact in Fraction arithmetic (magnetic pinch weakens electric repulsion by 1/gamma^2).
    2. SymPy on boosted Coulomb potential A^mu = (gamma q/r', gamma q v/r', 0, 0) verifies antisymmetry d_mu d_nu F^{mu nu} = 0
       (charge conservation d_mu J^mu = 0), Bianchi identity d_[lambda F_{mu nu}] = 0, Lorentz invariant E^2 - B^2,
       and comoving Lorentz force q(E_y - v B_z) = (1 - v^2) q E_y."""
    for shares in (
        (Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4)),
        (Fraction(1, 2), Fraction(1, 6), Fraction(1, 6), Fraction(1, 6)),
        (Fraction(2, 5), Fraction(2, 5), Fraction(1, 10), Fraction(1, 10)),
        (Fraction(1, 1), Fraction(0), Fraction(0), Fraction(0)),
    ):
        exch, expected = LV.comoving_link_exchange(shares)
        assert exch == expected

    chk = LV.maxwell_covariant_check()
    assert chk["divergence_antisym_zero"] is True
    assert chk["bianchi_zero"] is True
    assert chk["invariant_E2_minus_B2_kept"] is True
    assert chk["comoving_force_pinch_exact"] is True


def test_CRY_NEW_283_charge_statistical() -> None:
    """Holds (with e^{-q Phi / T} Boltzmann screening and coupling alpha put in):
    1. On the 240 E8 roots under Jaynes weights p_i propto 2^{-E_i/eps}, <Q> = 0 for every eps > 0 (since Q(-a) = -Q(a))
       and <Q^2> -> sum Q^2 / 240 exact in the high-T limit.
    2. On the four-link BCC net (net.box(L)), solving (1 - P + kappa_D^2/2) G_D = (pi/2) delta_0 gives Debye screening
       G_D(r) -> exp(-kappa_D r) / r, matching SymPy's continuum radial ODE (r Phi)'' - kappa_D^2 (r Phi) = 0."""
    for eps in (0.5, 2.0, 10.0, 100.0):
        ens = LV.root_charge_ensemble(eps)
        assert abs(ens["mean_Q"]) < 1e-14
        assert ens["mean_Q2"] > 0.0
    q2_inf = LV.root_high_T_q2()
    assert q2_inf == sum((light.light_charge(r) ** 2 for r in ROOTS), Fraction(0)) / len(ROOTS)
    assert abs(LV.root_charge_ensemble(1e6)["mean_Q2"] - float(q2_inf)) < 1e-4

    ode_check = LV.debye_continuum_ode()
    assert ode_check["ode_satisfied"] is True

    kappa_d = 0.25
    L = 32
    g_d = LV.debye_screened_green_box(L, kappa_d)
    lat = net.box(L)
    # Test along axis sites (2k, 0, 0) where BCC parity is even
    prev_ratio = None
    for r_val in (4, 6, 8, 10):
        idx = int(lat.place_at[r_val, 0, 0])
        yukawa = math.exp(-kappa_d * r_val) / float(r_val)
        ratio = float(g_d[idx]) / yukawa
        assert 0.85 < ratio < 1.15, (r_val, ratio)
        if prev_ratio is not None:
            assert abs(ratio - 1.0) < abs(prev_ratio - 1.0) + 0.03
        prev_ratio = ratio


def test_CRY_NEW_284_charge_newtonian() -> None:
    """Holds (with coupling alpha put in): on the BCC net, discrete Gauss's law (1 - P)(2 K_box) = delta_0 - 1/n holds
    to machine precision, and V(r) = interaction(q1, q2, k=1) * alpha * pi * K_walk(r) gives Coulomb's 1/r law
    and radial inverse-square force F(r) = -dV/dr -> alpha q1 q2 / r^2 (like charges repel, unlike attract)."""
    alpha = float(config.get("alpha_em"))
    res_ep = LV.coulomb_potential_and_force(Fraction(-1), Fraction(1), alpha, (10, 20, 30, 40))
    res_ee = LV.coulomb_potential_and_force(Fraction(-1), Fraction(-1), alpha, (10, 20, 30, 40))
    assert res_ep["gauss_residual"] < 1e-12
    for r, v_ep, f_ep, v_ee, f_ee in zip(
        res_ep["r"], res_ep["V"], res_ep["F_radial"], res_ee["V"], res_ee["F_radial"]
    ):
        assert v_ep < 0.0 and f_ep < 0.0
        assert v_ee > 0.0 and f_ee > 0.0
        assert abs(v_ee / (alpha / r) - 1.0) < 1e-2
        assert abs(f_ee / (alpha / (r * r)) - 1.0) < 5.0 / (r * r)


def main() -> int:
    for k, t in list(globals().items()):
        if k.startswith("test_"):
            t()
            print("ok", k, flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
