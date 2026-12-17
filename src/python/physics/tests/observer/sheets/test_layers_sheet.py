"""Layer holes across holon, holons, waves, projection, screen, and lens (run 2542)."""
from __future__ import annotations

import math
import sys
from fractions import Fraction

import numpy as np

from physics.math import alphabet, e8, kind as particles
from physics import config, observer
from physics.observer import dictionary
from physics.observer import properties
from physics.observer.sheets import storeys
from physics.data import codata
from physics.math.alphabet import ALEPH, BETH, DALETH, GIMEL, side_shares
from physics.math.e8 import Root
from physics.modem.screen import reflect
from physics.machine import tick
from physics.modem import day_sums
from physics.modem.demodulation import durations
from physics.modem.projection import lens
from physics.modem import modulation, projection
from physics.modem.translation import screening
from physics.modem.modulation import tick_laws
from physics.modem.screen.places import Places
from physics.observer.nuclei import seesaws
from physics.observer.particles import pdg_views
from physics.observer import cosmos
from physics.data import planck as SM
from physics.tests.targets import expected_failure, run_module
from physics.modem.projection.reading_point import reading_point

ROOTS = [Root(r) for r in e8.ROOTS]


def test_alphabet_through_the_six_layers() -> None:
    """The four durations (aleph, gimel, daleth, beth) across the six layers:
    - aleph (alpha, omega, chi): holon side shares sigma_o = E_o/B, sigma_e = E_e/B (not the tick shares); holons mediant kept by recoil; waves (1 +- fs_2/(15E))/2;
      projection (1 +- tanh phi)/2; screen 't mod 4' vs default year 1/2; lens 1/(1 + e^{+-2y}).
    - gimel (mu, xi colour): holons sum (mu, xi) -> (0, 0) for colourless nucleon; waves b_3 = 2(mu^2 - mu*xi + xi^2);
      projection orthogonal to b, u_2 (independent of u); screen clock 3 cancels over beth; lens w_3 = sech^6 y.
    - daleth (day): holons pair_period | daleth; waves lcm(2,3,5) = daleth; screen beth/daleth = 4 days per link;
      lens sum_{d|daleth} w_d(y) D_d.
    - beth (year): holons pair moves (f_a+f_b)(1,1,1,1) over beth; waves clocks 2,3,5 cancel over beth;
      screen lcm(daleth, 8) = beth = 4 daleth; lens 2^-beth gravity halvings."""
    # aleph across layers
    for a in ROOTS[::12]:
        ev, od = reflect.sides(a)
        B = ev + od
        se, so = side_shares(ev, od)
        f, s2 = day_sums.day_sum(a), day_sums.alternating_sum(a)
        assert so == Fraction(15 * B - f * s2, 30 * B)
        assert se == Fraction(15 * B + f * s2, 30 * B)
        assert so + se == 1
        phi = projection.phi_of_u(float(se - so))
        obs = observer.Observer(phi)                     # the observer read on the sides: its slots hold sigma_o, sigma_e
        assert abs(obs.alpha - float(so)) < 1e-13 and abs(obs.omega - float(se)) < 1e-13

        # gimel colour identity: b_3 = 2(mu^2 - mu xi + xi^2) on all 240 roots
        mu, xi = properties.hour_pair(a)
        b3 = modulation.brightness_of(a, 3)
        assert b3 == 2 * (mu * mu - mu * xi + xi * xi)

    # holons mediant and nucleon colourless sum
    p_root = seesaws.proton(frozenset({0, 1}))
    e_root = seesaws.electron(frozenset({0, 1}))
    med = storeys.pair_mediant_shares(p_root, e_root)
    assert med["sigma_o"] + med["sigma_e"] == 1
    # Any colourless 3-quark proton triple has total (mu, xi) = (0, 0)
    coloured = [x for x in particles.all_particles() if dictionary.name(x) != "gluon" and properties.hour_pair(x.root) != (0, 0)]
    up = [x.root for x in coloured if x.charge == Fraction(2, 3)]
    down = [x.root for x in coloured if x.charge == Fraction(-1, 3)]
    triple = next((a, b, c) for a in up for b in up if b > a for c in down
                  if tuple(x + y + z for x, y, z in zip(a, b, c)) == tuple(p_root))
    assert storeys.sum_hour_pair(triple) == (Fraction(0), Fraction(0))
    assert storeys.sum_hour_pair([p_root, -p_root]) == (Fraction(0), Fraction(0))

    # screen and lens durations
    assert ALEPH == 1 and GIMEL == DALETH // 3 and BETH == 4 * DALETH
    assert BETH == math.lcm(DALETH, 8)
    assert durations.clocks_seen(BETH) == {1: True, 2: False, 3: False, 5: False}
    for yv in (0.2, math.log(2) / 2):
        assert abs(lens.focus_weight(3, yv) - (1.0 / math.cosh(yv) ** 6)) < 1e-14


def test_shares_through_the_six_layers() -> None:
    """All open share cells across holon, holons, waves, projection, screen, lens:
    - holon psi = 2 E_e/B takes {2/3, 4/5, 18/19, 1, 20/19, 6/5, 4/3}.
    - holons: u = (E_e^a - E_o^a + E_e^b - E_o^b)/B, N = (E_o^a+E_o^b)/(E_e^a+E_e^b),
      4 alpha omega = m^2/B^2, psi = 2(E_e^a+E_e^b)/B, B = B_a + B_b.
    - waves: u = f s_2/(15 E), N = (15E - f s_2)/(15E + f s_2), 4 alpha omega = 1 - (f s_2/(15E))^2,
      1/T = ln((15E - f s_2)/(15E + f s_2)), psi = 1 + f s_2/(15E), B = b_1 + 15 b_2 + 10 b_3 + 6 b_5.
    - screen ('t mod 4', 60 ticks): c_0+c_2 = 2 E_o, c_1+c_3 = 2 E_e, so u, N, 4 alpha omega, 1/T, psi follow;
      default order over beth (120 ticks) gives c_j = f, u = 0, N = 1, 4 alpha omega = 1, 1/T = 0, psi = 1.
    - lens: 4 alpha omega = sech^2 y = w_2(y), 1/T = -2y, psi = 1 + tanh y, B' = E' = m cosh(phi + y)."""
    # holon psi values
    psis = {2 * side_shares(*reflect.sides(a))[0] for a in ROOTS}             # psi = 2 sigma_e
    assert psis == {
        Fraction(2, 3), Fraction(4, 5), Fraction(18, 19), Fraction(1),
        Fraction(20, 19), Fraction(6, 5), Fraction(4, 3),
    }

    # holons pair shares
    a_r, b_r = ROOTS[0], ROOTS[5]
    ea, oa = reflect.sides(a_r)
    eb, ob = reflect.sides(b_r)
    med = storeys.pair_mediant_shares(a_r, b_r)
    assert med["B"] == ea + oa + eb + ob
    assert med["u"] == Fraction((ea + eb) - (oa + ob), med["B"])
    assert med["N"] == Fraction(oa + ob, ea + eb)
    assert med["four_sigma_e_sigma_o"] == 4 * med["sigma_o"] * med["sigma_e"]
    assert med["psi"] == 2 * med["sigma_e"]

    # waves shares on sample roots
    for a in ROOTS[::10]:
        ws = storeys.wave_shares(a)
        ev, od = reflect.sides(a)
        assert ws["B"] == ev + od
        assert ws["u"] == Fraction(ev - od, ev + od)
        assert ws["N"] == Fraction(od, ev)
        assert ws["four_sigma_e_sigma_o"] == 1 - ws["u"] ** 2
        assert ws["psi"] == 1 + ws["u"]

    # screen shares in 't mod 4' and default year order
    for a in ROOTS[::15]:
        ev, od = reflect.sides(a)
        scr4 = storeys.screen_shares(a, order="t mod 4", ticks=2 * DALETH)
        assert scr4["c_even_sum"] == 2 * od and scr4["c_odd_sum"] == 2 * ev
        assert scr4["N"] == Fraction(od, ev)
        assert scr4["u"] == Fraction(ev - od, ev + od)
        assert scr4["four_sigma_e_sigma_o"] == 1 - scr4["u"] ** 2
        assert scr4["psi"] == Fraction(2 * ev, ev + od)
        assert abs(scr4["inv_T"] - math.log(od / ev)) < 1e-13

        scr_yr = storeys.screen_shares(a, order="forward then mirror", ticks=BETH)
        assert scr_yr["u"] == 0 and scr_yr["N"] == 1 and scr_yr["four_sigma_e_sigma_o"] == 1
        assert scr_yr["psi"] == 1 and scr_yr["inv_T"] == 0.0

    # lens shares
    for yv in (0.0, 0.35, math.log(2) / 2):
        obs = observer.Observer(yv)
        assert abs(4 * obs.alpha * obs.omega - lens.focus_weight(2, yv)) < 1e-14
        assert abs(math.log(obs.alpha / obs.omega) - (-2.0 * yv)) < 1e-14
        assert abs(lens.ruler_at_depth(yv) - (1.0 + math.tanh(yv)) ** 2) < 1e-14
        ev, od = reflect.sides(ROOTS[3])
        m_val = 2.0 * math.sqrt(ev * od)
        phi_val = projection.phi_of_u(float(Fraction(ev - od, ev + od)))
        assert abs(observer.energy_seen((ev, od), yv) - m_val * math.cosh(phi_val + yv)) < 1e-12


def test_tick_laws_through_the_six_layers() -> None:
    """The six tick laws across all open layer cells: alpha_em = 1/128 at the hinge and 1/120 at u = 0, alpha_G =
    2^-127 at the hinge (facts; CODATA's values are the targets below), and 1920 with CODATA's alpha_G against Planck
    2018's H0."""
    # E_k and kappa on holon, holons, waves, projection, screen, lens
    es_holon = {Fraction(sum(reflect.sides(a)), DALETH) for a in ROOTS}
    assert es_holon == {
        Fraction(1, 5), Fraction(2, 5), Fraction(7, 15), Fraction(1, 2),
        Fraction(19, 30), Fraction(2, 3), Fraction(1),
    }
    assert tick_laws.holon_scales() == sorted(es_holon)                 # the package's, for the sheets
    assert tick_laws.window_energy(BETH, 1.0) == 0.25
    assert tick_laws.walk_scale(1.0)[0] == 1.0 / DALETH

    # alpha_em, alpha_W, alpha_s, alpha_G across layers + CODATA comparison
    G_cod, mp_cod, c_cod, hbar_cod = (
        codata.value(q)[0] for q in ("Newtonian constant of gravitation", "proton mass",
                                     "speed of light in vacuum", "reduced Planck constant")
    )
    alpha_G_codata = G_cod * mp_cod * mp_cod / (hbar_cod * c_cod)
    H0_planck, H0_sig, _ = SM.table2("H0")

    # the package's couplings at the hinge (u = -1/4) and at u = 0: facts; against CODATA they are the targets below
    assert 1 / tick_laws.fine_structure(reading_point()) == 2 ** 7
    assert 1 / tick_laws.fine_structure(Fraction(0)) == BETH
    assert tick_laws.gravitational_coupling(reading_point()) == Fraction(1, 2 ** 127)

    # N alpha_G^2 = 16 beth = 1920 = 8 * 240 vs Planck H0
    assert config.get("universe_combinations") == 16 * BETH == 8 * len(ROOTS)
    n_u = tick_laws.universe_count(alpha_G_codata)
    h0_from_1920 = cosmos.hubble(alpha_G_codata, G_cod, mp_cod, c_cod) / (1000.0 / SM.mpc())
    assert abs(n_u * alpha_G_codata ** 2 - 16 * BETH) < 1e-9
    assert abs((h0_from_1920 - H0_planck) / H0_sig) < 0.05

    # lens expressions of tick laws
    for yv in (0.0, math.atanh(0.25)):
        ls = storeys.lens_tick_laws(yv)
        assert abs(ls["alpha_em"] - (1.0 / math.cosh(yv) ** 2) / BETH) < 1e-14
        assert ls["alpha_W"] == Fraction(1, DALETH)
        assert abs(ls["alpha_em"] / ls["sin2_theta_W"] - float(ls["alpha_W"])) < 1e-14
        assert abs(ls["alpha_G"] - ls["alpha_em"] * (2.0 ** -BETH)) < 1e-50
    assert abs(screening.strong_inverse_coupling(math.e, 1.0, float(GIMEL), [], light=0)
               - (GIMEL + 11.0 / alphabet.turn())) < 1e-12


def test_rates_and_couplings_through_the_six_layers() -> None:
    """Rates (c, k_B) and couplings (G, alpha, sin^2 theta_W, alpha_s) across open layer columns: the package's weak
    mixing angle is 15/64 at the hinge (a fact; CODATA's on-shell angle and the PDG's effective angle at the Z are the
    targets below)."""
    assert float(config.get("k_B")) == 1.0

    # sin^2 theta_W at the hinge: the package's own number
    assert projection.weak_mixing(reading_point()) == Fraction(15, 64)
    s2w_hinge = float(projection.weak_mixing(reading_point()))

    # Waves formula: sin^2 theta_W = (1 - (f s_2 / (15 E))^2) / 4 = alpha * omega
    for a in ROOTS[::12]:
        ws = storeys.wave_shares(a)
        assert projection.weak_mixing(ws["u"]) == ws["four_sigma_e_sigma_o"] / 4

    # Lens formula: sin^2 theta_W(y) = (1/4) sech^2 y
    yv = math.atanh(0.25)
    assert abs(storeys.lens_tick_laws(yv)["sin2_theta_W"] - 15.0 / 64.0) < 1e-14

    # c across layers: a root and its tick-shifted image keep u = 0, E^2 - p^2 = m^2 (c = 1); waves 15E >= |fs_2|; lens light_mass -> 0 at |u|=1
    a_r = ROOTS[0]
    wa_r = e8.act(tick.tick_matrix(), a_r)
    med = storeys.pair_mediant_shares(a_r, wa_r)
    assert med["u"] == 0 and med["B"] == sum(reflect.sides(a_r)) * 2
    assert all(15 * sum(reflect.sides(r)) >= abs(day_sums.day_sum(r) * day_sums.alternating_sum(r)) for r in ROOTS)
    assert abs(lens.light_mass(1.0, Fraction(1))) == 0.0


# ---------------------------------------------------------------------------------------------------- the targets

def _off(ours: float, measured: float, sigma: float) -> str:
    return f"{ours:.6g} against {measured:.6g} +- {sigma:.2g}: {100 * (ours / measured - 1):+.2f} per cent, " \
           f"{(ours - measured) / sigma:+.3g} sigma"


def _alpha_G_codata() -> tuple[float, float]:
    """CODATA 2022's G m_p^2/(hbar c), with its standard uncertainty (G's relative one)"""
    G, sG, _ = codata.value("Newtonian constant of gravitation")
    mp, hbar, c = (codata.value(q)[0] for q in ("proton mass", "reduced Planck constant", "speed of light in vacuum"))
    a = G * mp * mp / (hbar * c)
    return a, a * sG / G


_ALPHA = codata.value("fine-structure constant")
_S2W = codata.value("weak mixing angle")


@expected_failure(lambda: "the tick law gives 1/128 at the hinge: " + _off(float(tick_laws.fine_structure(reading_point())),
                                                                  *_ALPHA[:2])
                  + f"; 1/120 at u = 0; the screening down to zero energy is not in the tick law")
def test_target_the_fine_structure_constant_from_the_tick_laws_is_codatas() -> None:
    """Target (CODATA 2022): the fine-structure constant from the package's tick laws is CODATA's within its standard
    uncertainty."""
    ours = float(tick_laws.fine_structure(reading_point()))
    assert abs(ours - _ALPHA[0]) <= _ALPHA[1], ours


@expected_failure(lambda: "2^-127 at the hinge: " + _off(2.0 ** -127, *_alpha_G_codata()))
def test_target_the_gravitational_coupling_from_the_tick_laws_is_codatas() -> None:
    """Target (CODATA 2022): the gravitational coupling of two protons, alpha_G = G m_p^2/(hbar c), from the package's
    tick laws is CODATA's within its standard uncertainty."""
    ours = float(tick_laws.gravitational_coupling(reading_point()))
    a, s = _alpha_G_codata()
    assert abs(ours - a) <= s, ours


@expected_failure(lambda: "15/64 at the hinge against the on-shell angle: " + _off(15 / 64, *_S2W[:2])
                  + "; no running from the hinge to the W and Z scale in the package yet")
def test_target_the_weak_mixing_angle_from_the_package_is_codatas() -> None:
    """Target (CODATA 2022): the weak mixing angle from the package is CODATA's on-shell sin^2 theta_W within its
    standard uncertainty."""
    ours = float(projection.weak_mixing(reading_point()))
    assert abs(ours - _S2W[0]) <= _S2W[1], ours


@expected_failure(lambda: "15/64 at the hinge against the effective angle at the Z: "
                  + _off(pdg_views.row("sin2_theta_eff").predicted, pdg_views.row("sin2_theta_eff").measured,
                         pdg_views.row("sin2_theta_eff").error or 0.0)
                  + "; the row is off on purpose in observer.particles.pdg_views (no running to the Z)")
def test_target_the_effective_weak_angle_at_the_z_from_the_package_is_the_pdgs() -> None:
    """Target (PDG, S044SEF): the effective weak mixing angle at the Z from the package is the PDG's within its error."""
    r = pdg_views.row("sin2_theta_eff")
    assert r.error is not None and abs(r.predicted - r.measured) <= r.error, (r.predicted, r.measured)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
