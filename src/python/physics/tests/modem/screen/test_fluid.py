"""The fluid in observer space (run 2732).

The owner, 16 Dec: "a crystal in E8, a quasi-crystal in E9, and some kind of fluid thing in observer space." Run 2727
reached the first step: the screen's own tick keeps exactly the isotropic tensors (Hermann 1934) and the shown holons
have one density. Here the flow: the chronons of the screen (modem.screen.quasicrystal.Holons, run 2409) seen from far on the
screen V_(5,1), coarse-grained with a kernel of width R.

    A chronon is (x, a), x a holon of E8's lattice, a a root. A tick: x -> x + k(w a) a, a -> w a, with
    k_bit(b) = [<b, theta> != 0] (the machine's rule), k_signed(b) = <b, theta>, k_every(b) = 1.
    Over a day (w^30 = 1) it moves by its day drift D(a) = sum_(t<30) k(w^(t+1) a) w^t a; v(a) = P D(a)/30.
    rho(y) = sum_i K_R(y - X_i), j(y) = sum_i v_i K_R(y - X_i), Pi(y) = sum_i v_i v_i^T K_R(y - X_i).

The targets, each with its source (rule 22); misses stay expected failures stating the target:
    1. Continuity, d rho/dt + div j = 0 (Landau and Lifshitz, Fluid Mechanics, 2nd ed. 1987, sec. 1): for the far view
       of every chronon, and for the count the screen shows.
    2. Pascal's law, at rest the momentum flux is a pressure, Pi = p 1 (LL sec. 2); the equation of state from the
       counts and the speed of sound c_s^2 = dp/drho (LL sec. 64), against the radiation fluid's c/sqrt(d), c/sqrt3
       in three dimensions (LL sec. 134), c/sqrt2 in the screen's two; a small density wave travels at c_s.
    3. Momentum, d g/dt + div Pi = 0, and Euler's closure Pi = p 1 + rho u u (LL sec. 7); viscosity: a shear wave
       decays as exp(-nu k^2 t) (LL sec. 15), and the bound eta/s >= 1/(4 pi) (Kovtun, Son and Starinets 2005, PRL 94,
       111601, doi 10.1103/PhysRevLett.94.111601).
    4. Lorentz invariance as the far view's isotropy: a packet moves at the velocity of omega^2 = c^2 k^2 + m^2
       (Einstein 1905, Ann. Phys. 17, 891, doi 10.1002/andp.19053221004) averaged over its momenta, in every
       direction, the net's anisotropy falling with the scale. (The dispersion itself is tested in
       tests/observer/matter/test_star.py and the leading violation in tests/laws/test_laws.py, CRY-168: not repeated.)
    5. Jacobson's Einstein equation as an equation of state (tests/observer/spacetime/test_jacobson.py) takes the matter's
       T_ab as given, conserved and with T_ab k^a k^b >= 0 on every null k, the heat across a local horizon
       (Jacobson 1995, PRL 75, 1260, doi 10.1103/PhysRevLett.75.1260; Hawking and Ellis 1973, sec. 4.3). The far
       view supplies conservation (1, 3) and the sign (here); the perfect fluid is not supplied (2, 3).

Run:  PYTHONPATH=src/python python src/python/physics/tests/modem/screen/test_fluid.py
"""
from __future__ import annotations

import math
import sys

import numpy as np

from physics.math import alphabet, e8
from physics.math.counts import DAY, ROOT_COUNT
from physics.modem.screen import quasicrystal as H
from physics.machine import tick
from physics.modem.screen import fluid as FL
from physics.tests.targets import expected_failure, run_module


def test_the_gas_steps_as_the_holons() -> None:
    """Guard (rule 21): the vectorised gas is Holons without meetings, chronon by chronon, for all three rules."""
    rng = np.random.default_rng(1)
    idx = rng.choice(ROOT_COUNT, size=40)
    roots = [tuple(int(v) for v in FL.ROOTS[i]) for i in idx]
    places = [tuple(int(v) for v in rng.integers(-3, 4, size=8)) for _ in idx]
    for rule in H.Holons.RULES:
        net = H.Holons(roots, places, rule=rule)
        gas = FL.Gas(np.array(places), idx, rule=rule)
        for _ in range(DAY + 7):
            net.step()
            gas.step()
            assert [tuple(int(v) for v in p) for p in gas.x] == net.x
            assert [tuple(int(v) for v in FL.ROOTS[i]) for i in gas.r] == net.roots


def test_the_day_drift_belongs_to_the_ring_and_every_tick_alone_flows_nowhere() -> None:
    """The count is kept tick by tick; D(w a) = D(a); under 'every' D(a) = 30 P_1 a has no screen part (each chronon
    closes its loop on the screen every day: a solid), while its per-tick hop flux sum_a (P a)(P a)^T / 240 is the
    unit over four (Hermann's isotropy, the 240 roots carried onto themselves by the screen's fifth of a turn)."""
    w = tick.tick_matrix()
    for rule in H.Holons.RULES:
        D = FL.day_drift(rule)
        perm = FL.ring_step()
        assert (D[perm] == D).all()
        assert (FL.ROOTS[perm] == FL.ROOTS @ w.T).all()
    every = FL.screen_part(FL.day_drift("every"))
    assert np.abs(every).max() < 1e-9
    hop = FL.screen_part(FL.ROOTS)
    assert np.allclose(hop.T @ hop / ROOT_COUNT, np.eye(2) / 4)
    gas = FL.at_rest(3, "bit")
    n0 = len(gas.x)
    gas.step(DAY + 1)
    assert len(gas.x) == n0 == ROOT_COUNT * len(FL.shown_holons(3))


def test_continuity_holds_in_the_far_view() -> None:
    """TARGET (LL sec. 1): d rho/dt + div j = 0. The far view of the gas leaving its holons (every chronon, its screen
    part X_i, a Gaussian kernel of width R): rho(t + 1) - rho(t) + div j(t + 1/2) has a remainder, relative to the
    change of rho, that falls with R (as (hop/R)^2) and is under one per cent at R = 4."""
    gas = FL.at_rest(6, "bit")
    gas.step(5)
    rel = [FL.continuity_remainder(gas, R) for R in (1, 2, 4)]
    assert rel[0] > rel[1] > rel[2] and rel[2] < 1e-2 and rel[0] / rel[2] > 10, rel


@expected_failure(lambda: "the count the screen shows is not kept: of the chronons on shown holons at our place (x in A4, "
                  "the hidden part in the window) {} remain after one tick and {} after one day under the machine's "
                  "rule; a chronon that crosses an edge with a part in V_4 leaves our place of spacetime, and the "
                  "drift's hidden part carries it out of the window".format(*FL.seen_share_after((1, DAY))))
def test_target_the_count_the_screen_shows_is_kept() -> None:
    """TARGET (LL sec. 1): the count the screen shows is kept after one tick and one day.
    tolerance: 1e-9 allows float rounding around unit share (ratio of integer counts)."""
    shares = FL.seen_share_after((1, DAY))
    assert all(abs(s - 1) < 1e-9 for s in shares), shares


def _rest_flux(rule: str) -> np.ndarray:
    gas = FL.at_rest(8, rule)
    rho, j, Pi = FL.far_view(gas, np.zeros((1, 2)), 4)
    return Pi[0] / rho[0]


@expected_failure(lambda: "at rest (every shown holon with its 240 chronons) the far-view flux per chronon under the "
                  "machine's rule has eigenvalues {:.6f} and {:.6f} (ratio {:.4f}): the screen drifts lie on two "
                  "perpendicular lines, set by theta, which the screen's turn does not keep; 'every' has no flow and "
                  "'signed' a current at rest".format(*np.linalg.eigvalsh(_rest_flux('bit')),
                                                       np.divide(*np.linalg.eigvalsh(_rest_flux('bit')))))
def test_target_at_rest_the_flux_is_a_pressure() -> None:
    """TARGET (Pascal; LL sec. 2): at rest Pi = p 1, p > 0.
    tolerance: 1e-2 allows finite-patch (radius 8, R=4) kernel discretization on the stress tensor ratio."""
    Pi = _rest_flux("bit")
    ev = np.linalg.eigvalsh(Pi)
    assert ev.min() > 0 and ev.max() / ev.min() - 1 < 1e-2, ev


def test_the_flux_at_rest_is_the_mean_of_the_drifts() -> None:
    """Guard: the far view at rest reads the rings' drifts, Pi/rho = sum_a v(a) v(a)^T / 240, and the mean drift is
    nought under 'bit' and 'every' (a gas at rest), not under 'signed' (a current at rest).
    tolerance: atol=1e-8 covers far_view._merge's 9-decimal rounding."""
    for rule in H.Holons.RULES:
        v = FL.screen_part(FL.day_drift(rule)) / DAY
        assert np.allclose(_rest_flux(rule), v.T @ v / ROOT_COUNT, atol=1e-8)
        assert (np.abs(v.mean(axis=0)).max() < 1e-9) == (rule != "signed")


@expected_failure(lambda: "the equation of state from the counts is the free gas's p = rho <v_n^2>, so c_s^2 = "
                  "<v_n^2>: c_s/c = {:.4f} and {:.4f} along the two axes (c the front, the fastest drift, {:.4f} a "
                  "tick), not 1/sqrt2 (nor 1/sqrt3)".format(*FL.sound_over_front("bit"), FL.front_speed("bit")))
def test_target_sound_is_the_radiation_fluids() -> None:
    """TARGET (LL secs. 64 and 134): c_s^2 = dp/drho = c^2/d, d the dimension the fluid fills: c/sqrt3 in three
    dimensions, c/sqrt2 on the screen's two. dp/drho from two gases at rest whose densities differ by two.
    tolerance: rtol=2e-2 allows finite-patch (radius 8, R=4) discretization on dp/drho."""
    p1, r1 = FL.pressure_at_rest(8, "bit", copies=1)
    p2, r2 = FL.pressure_at_rest(8, "bit", copies=2)
    cs2 = (p2 - p1) / (r2 - r1)
    c = FL.front_speed("bit")
    assert np.allclose(cs2, c * c / 2, rtol=2e-2), (cs2, c)


def test_the_pressure_is_linear_in_the_count() -> None:
    """The equation of state from the counts: p = rho <v_n^2> (Bernoulli's kinetic pressure), linear: doubling every
    holon's chronons doubles p and rho, so dp/drho = p/rho."""
    p1, r1 = FL.pressure_at_rest(8, "bit", copies=1)
    p2, r2 = FL.pressure_at_rest(8, "bit", copies=2)
    assert np.allclose(r2, 2 * r1) and np.allclose(p2, 2 * p1)


@expected_failure(lambda: "the gas streams freely (no meeting in the hop): a density wave of wavelength {:.0f} along "
                  "the faster axis keeps {:.3f} of its amplitude after one sound period and is {:.3f} off cos(c_s k t) "
                  "at worst over two: the mean of cos(k.v t) over the drifts, not one sound wave".format(*FL.sound_wave_miss()))
def test_target_a_density_wave_travels_at_the_speed_of_sound() -> None:
    """TARGET (LL sec. 64): a small density wave delta rho ~ cos(k x) evolves as cos(c_s k t), c_s^2 = dp/drho, for
    at least two periods (within 0.05).
    tolerance: 0.05 allows discrete-tick sampling and O(k^2) dispersion over two periods at wavelength 4 days."""
    lam, kept, worst = FL.sound_wave_miss()
    assert worst < 0.05, (lam, kept, worst)


def test_momentum_is_kept_in_the_far_view() -> None:
    """TARGET (LL sec. 7, the momentum half): d g/dt + div Pi = 0, g = sum v_i K, over whole days (each chronon's
    velocity its day drift; a day carries a chronon up to seven screen units, so R from 4): the remainder relative to
    the change of g falls with R and is under one per cent at R = 16."""
    gas = FL.at_rest(10, "bit")
    rel = [FL.momentum_remainder(gas, R) for R in (4, 8, 16)]
    assert rel[0] > rel[1] > rel[2] and rel[2] < 1e-2, rel


@expected_failure(lambda: "Euler's closure fails in a flowing gas (the chronons with v.n > 0 counted twice): "
                  "Pi - rho u u has eigenvalues {:.6f} and {:.6f} per chronon, not one pressure".format(*FL.euler_closure("bit")))
def test_target_eulers_closure_holds_in_a_flowing_gas() -> None:
    """TARGET (LL sec. 2, 7): Pi = p 1 + rho u u in the far view of a flowing gas, u = j/rho.
    tolerance: 1e-2 allows finite-patch (radius 8, R=4) discretization on the isotropic pressure residual."""
    ev = FL.euler_closure("bit")
    assert ev[0] > 0 and ev[1] / ev[0] - 1 < 1e-2, ev


@expected_failure(lambda: "no finite shear viscosity: the free gas has no meeting, so a shear wave mixes in phase "
                  "and does not diffuse; nu = ln2/(k^2 t_half) is {} at k and {} at 2k (a diffusive mode gives one nu); "
                  "with no nu, eta/s is not defined".format(*FL.shear_nu("bit")))
def test_target_a_shear_wave_decays_by_viscosity_above_the_kss_bound() -> None:
    """TARGET (LL sec. 15; Kovtun, Son, Starinets 2005): a transverse momentum wave decays as exp(-nu k^2 t), one nu for
    every long wave, with eta/s >= 1/(4 pi).
    tolerance: 0.1 allows O(k^2) dispersion and discrete-tick half-life rounding between k and 2k."""
    nu1, nu2 = FL.shear_nu("bit")
    assert nu1 is not None and nu2 is not None and abs(nu2 / nu1 - 1) < 0.1, (nu1, nu2)
    assert FL.eta_over_s("bit") >= 1 / (4 * alphabet.half_turn())


def test_the_walk_energy_is_the_nets() -> None:
    """Guard: the packet's energy E(q), cos E = cos m cos qx cos qy cos qz, is observer.spacetime.net's dispersion plus m on the
    net's own grid."""
    from physics.observer.spacetime import net as N
    L, m = 16, 0.3
    qx = alphabet.turn() * np.fft.fftfreq(L)
    qh = alphabet.turn() * np.fft.rfftfreq(L)
    Q = np.stack(np.meshgrid(qx, qx, qh, indexing="ij"), axis=-1)
    assert np.allclose(FL.walk_energy(Q, m), N.box(L).dispersion(m) + m)


@expected_failure("the packet's miss falls as q0^2 (worst over the four directions 0.0186, 0.0046, 0.00116 at q0 = "
                  "0.2, 0.1, 0.05, the body diagonal worst, the axis best: the net's anisotropy, CRY-168's Delta_4), "
                  "but at q0 = 0.05 it is 1.16e-3, above the 1e-3 this test asked (run 2732's prediction 9, failed in "
                  "its number)")
def test_a_packet_moves_by_einsteins_law_in_every_direction() -> None:
    """TARGET (Einstein 1905): a packet of the walk (Gaussian in momentum, mean q0 along n, width q0/4, mass angle m =
    q0) moves at the velocity of omega^2 = k^2 + m^2 averaged over its momenta, along an axis, a face diagonal, the
    body diagonal and a generic direction; the relative miss falls with the scale, by more than ten from q0 = 0.2 to
    0.05, and is under 1e-3 at 0.05."""
    dirs = [(1, 0, 0), (1, 1, 0), (1, 1, 1), (1, 2, 3)]
    miss = []
    for q0 in (0.2, 0.1, 0.05):
        worst = 0.0
        for d in dirs:
            n = np.array(d, dtype=float) / np.linalg.norm(d)
            walk, law = FL.packet_velocity(q0, n, m=q0)
            worst = max(worst, float(np.linalg.norm(walk - law) / np.linalg.norm(law)))
        miss.append(worst)
    assert miss[0] > miss[1] > miss[2] and miss[0] / miss[2] > 10 and miss[2] < 1e-3, miss


def test_the_far_views_stress_meets_the_null_energy_condition() -> None:
    """TARGET (Hawking and Ellis 1973; the sign Jacobson 1995 needs): T_ab k^a k^b >= 0 for every null k = (1, n),
    T^00 = rho, T^0i = j/c, T^ij = Pi/c^2, c the front speed: at rest and in a flowing gas, in 72 directions."""
    c = FL.front_speed("bit")
    for flowing in (False, True):
        gas = FL.at_rest(8, "bit", tilt=(1.0, 0.0) if flowing else None)
        rho, j, Pi = FL.far_view(gas, np.zeros((1, 2)), 4)
        for k in range(72):
            ang = alphabet.turn() * k / 72
            n = np.array([math.cos(ang), math.sin(ang)])
            assert rho[0] - 2 * n @ j[0] / c + n @ Pi[0] @ n / c ** 2 >= -1e-12


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
