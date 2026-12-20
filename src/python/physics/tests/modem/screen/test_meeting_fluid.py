"""Meetings make the gas a fluid? (run 2733)

Run 2732 (tests/modem/screen/test_fluid.py) found the screen's free hop gives on the screen a free gas: count and momentum
kept in the far view, but no pressure, no sound, no Euler closure, no viscosity: the hop has no meetings. Here the
chronons that meet on a holon at a tick are turned by E9's bracket's two-body meeting (run 2727, math.e8.bracket):

    Omega = sum (.|.)^-1_(mu nu) ad b_mu (x) ad b_nu / (2 h^v)  on g (x) g,   U = exp(i theta Omega),
    on every pair of states of g = E8 (240 root vectors, 8 Cartan vectors), block by weight.

A chronon's state after a meeting is read by its weight (a body is never in two places: the edge is read). Boltzmann's
count (the Stosszahlansatz): the partner is drawn from the holon's one-body state sigma, every chronon meets once a tick:

    Phi(sigma) = sym. marginal of D[U (sigma (x) sigma) U^+] / Tr sigma,   then the tick: x -> x + k(w a) a, a -> w a.

theta is not fixed by the bracket: the run reads one full turn a tick (U = exp(2 pi i Omega), whose period is the day,
run 2727) and tests at theta = 0.3, 1.7, one turn and seven turns what must not depend on it.

The far view: linear response of the uniform 8D gas to e^(i K.x), K = P^T kappa on the screen (P the screen part, as in
physics.modem.screen.fluid): M(kappa) = hop(kappa) o turn o Phi'(sigma_eq), its eigenvalues lambda = e^(-i omega) per tick.

The targets, each with its source (rule 22); misses stay expected failures stating the target:
    1. Continuity, d rho/dt + div j = 0 (Landau and Lifshitz, Fluid Mechanics, 2nd ed. 1987, sec. 1).
    2. Momentum kept, d g/dt + div Pi = 0 (LL sec. 7).
    3. Pascal's law, at rest Pi = p 1 (LL sec. 2); Euler's closure Pi = p 1 + rho u u in a flowing gas (LL sec. 7).
    4. Sound: a density wave travels at c_s, c_s^2 = dp/drho (LL sec. 64), and c_s = c/sqrt(d) for a radiation fluid
       (LL sec. 134), d = 2 on the screen.
    5. Viscosity: transverse momentum decays as exp(-nu k^2 t), one nu for every long wave (LL sec. 15), and
       eta/s >= 1/(4 pi) (Kovtun, Son and Starinets 2005, PRL 94, 111601, doi 10.1103/PhysRevLett.94.111601).
    6. The H-theorem: the meetings drive any state to equilibrium, the entropy never falling (Boltzmann 1872,
       Wiener Ber. 66, 275; for transition rates from a unitary, Pauli 1928, Sommerfeld Festschrift, p. 30), and
       the equilibrium is Gibbs's in the conserved quantities.

Run:  PYTHONPATH=src/python python src/python/physics/tests/modem/screen/test_meeting_fluid.py
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction as F

import numpy as np

from physics.math import alphabet
from physics.math.counts import ROOT_COUNT
from physics.math.e8 import bracket as B
from physics.modem.screen import meeting_fluid as MF
from physics.tests.targets import expected_failure, run_module

THETAS = (0.3, 1.7, alphabet.turn(), 7 * alphabet.turn())
KAPPA = 0.02          # a long wave on the screen at theta one turn (wavelength about 300 screen units)


def kappa_long(theta: float) -> float:
    """A long wave at theta: KAPPA scaled by the meetings' relaxation gap (the inverse mean free time), so that kappa
    times the mean free path is the same at every theta (hydrodynamics is the limit kappa l -> 0)."""
    return KAPPA * MF.relaxation_gap(theta) / MF.relaxation_gap(alphabet.turn())


# ------------------------------------------------------------------------------------------------- guards (rule 21)
def test_the_pair_meeting_is_the_brackets_on_every_block() -> None:
    """Guard: the blocks by weight cover g (x) g (248^2 states: one of 304, 240 of 72, 2160 of 14, 6720 of 2, 240 of 1);
    on the weight-nought block Omega is bracket.py's (the same spectrum -1, -1/2, -1/5, 1/30, 0 with multiplicities 1,
    8, 35, 120, 140); in every block Omega is symmetric in an orthonormal frame, so U(theta) is unitary."""
    census = MF.block_census()
    assert census == {304: 1, 72: 240, 14: 2160, 2: 6720, 1: 240}, census
    assert sum(k * v for k, v in census.items()) == B.dimension() ** 2
    assert MF.zero_block_spectrum() == {F(-1): 1, F(-1, 2): 8, F(-1, 5): 35, F(1, 30): 120, F(0): 140}
    assert MF.symmetry_defect() < 1e-12
    for th in THETAS:
        assert MF.unitarity_defect(th) < 1e-9


def test_a_meeting_keeps_the_count_and_the_weight_at_every_theta() -> None:
    """Guard: Phi keeps Tr sigma and the weight sum_a sigma(a) a exactly and gives a state (positive), at every theta."""
    rng = np.random.default_rng(2733)
    for th in THETAS:
        for _ in range(2):
            s = MF.random_state(rng)
            t = MF.collide(s, th)
            assert abs(MF.count(t) - MF.count(s)) < 1e-12
            assert np.abs(MF.weight(t) - MF.weight(s)).max() < 1e-12
            assert MF.is_state(t)


def test_the_meeting_is_cpt_whole_in_the_gas() -> None:
    """Guard (rule 21, the debugger): the gas's meeting commutes with C (E_a <-> E_-a, H -> -H) and with the tick's turn,
    and T holds: Omega is real, so U(-theta) is U(theta)'s complex conjugate, and time reversal (antiunitary, Wigner)
    sends Phi_theta(sigma) to Phi_-theta(sigma*) = Phi_theta(sigma)*: C and T each, so CPT."""
    rng = np.random.default_rng(5)
    s = MF.random_state(rng)
    th = alphabet.turn()
    assert MF.distance(MF.collide(MF.charge_conjugate(s), th), MF.charge_conjugate(MF.collide(s, th))) < 1e-12
    assert MF.distance(MF.collide(MF.turn(s), th), MF.turn(MF.collide(s, th))) < 1e-12
    assert MF.distance(MF.collide(MF.conjugate(s), -th), MF.conjugate(MF.collide(s, th))) < 1e-12


def test_the_linearised_meeting_is_phis_derivative() -> None:
    """Guard: the fast root columns of Phi'(sigma_eq) equal the slow ones built input by input through Phi's own
    bilinear map, and Phi(sigma_eq + eps) - sigma_eq is Phi'(eps) to second order in eps."""
    th = alphabet.turn()
    L = MF.linear_meeting(th)
    cols = [0, 17, 239, ROOT_COUNT + 3, ROOT_COUNT + 9 * 3]
    assert np.abs(MF.linear_meeting_columns_slow(th, cols) - L[:, cols]).max() < 1e-12
    rng = np.random.default_rng(11)
    d = MF.random_state(rng)
    eps = 1e-5
    u = MF.uniform()
    mixed = MF.State((1 - eps) * u.f + eps * d.f, (1 - eps) * u.rho + eps * d.rho)
    lin = u.vector() + L @ (mixed.vector() - u.vector())
    assert np.abs(MF.collide(mixed, th).vector() - lin).max() < 10 * eps ** 2


def test_weight_block_structure_matches_bilinear_reference() -> None:
    """Guard: E8 weight conservation and unitarity factor (T1 + T2) D[U (s1 x s2) U^+] across the five size classes
    (Kac 1990 sec. 7.8): d=1,2 have theta-independent trace marginals; d=14 has a W(E8)-invariant 3-parameter |U|^2;
    Cartan entries sit only in d=72 (56 root + 8 (c, H) + 8 (H, c)) and d=304 (240 root + 64 (H, H)), matching the
    general block bilinear map and slow Cartan linear-response columns to 1e-12."""
    blks = MF._blocks()
    u_map = MF._unitaries(1.7)
    for d in (1, 2, 14):
        p, q = blks[d][0] // MF.DIM, blks[d][0] % MF.DIM
        assert (p < ROOT_COUNT).all() and (q < ROOT_COUNT).all()
        if d in (2, 14):
            assert (p == q[:, ::-1]).all()
    prob14 = np.abs(u_map[14]) ** 2
    assert np.abs(prob14 - prob14[0:1]).max() < 1e-12
    a14, b14, c14 = float(prob14[0, 0, 0]), float(prob14[0, 0, 13]), float(prob14[0, 0, 1])
    want14 = (a14 - c14) * np.eye(14) + (b14 - c14) * np.eye(14)[::-1] + c14 * np.ones((14, 14))
    assert np.abs(prob14[0] - want14).max() < 1e-12
    p72, q72 = blks[72][0] // MF.DIM, blks[72][0] % MF.DIM
    assert ((p72 >= ROOT_COUNT).sum(axis=1) == 8).all() and ((q72 >= ROOT_COUNT).sum(axis=1) == 8).all()
    p304, q304 = blks[304][0] // MF.DIM, blks[304][0] % MF.DIM
    assert ((p304 >= ROOT_COUNT) & (q304 >= ROOT_COUNT)).sum() == 64

    rng = np.random.default_rng(2026)
    s1, s2 = MF.random_state(rng), MF.random_state(rng)
    for th in (1.7, alphabet.turn()):
        fast = MF._bilinear_weight_diag(s1.f, s1.rho, s2.f, s2.rho, th)
        ref = MF._bilinear_general(s1.matrix(), s2.matrix(), th)
        assert np.abs(fast - ref).max() < 1e-12
        cart_cols = MF._cartan_columns(th)
        sample = [ROOT_COUNT, ROOT_COUNT + 1, ROOT_COUNT + 9, ROOT_COUNT + 20, ROOT_COUNT + 37, ROOT_COUNT + 63]
        slow = MF.linear_meeting_columns_slow(th, sample)
        assert np.abs(cart_cols[:, [c - ROOT_COUNT for c in sample]] - slow).max() < 1e-12


def test_the_still_lines_momentum_is_kept_by_meetings_and_tick() -> None:
    """Guard: the momentum along the tick's still line P1 (w P1 = P1, in V_4), sum sigma(a) <a, P1>, is kept by every
    meeting and by the turn, at every theta: the one component of the weight the far view keeps."""
    rng = np.random.default_rng(3)
    for th in THETAS:
        s = MF.random_state(rng)
        assert abs(MF.still_line_momentum(MF.tick(s, th)) - MF.still_line_momentum(s)) < 1e-12


def test_the_hop_of_the_gas_is_the_holons() -> None:
    """Guard: the hop in the linear response reads the same bits and the same turn as modem.screen.fluid's gas (Holons)."""
    from physics.modem.screen import fluid as FL
    for rule in ("bit", "every"):
        assert np.allclose(MF.hop_vectors(rule), FL.bits(rule)[:, None] * FL.ROOTS)
    assert (MF.turn_permutation() == FL.ring_step()).all()


def test_every_tick_alone_gives_hermanns_isotropic_stress() -> None:
    """Guard: under 'every' the equilibrium's per-tick stress is isotropic, (240/248) x 1/4 = 15/62 per chronon on each
    axis (Hermann 1934: the 240 roots carried onto themselves by the screen's fifth of a turn), the Cartan states
    resting."""
    rho, j, Pi = MF.far_view(MF.uniform(), "every")
    assert abs(rho - 1) < 1e-12 and np.abs(j).max() < 1e-12
    assert np.allclose(Pi / rho, np.eye(2) * 15 / 62)


# -------------------------------------------------------------------------------------------------------- 1. the count
def test_continuity_the_count_is_kept_with_meetings() -> None:
    """TARGET (LL sec. 1): the count is kept: Phi keeps Tr sigma, the hop moves every chronon and makes none; in the
    far view the count is a left eigenvector of M(0) with eigenvalue one, at every theta, and to first order in kappa
    the count's change is minus the divergence of the current of the chronons that hop (after their meeting):
    <n| M(kappa) = <n| - i kappa . <j| Phi' + O(kappa^2)."""
    for th in THETAS:
        M0 = MF.linear_tick(np.zeros(2), th, "bit")
        n = MF.count_covector()
        assert np.abs(n @ M0 - n).max() < 1e-12
        k = np.array([KAPPA, 0.0])
        Mk = MF.linear_tick(k, th, "bit")
        jx = MF.current_covector("bit")[0]
        assert np.abs(n @ Mk - (n - 1j * KAPPA * jx @ MF.linear_meeting(th))).max() < KAPPA ** 2


# -------------------------------------------------------------------------------------------------------- 2. momentum
@expected_failure(lambda: "the meetings keep the weight, but the tick turns the screen part of it by {:.1f} degrees a "
                  "tick (the screen's fifth of a turn): a flowing gas's screen momentum returns only every five ticks; "
                  "only the momentum along the tick's still line (in V_4) is kept".format(MF.screen_turn_degrees()))
def test_target_a_flowing_gas_keeps_its_screen_momentum() -> None:
    """TARGET (LL sec. 7): with no gradient, d g/dt = 0: the screen momentum g = sum sigma(a) P a of a homogeneous flowing
    gas (the Gibbs state with a weight) is the same after one tick of meetings and hops."""
    lam = 0.3 * MF.screen_direction(0)
    s = MF.gibbs(lam)
    for th in THETAS:
        g0, g1 = MF.screen_momentum(s), MF.screen_momentum(MF.tick(s, th))
        assert np.abs(g1 - g0).max() < 1e-9 * np.abs(g0).max(), (g0, g1)


# ---------------------------------------------------------------------------------------------- 3. Pascal and Euler
@expected_failure(lambda: "the meetings' equilibrium is equal weight on the 248 states, but under the machine's rule the "
                  "hop reads theta, so the per-tick stress has eigenvalues {:.6f} and {:.6f} per chronon (ratio "
                  "{:.4f}), not one pressure".format(*MF.rest_stress_eigenvalues("bit"),
                                                     np.divide(*MF.rest_stress_eigenvalues("bit"))))
def test_target_at_rest_the_stress_is_one_pressure() -> None:
    """TARGET (Pascal; LL sec. 2): at rest Pi = p 1, p > 0, for the meetings' equilibrium under the machine's hop.
    tolerance: 1e-2 is a 1% isotropy criterion on the rest stress eigenvalues."""
    rho, j, Pi = MF.far_view(MF.uniform(), "bit")
    ev = np.linalg.eigvalsh(Pi / rho)
    assert ev.min() > 0 and ev.max() / ev.min() - 1 < 1e-2, ev


@expected_failure(lambda: "Euler's closure fails in the flowing Gibbs gas: Pi/rho - u u has eigenvalues {:.6f} and {:.6f} "
                  "under the machine's rule".format(*MF.euler_closure("bit")))
def test_target_eulers_closure_holds_in_a_flowing_gas() -> None:
    """TARGET (LL secs. 2, 7): Pi = p 1 + rho u u, u = j/rho, in the flowing equilibrium (Gibbs in the weight, a fixed
    point of the meetings), under the machine's hop.
    tolerance: 1e-2 is a 1% isotropy criterion on Pi/rho - u u at Mach 0.5."""
    ev = MF.euler_closure("bit")
    assert ev[0] > 0 and ev[1] / ev[0] - 1 < 1e-2, ev


# --------------------------------------------------------------------------------------------------- 4. sound
@expected_failure(lambda: "a density wave travels only along the gas's axis and at |kappa^.V| = {:.5f} there, not at "
                  "c_s = sqrt(dp/drho) = {:.4f} (theta one turn; the speeds of the slowest modes at kappa = {} along "
                  "the axis: {}): it is the density riding on the momentum along the still line, not on a screen "
                  "momentum, which the tick turns".format(float(np.linalg.norm(MF.axis_velocity("bit"))),
                                                          MF.sound_speed("bit"), KAPPA, MF.density_mode_speeds(KAPPA)))
def test_target_a_density_wave_travels_at_the_speed_of_sound() -> None:
    """TARGET (LL sec. 64): the far view has a pair of modes lambda = exp(-+ i c_s kappa - Gamma kappa^2), underdamped,
    c_s^2 = dp/drho from the equilibrium's counts (p = n.Pi.n), within five per cent, at long waves kappa and kappa/2,
    along both of the stress's axes and at every theta.
    tolerance: 0.05 on phase speed allows O(kappa^2) dispersion; 1 - |lambda| < c_s kappa / 3 requires the mode to be underdamped."""
    _assert_sound_travels()


def _assert_sound_travels() -> None:
    for th in THETAS:
        for axis in (0, 1):
            cs = MF.sound_speed("bit", axis)
            for k in (kappa_long(th), kappa_long(th) / 2):
                lam = MF.modes(k * MF.stress_axis("bit", axis), th, "bit")
                best = lam[np.argmin(np.abs(lam - np.exp(-1j * cs * k)))]
                assert abs(-np.angle(best) / (cs * k) - 1) < 0.05 and 1 - abs(best) < cs * k / 3, (th, axis, k, best)


@expected_failure(lambda: "c_s/c = {:.4f} and {:.4f} (c the front, the fastest hop, {:.4f} a tick), not 1/sqrt2: and "
                  "no sound wave travels".format(*MF.sound_over_front("bit"), MF.front_speed("bit")))
def test_target_sound_is_the_radiation_fluids() -> None:
    """TARGET (LL sec. 134): c_s = c/sqrt(d), d = 2 on the screen, c the front speed of the gas.
    tolerance: 2e-2 is a 2% criterion on c_s / (c / sqrt 2)."""
    for r in MF.sound_over_front("bit"):
        assert abs(r * math.sqrt(2) - 1) < 2e-2, r
    _assert_sound_travels()


# ------------------------------------------------------------------------------------------------------- 5. viscosity
@expected_failure(lambda: "the in-plane transverse momentum is turned by the tick: no in-plane shear mode decays "
                  "diffusively; the slowest modes at kappa = {} besides the density's: {}".format(
                      KAPPA, MF.slow_mode_summary(KAPPA)))
def test_target_an_in_plane_shear_wave_decays_by_viscosity() -> None:
    """TARGET (LL sec. 15): the screen momentum transverse to kappa decays as exp(-nu kappa^2 t), one nu at kappa and
    kappa/2 (within ten per cent), at every theta: a mode whose eigenvector carries the in-plane transverse momentum.
    tolerance: 0.1 allows O(kappa^2) Burnett corrections between kappa and kappa/2."""
    for th in THETAS:
        nus = [MF.in_plane_shear_nu(k, th, "bit") for k in (kappa_long(th), kappa_long(th) / 2)]
        assert None not in nus and abs(nus[1] / nus[0] - 1) < 0.1, (th, nus)


@expected_failure(lambda: "the momentum along the still line is transverse to every kappa on the screen, but along the "
                  "gas's axis (the faster stress axis, at {:.0f} degrees) it travels with the density at |V| = {:.5f} a "
                  "tick: a damped wave, not a shear mode; across the axis it decays diffusively with nu = {:.6f} "
                  "(theta one turn)".format(math.degrees(math.atan2(*MF.stress_axis("bit", 0)[::-1])),
                                            float(np.linalg.norm(MF.axis_velocity("bit"))),
                                            MF.still_line_shear_nu(KAPPA * MF.stress_axis("bit", 1), alphabet.turn(), "bit")))
def test_target_the_momentum_along_the_still_line_decays_by_viscosity() -> None:
    """TARGET (LL sec. 15): transverse momentum decays as exp(-nu kappa^2 t) and does not travel, one nu for every long
    wave: the momentum along the tick's still line P1 (kept by the meetings and by the tick; transverse to every kappa
    on the screen) has a mode with 1 - |lambda| = nu kappa^2, its phase under a hundredth of its decay, nu the same at
    kappa and kappa/2 within ten per cent, at every theta, along both stress axes.
    tolerance: 0.1 allows O(kappa^2) Burnett corrections between kappa and kappa/2."""
    for th in THETAS:
        for axis in (0, 1):
            nus = []
            for k in (kappa_long(th), kappa_long(th) / 2):
                kv = k * MF.stress_axis("bit", axis)
                lam = MF.still_line_mode(kv, th, "bit")
                assert lam is not None and abs(np.angle(lam)) < 0.01 * (1 - abs(lam)), (th, axis, k, lam)
                nus.append(-math.log(abs(lam)) / k ** 2)
            assert nus[0] > 0 and abs(nus[1] / nus[0] - 1) < 0.1, (th, axis, nus)


def test_across_the_axis_the_still_lines_momentum_diffuses() -> None:
    """Across the gas's axis (kappa along the smaller stress axis) the momentum along the still line decays as
    exp(-nu kappa^2 t) without travelling (phase under a hundredth of the decay), one nu at kappa and kappa/2 within ten
    per cent, at theta 1.7, one turn and seven turns: a shear viscosity, in that direction only (nu rises with theta;
    lab notes). At theta = 0.3 the long wave's decay a tick, nu kappa^2 ~ 4e-14, is at the float's resolution.
    tolerance: 0.1 allows O(kappa^2) Burnett corrections between kappa and kappa/2 (0.01 phase-to-decay for non-travelling)."""
    for th in THETAS[1:]:
        nus = []
        for k in (kappa_long(th), kappa_long(th) / 2):
            lam = MF.still_line_mode(k * MF.stress_axis("bit", 1), th, "bit")
            assert lam is not None and abs(np.angle(lam)) < 0.01 * (1 - abs(lam)), (th, k, lam)
            nus.append(-math.log(abs(lam)) / k ** 2)
        assert nus[0] > 0 and abs(nus[1] / nus[0] - 1) < 0.1, (th, nus)


def test_the_density_rides_on_the_still_lines_momentum() -> None:
    """The far view's two slow fields are the count and the momentum along the still line. Their linear equations,
    d n/dt + kappa.V m = 0 and d m/dt + kappa.V n = 0 (V = <p1 v>/sqrt(<p1^2>) from the equilibrium's counts, p1 the
    still-line part of a root, v its screen hop), give a damped wave at |kappa^.V|: the slowest pair of modes travels at
    that speed within one per cent, along the gas's axis, along a generic screen direction, and at nought across the
    axis, at every theta; V lies along the faster stress axis and |V|^2 = 9/31000 exactly (as a float, 1e-15)."""
    V = MF.axis_velocity("bit")
    assert abs(V @ V - 9 / 31000) < 1e-15
    assert abs(abs(V @ MF.stress_axis("bit", 0)) - np.linalg.norm(V)) < 1e-12
    for th in THETAS:
        k = kappa_long(th)
        for n in (MF.stress_axis("bit", 0), np.array([1.0, 0.0]), MF.stress_axis("bit", 1)):
            lam = MF.modes(k * n, th, "bit")
            pair = lam[np.argsort(np.abs(lam - 1))[:2]]
            speeds = np.sort(-np.angle(pair) / k)
            want = abs(n @ V)
            assert np.abs(speeds - np.array([-want, want])).max() < 0.01 * max(want, 1e-3), (th, n, speeds, want)


@expected_failure("eta/s needs eta and s in units with hbar = k_B = 1 (the momentum of a chronon and the action of a "
                  "tick read in the package's units): not built; the kinematic nu is computed")
def test_target_eta_over_s_is_above_the_kss_bound() -> None:
    """TARGET (Kovtun, Son, Starinets 2005): eta/s >= 1/(4 pi) for the gas's shear viscosity and entropy density."""
    assert MF.eta_over_s("bit") >= 1 / (4 * alphabet.half_turn())


# ---------------------------------------------------------------------------------------------- 6. the H-theorem
def test_the_meetings_drive_the_gas_to_gibbs_with_the_entropy_rising() -> None:
    """TARGET (Boltzmann 1872; Pauli 1928): from a far start (all chronons on six roots of weight sum nought, no Cartan
    states) the entropy S = -Tr sigma ln sigma never falls under ticks with meetings, at every theta, and at theta one
    turn reaches ln 248 (equal weight, the Gibbs state at weight nought) within 1e-6 in 300 ticks; the meetings' fixed
    points are the Gibbs family exactly: the linearised meeting at equilibrium has eigenvalue one with multiplicity
    nine (the count and the eight weights), every other eigenvalue inside the unit circle, at every theta."""
    for th in THETAS:
        s = MF.far_start()
        S = [MF.entropy(s)]
        for _ in range(300 if th == alphabet.turn() else 40):
            s = MF.tick(s, th)
            S.append(MF.entropy(s))
        assert all(b >= a - 1e-12 for a, b in zip(S, S[1:])), th
        assert S[-1] > S[0] + 0.1, th
        if th == alphabet.turn():
            assert abs(S[-1] - math.log(B.dimension())) < 1e-6, (th, S[-1])
        ev = np.linalg.eigvals(MF.linear_meeting(th))
        assert int((np.abs(ev - 1) < 1e-9).sum()) == 1 + 8, th
        assert np.sort(np.abs(ev))[-10] < 1 - 1e-6, th


def test_the_flowing_gibbs_state_is_a_fixed_point_of_the_meetings() -> None:
    """The Gibbs state with a weight, sigma ~ exp(lambda . H) (exp(lambda . a) on E_a, equal on the Cartan), is kept by
    the meetings at every theta (it is the flowing equilibrium the Euler test reads)."""
    rng = np.random.default_rng(7)
    lam = rng.normal(size=8) * 0.2
    s = MF.gibbs(lam)
    for th in THETAS:
        assert MF.distance(MF.collide(s, th), s) < 1e-12


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
