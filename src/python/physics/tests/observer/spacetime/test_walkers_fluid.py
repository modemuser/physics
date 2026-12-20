"""The fluid where the observer is: walkers meeting on E12's net (run 2739).

Runs 2732 and 2733 (tests/modem/screen/test_fluid.py, test_meeting_fluid.py) looked for the fluid on the screen (E9's holon
net) and found none: the tick turns the screen's momentum by a fifth of a turn a tick. Their lead: the fluid lives
where the observer is. Here the walkers live on E12's net (observer.spacetime.net: the places of a body-centred cubic net, the
eight links), each with a quasi-momentum q, the walk's own quasi-energy E(q),

    cos E = cos m cos qx cos qy cos qz,     v = grad E (the far view's velocity, a step),

and an internal state in g = E8 at the meetings' equilibrium (run 2733: equal weight on the 248 states). Two walkers at
one place at one step meet by the bracket's U = exp(i theta Omega) on their internal states; a meeting at one place and
one step is a contact, so the scattered part (U - 1)|in> carries no memory of the momenta: the pair scatters with the
chance sum_lambda |<lambda|in>|^2 sin^2(theta lambda / 2) (S - 1 of an s-wave), and its momenta go uniformly onto the
shell d^3q3 delta(E1 + E2 - E3 - E4), q3 + q4 = q1 + q2 (the net's translations keep the quasi-momentum, the step's
the quasi-energy). theta is read as one full turn, as run 2733 read it.

The targets, each with its source (rule 22); misses stay expected failures stating the target:
    1. Continuity d n/dt + div j = 0 and momentum kept, three directions (Landau and Lifshitz, Fluid Mechanics,
       2nd ed. 1987, secs. 1 and 7).
    2. Pascal's law: at rest the stress is p 1 (LL sec. 2).
    3. Euler's closure: T^(mu nu) = w u^mu u^nu - p g^(mu nu) in a flowing gas (LL secs. 7 and 133).
    4. Sound: c_s^2 = (dp/d eps) at fixed s/n (LL sec. 64); c_s = c/sqrt3 for a gas of massless walkers (the radiation
       fluid, LL sec. 134); for massive walkers the relativistic Boltzmann gas's (Juttner 1911, Ann. Phys. 339, 856;
       Synge, The Relativistic Gas, 1957; Cercignani and Kremer, The Relativistic Boltzmann Equation, 2002, sec. 3.1):
       e/T = 3 + z K1(z)/K2(z), z = m/T, c_s^2 = (c_v + 1) T / (c_v (e + T)); a velocity wave travels at c_s.
    5. The H-theorem (Boltzmann 1872, Wiener Ber. 66, 275; Pauli 1928, Sommerfeld Festschrift, p. 30) and the
       relaxation to Juttner's distribution f ~ exp(-E/T) (Juttner 1911).
    6. Shear viscosity: transverse momentum decays as exp(-nu k^2 t), one nu for every long wave (LL sec. 15), and
       eta/s >= 1/(4 pi) with hbar = k_B = 1 (Kovtun, Son and Starinets 2005, PRL 94, 111601,
       doi 10.1103/PhysRevLett.94.111601).

Run:  PYTHONPATH=src/python python src/python/physics/tests/observer/spacetime/test_walkers_fluid.py
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction as F
from functools import lru_cache

import numpy as np
from scipy import special, stats

from physics.math import alphabet
from physics.math.e8 import bracket as B
from physics.observer.spacetime import fluid as FL
from physics.tests.targets import expected_failure, run_module

TURN = alphabet.turn()
T_LOW = 0.1           # number: a low temperature, a tenth of a radian a step (the far view: lattice corrections ~ T^2)
T_GAS = 0.15          # number: the simulated gases' temperature (umklapp needs |q| near 2.2: weight e^(-2.2/T) negligible)
N_GAS = 0.25          # number: walkers a place in the simulated gases (the occupation f stays below one)


# ------------------------------------------------------------------------------------------------- guards (rule 21)
def test_the_pair_meetings_spectrum_is_the_casimirs_on_g_times_g() -> None:
    """Guard: Omega on g (x) g has the eigenvalue (C(V) - 2 C(g)) / 2 on each irreducible V (C(g) = 1): the singlet
    -1, the adjoint (in Lambda^2) -1/2, the 3875 -1/5, the 27000 1/30, the 30380 nought (Slansky 1981, Phys. Rep. 79,
    table: 248 x 248 = 1 + 248 + 3875 + 27000 + 30380); the weight-nought block is bracket.py's."""
    spec = FL.pair_spectrum()
    assert spec == {F(-1): 1, F(-1, 2): 248, F(-1, 5): 3875, F(1, 30): 27000, F(0): 30380}, spec
    assert sum(spec.values()) == B.dimension() ** 2
    assert set(B.meeting_spectrum()) <= set(spec)


def test_the_scatter_chance_is_the_mean_of_sin_squared_half_the_phase() -> None:
    """Guard: P(theta) = <sin^2(theta lambda/2)> over g (x) g lies in [0, 1], is nought at theta = 0, and at one turn is
    (248 + 3875 sin^2(pi/5) + 27000 sin^2(pi/30)) / 248^2."""
    assert FL.scatter_chance(0.0) == 0.0
    for th in (0.3, 1.7, TURN, 7 * TURN):
        assert 0.0 <= FL.scatter_chance(th) <= 1.0
    s2 = lambda x: math.sin(x) ** 2  # noqa: E731
    want = (248 + 3875 * s2(TURN / 10) + 27000 * s2(TURN / 60)) / 248 ** 2
    assert abs(FL.scatter_chance(TURN) - want) < 1e-12, (FL.scatter_chance(TURN), want)


def test_the_walks_light_speed_is_one() -> None:
    """Guard: c = lim |grad E| as q -> 0 for m = 0, along an axis exactly one, along the body diagonal one to O(q^2)."""
    for n in (np.array([1.0, 0, 0]), np.array([1.0, 1, 1]) / math.sqrt(3), np.array([1.0, 2, 0]) / np.linalg.norm([1.0, 2, 0])):
        v = FL.velocity(1e-4 * n[None, :], 0.0)[0]
        assert abs(np.linalg.norm(v) - 1) < 1e-7, (n, v)
        assert np.abs(v - n).max() < 1e-7
    v = FL.velocity(np.array([[0.7, 0, 0]]), 0.0)[0]
    assert abs(v[0] - 1) < 1e-12 and abs(v[1]) < 1e-12


def test_a_meeting_keeps_the_count_the_three_momenta_and_the_energy() -> None:
    """Guard: every scattering keeps q1 + q2 exactly (three directions) and E1 + E2 to 1e-11, massless and massive."""
    rng = np.random.default_rng(2739)
    for m in (0.0, 0.1):
        q1, q2 = FL.juttner_sample(400, T_GAS, m, rng), FL.juttner_sample(400, T_GAS, m, rng)
        q3, q4, ok = FL.shell_sample(q1, q2, m, rng)
        assert ok.mean() > 0.9                       # a few high pairs find no shell (the zone's concave part): they pass
        assert np.abs((q3 + q4) - (q1 + q2))[ok].max() < 1e-12
        de = FL.energy(q3, m) + FL.energy(q4, m) - FL.energy(q1, m) - FL.energy(q2, m)
        assert np.abs(de[ok]).max() < 1e-11, np.abs(de[ok]).max()
        assert np.abs(q3 - q1)[ok].max() > 0.1                       # the momenta do change


def test_cpt_of_the_meeting_and_the_step() -> None:
    """Guard, the debugger (rule 21). P: the meeting of (-q1, -q2) with the same draws gives the mirror pair (-q4, -q3).
    T: the free step run back (q -> -q) returns every walker to its place exactly; the shell's weight Z(P, E) is the
    same for -P (the kernel d^3q3 delta(E) is symmetric between in and out). C: the scatter chance is the same for a
    pair and its conjugate (Omega commutes with C: run 2733), so the momenta do not see C."""
    rng = np.random.default_rng(1)
    q1, q2 = FL.juttner_sample(200, T_GAS, 0.0, rng), FL.juttner_sample(200, T_GAS, 0.0, rng)
    a3, a4, ok_a = FL.shell_sample(q1, q2, 0.0, np.random.default_rng(5))
    b3, b4, ok_b = FL.shell_sample(-q1, -q2, 0.0, np.random.default_rng(5))
    assert (ok_a == ok_b).all()
    assert np.abs(b3 + a4)[ok_a].max() < 1e-12 and np.abs(b4 + a3)[ok_a].max() < 1e-12
    gas = FL.Gas.uniform((16, 16, 16), 0.5, T_GAS, 0.0, np.random.default_rng(3), meet=False)
    x0, q0 = gas.x.copy(), gas.q.copy()
    for _ in range(25):
        gas.step()
    gas.reverse()
    for _ in range(25):
        gas.step()
    gas.reverse()
    assert np.abs(gas.x - x0).max() < 1e-9 and np.abs(gas.q - q0).max() == 0
    P, E = q1[:5] + q2[:5], FL.energy(q1[:5], 0.0) + FL.energy(q2[:5], 0.0)
    za, zb = FL.shell_weight(P, E, 0.0), FL.shell_weight(-P, E, 0.0)
    assert np.abs(za / zb - 1).max() < 1e-9
    assert FL.conjugate_scatter_chance_defect(TURN) < 1e-12


def test_joint_dispersion_and_gradient_matches_separate_calls() -> None:
    """Guard: joint (E, v) evaluation from one cos/sin pass agrees with separate energy() and velocity() to < 1e-14."""
    rng = np.random.default_rng(17)
    q_rand = rng.uniform(-2.0, 2.0, size=(200, 3))
    q_edge = np.array([[0.0, 0.0, 0.0], [0.7, 0.0, 0.0], [1.0, 1.0, 1.0], [TURN / 4, 0.0, 0.0],
                       [TURN / 4, TURN / 4, 0.0]])
    q = np.vstack([q_rand, q_edge])
    for m in (0.0, 0.1):
        E_ref, v_ref = FL.energy(q, m), FL.velocity(q, m)
        E_got, v_got = FL._energy_and_velocity(q, m)
        assert np.abs(E_got - E_ref).max() < 1e-14
        assert np.abs(v_got - v_ref).max() < 1e-14


def test_shell_k_matches_reference_bracketing_and_newton() -> None:
    """Guard: _shell_k with half-sum trig identity and active-ray retirement matches the reference loop to < 1e-13."""
    rng = np.random.default_rng(29)
    for m in (0.0, 0.1):
        q1, q2 = FL.juttner_sample(80, T_GAS, m, rng), FL.juttner_sample(80, T_GAS, m, rng)
        h = (q1 + q2) / 2
        etot = FL.energy(q1, m) + FL.energy(q2, m)
        d = rng.normal(size=(80, 3))
        d /= np.linalg.norm(d, axis=1, keepdims=True)
        # Reference bracketing + Newton on all rays
        n = len(h)
        g0 = 2 * FL.energy(h, m) - etot
        lo, hi, found = np.zeros(n), np.full(n, 0.125), np.zeros(n, dtype=bool)
        while True:
            open_ = ~found & (hi <= 8.0)
            if not open_.any():
                break
            g = FL.energy(h + hi[:, None] * d, m) + FL.energy(h - hi[:, None] * d, m) - etot
            hit = open_ & (g > 0)
            found |= hit
            lo = np.where(open_ & ~hit, hi, lo)
            hi = np.where(open_ & ~hit, 2 * hi, hi)
        ok_ref = found & (g0 <= 0)
        hi = np.where(ok_ref, hi, 1.0)
        lo = np.where(ok_ref, lo, 0.0)
        k_ref = (lo + hi) / 2
        for _ in range(24):
            a, b = h + k_ref[:, None] * d, h - k_ref[:, None] * d
            g = FL.energy(a, m) + FL.energy(b, m) - etot
            gp = np.einsum("ij,ij->i", d, FL.velocity(a, m) - FL.velocity(b, m))
            pos = g > 0
            hi = np.where(pos, k_ref, hi)
            lo = np.where(pos, lo, k_ref)
            newton = k_ref - g / np.where(np.abs(gp) > 1e-300, gp, 1e-300)
            k_next = np.where((newton >= lo) & (newton <= hi), newton, (lo + hi) / 2)
            if ((np.abs(g) < 1e-14) | (hi - lo < 1e-13))[ok_ref].all():
                break
            k_ref = k_next
        a, b = h + k_ref[:, None] * d, h - k_ref[:, None] * d
        g = FL.energy(a, m) + FL.energy(b, m) - etot
        gp = np.einsum("ij,ij->i", d, FL.velocity(a, m) - FL.velocity(b, m))
        ok_ref &= np.abs(g) < 1e-13
        w_ref = np.where(ok_ref, k_ref * k_ref / np.maximum(np.abs(gp), 1e-300), 0.0)

        k_got, w_got, ok_got = FL._shell_k(h, d, etot, m)
        assert (ok_got == ok_ref).all()
        assert np.abs(k_got[ok_ref] - k_ref[ok_ref]).max() < 1e-13
        assert (np.abs(w_got[ok_ref] - w_ref[ok_ref]) < 1e-12 * np.maximum(w_ref[ok_ref], 1.0)).all()


def test_places_and_sparse_pairs_match_reference_bcc_and_all_pairs() -> None:
    """Guard: exact BCC place quantization and sparse bincount pair finder produce identical places and pair sets."""
    rng = np.random.default_rng(41)
    box = (8, 8, 8)
    for n_walkers in (64, 800):
        x = rng.random((n_walkers, 3)) * np.array(box, dtype=float)
        if n_walkers == 64:
            x[:6] = [[1.0, 1.0, 1.0], [3.0, 1.0, 1.0], [0.5, 0.5, 0.5], [0.5, 1.0, 0.0], [7.999, 0.0, 0.0], [0.0, 0.0, 0.0]]
        q = np.zeros((n_walkers, 3))
        gas = FL.Gas(box, x, q, 0.0, np.random.default_rng(7))
        # Reference places()
        ev = 2 * np.round(gas.x / 2)
        od = 2 * np.floor(gas.x / 2) + 1
        use_odd = ((gas.x - od) ** 2).sum(axis=1) < ((gas.x - ev) ** 2).sum(axis=1)
        p = np.where(use_odd[:, None], od, ev).astype(np.int64) % gas.box
        codes_ref = (p[:, 0] * gas.box[1] + p[:, 1]) * gas.box[2] + p[:, 2]
        assert (gas.places() == codes_ref).all()
        # Reference unordered pair set
        by_place: dict[int, list[int]] = {}
        for idx, c in enumerate(codes_ref.tolist()):
            by_place.setdefault(c, []).append(idx)
        expected_pairs = {(min(a, b), max(a, b)) for ws in by_place.values() for i, a in enumerate(ws) for b in ws[i + 1:]}
        got = gas._pairs()
        got_pairs = {(min(int(a), int(b)), max(int(a), int(b))) for a, b in got}
        assert len(got) == len(expected_pairs)
        assert got_pairs == expected_pairs


def test_symmetry_reduced_quadrature_sums_match_full_zone() -> None:
    """Guard: D_4h / octant symmetry reduction on _sums agrees with the full 737,280-point quadrature to < 1e-13."""
    q, w = FL._quadrature()
    for m in (0.0, 0.1):
        E = FL.energy(q, m)
        v = FL.velocity(q, m)
        for b in ((0.0, 0.0, 0.0), (1.2, -0.7, 0.4)):
            beta = 1.0 / T_LOW
            f = w * np.exp(-beta * E + q @ np.asarray(b))
            Z_ref = float(f.sum())
            E1_ref = float(f @ E)
            E2_ref = float(f @ (E * E))
            q_ref = f @ q
            vq_ref = np.einsum("n,ni,nj->ij", f, v, q)
            Ev_ref = (f * E) @ v
            got = FL._sums(beta, b, m)
            assert abs(got.Z - Z_ref) < 1e-13 * max(abs(Z_ref), 1.0)
            assert abs(got.E1 - E1_ref) < 1e-13 * max(abs(E1_ref), 1.0)
            assert abs(got.E2 - E2_ref) < 1e-13 * max(abs(E2_ref), 1.0)
            assert np.abs(got.q - q_ref).max() < 1e-13 * max(np.abs(q_ref).max(), 1.0)
            assert np.abs(got.vq - vq_ref).max() < 1e-13 * max(np.abs(vq_ref).max(), 1.0)
            assert np.abs(got.Ev - Ev_ref).max() < 1e-13 * max(np.abs(Ev_ref).max(), 1.0)


# ------------------------------------------------------------------------------------------------- the gases (cached)
@lru_cache(maxsize=1)
def relaxation() -> FL.Relaxation:
    """A homogeneous gas from two beams (+-x, |q| = 3 T_GAS): the H-theorem's run."""
    return FL.relax_from_beams(box=(64, 64, 64), n=N_GAS, q0=3 * T_GAS, m=0.0, steps=1600, every=50, seed=2739)


@lru_cache(maxsize=1)
def waves() -> FL.Waves:
    """A gas at T_GAS with u_y = U (sin k1 x + sin k2 x) and u_x = U sin k1 x, k1 = 2 pi / L_x, k2 = 2 k1."""
    return FL.velocity_waves(box=(3840, 16, 8), n=N_GAS, T=T_GAS, m=0.0, U=0.1, steps=8000, seed=27392)


# ------------------------------------------------------------------------------------------------- 1. continuity, momentum
def test_continuity_and_the_three_momenta_are_kept_in_the_far_view() -> None:
    """LL secs. 1, 7: in the gas with meetings the count, the three components of the momentum and the energy are kept
    exactly in total, and the density's long wave obeys d n_k/dt = -i k j_k (to O(k v)).
    Pure numerics (62.0 s cold): 3D lattice walker fluid conservation-law time evolution."""
    w = waves()
    assert w.meetings > 1000 and w.scatterings > 100
    assert np.abs(w.total_momentum - w.total_momentum[0]).max() < 1e-8
    assert np.abs(w.total_energy - w.total_energy[0]).max() < 1e-7
    assert w.count_kept
    assert w.continuity_defect < 1e-2, w.continuity_defect


# ------------------------------------------------------------------------------------------------- 2. Pascal
def test_pascals_law_at_rest() -> None:
    """LL sec. 2: at rest the stress is one pressure, Pi = p 1: in the Juttner gas on the net (sums over the zone)
    isotropic to 1e-6 (the zone's quadrature is good to about 5e-8 where the boundary weighs in), and in the simulated
    gas, relaxed from two beams along x, isotropic within three standard errors.
    Pure numerics (10.7 s cold): 3D lattice walker fluid equilibration from two counter-propagating beams."""
    for m in (0.0, 0.1):
        pi = FL.stress_at_rest(T_LOW, m)
        assert np.abs(pi - pi[0, 0] * np.eye(3)).max() < 1e-6 * T_LOW, pi
    r = relaxation()
    start, end = r.stress[0], r.stress[-1]
    assert start[0, 0] > 2 * start[1, 1]                               # the beams' stress is not isotropic
    d = np.diag(end)
    assert np.abs(d - d.mean()).max() < 3 * r.stress_error, (d, r.stress_error)
    assert np.abs(end - np.diag(d)).max() < 3 * r.stress_error


@expected_failure("the momentum flux is n T (1 - 1.3e-4) at T = 0.1: the zone's boundary term, where E >= pi/2, "
                  "weighs e^(-pi/2T) against Z ~ T^3 (run 2739's prediction 'exact up to e^(-pi/T)' failed); "
                  "it is 1e-10 at T = 0.05")
def test_the_momentum_flux_is_the_ideal_gases_pressure_n_t() -> None:
    """The ideal gas's p = n T (thermodynamic, exact on the net for Boltzmann's count) is the mechanical pressure, the
    momentum flux <v_x q_x>, to 1e-9 at T = 0.1."""
    for m in (0.0, 0.1):
        pi = FL.stress_at_rest(T_LOW, m)
        assert abs(pi[0, 0] / T_LOW - 1) < 1e-9, pi[0, 0] / T_LOW


# ------------------------------------------------------------------------------------------------- 3. Euler
def euler_defect(T0: float, u: float) -> float:
    return FL.perfect_fluid_defect(T0, np.array([u, 0.0, 0.0]), 0.0)


@expected_failure("at T0 = 0.1 the net's T^(mu nu) misses the perfect fluid's by 3.0 per cent of w gamma^2 "
                  "(the thermal tail reaches |q| ~ 1, where E falls below |q|); run 2739 predicted 0.3 per cent")
def test_eulers_closure_in_a_flowing_gas() -> None:
    """LL secs. 7, 133: the boosted Juttner gas on the net, exp(-gamma (E - u.q) / T0), has T^(mu nu) = w gamma^2 u u
    - p g with the rest frame's w and p: within 1 per cent at T0 = 0.1, u = 0.3, along an axis and along a diagonal;
    the defect falling as T0^2 (the far view)."""
    d1, d2 = euler_defect(T_LOW, 0.3), euler_defect(T_LOW / 2, 0.3)
    assert d2 < 0.35 * d1, (d1, d2)
    dd = FL.perfect_fluid_defect(T_LOW, 0.3 * np.array([1.0, 1, 1]) / math.sqrt(3), 0.0)
    assert dd < 1e-2, dd
    assert d1 < 1e-2, d1


@expected_failure("the defect falls (u = 0.3: 3.0, 0.45, 0.07 per cent at T0 = 0.1, 0.05, 0.025; u = 0.6: 42, 2.8, "
                  "0.54 per cent), but at u = 0.6 it is 2.8 per cent at T0 = 0.05: the boosted gas's tail along the flow "
                  "(an effective temperature T0 sqrt((1 + u)/(1 - u))) reaches the net's own scale")
def test_eulers_closure_in_the_far_view() -> None:
    """LL secs. 7, 133, as the far view's limit (written after run 2739's results): the defect falls at least as
    T0^2 from T0 = 0.1 to 0.05 to 0.025 and is below 1 per cent at 0.05, at u = 0.3 and u = 0.6."""
    for u in (0.3, 0.6):
        d = [euler_defect(t, u) for t in (T_LOW, T_LOW / 2, T_LOW / 4)]
        assert d[1] < 0.3 * d[0] and d[2] < 0.3 * d[1], (u, d)
        assert d[1] < 1e-2, (u, d)


# ------------------------------------------------------------------------------------------------- 4. sound
def synge_sound_speed(T: float, m: float) -> float:
    """The target: the relativistic Boltzmann gas's c_s (Cercignani and Kremer 2002, sec. 3.1)."""
    if m == 0.0:
        return 1 / math.sqrt(3)
    def e(t: float) -> float:
        z = m / t
        return t * (3 + z * special.kn(1, z) / special.kn(2, z))
    h = 1e-5 * T
    cv = (e(T + h) - e(T - h)) / (2 * h)
    return math.sqrt((cv + 1) * T / (cv * (e(T) + T)))


@expected_failure("c_s sqrt3 = 0.9865 at T = 0.1 (0.9974 at 0.05): the lattice's thermal tail; run 2739 predicted "
                  "half a per cent")
def test_sound_of_massless_walkers_is_c_over_sqrt3() -> None:
    """LL sec. 134: the radiation fluid's c_s = c/sqrt3 (c = 1, the walk's long-wave speed), from the net's own
    Juttner gas, c_s^2 = (dp/d eps) at fixed s/n, within half a per cent at T = 0.1."""
    cs = FL.sound_speed(T_LOW, 0.0)
    assert abs(cs * math.sqrt(3) - 1) < 5e-3, cs


@expected_failure("at T = 0.1 the net's c_s is 1.5 per cent (m = 0.1) and 1.7 per cent (m = 0.2) below the "
                  "relativistic Boltzmann gas's; run 2739 predicted within 1 per cent")
def test_sound_of_massive_walkers_is_the_relativistic_gases() -> None:
    """Juttner, Synge: c_s(m, T) of the relativistic Boltzmann gas, within 1 per cent at m/T = 1 and 2 (T = 0.1)."""
    for m in (0.1, 0.2):
        cs, want = FL.sound_speed(T_LOW, m), synge_sound_speed(T_LOW, m)
        assert abs(cs / want - 1) < 1e-2, (m, cs, want)
    assert FL.sound_speed(T_LOW, 0.2) < FL.sound_speed(T_LOW, 0.1) < FL.sound_speed(T_LOW, 0.0)


def test_sound_in_the_far_view() -> None:
    """LL secs. 64, 134 and Juttner's gas as the far view's limit (written after run 2739's results): from T = 0.1 to
    0.05 to 0.025 the miss of c/sqrt3 (massless) and of the relativistic gas's c_s at m/T = 1 and 2 falls at least as
    T^2, and is below half a per cent at T = 0.05."""
    for z in (0.0, 1.0, 2.0):
        miss = [abs(FL.sound_speed(t, z * t) / synge_sound_speed(t, z * t) - 1) for t in (T_LOW, T_LOW / 2, T_LOW / 4)]
        assert miss[1] < 0.3 * miss[0] and miss[2] < 0.3 * miss[1], (z, miss)
        assert miss[1] < 5e-3, (z, miss)


def test_a_velocity_wave_travels_at_the_gases_sound_speed() -> None:
    """LL sec. 64: the longitudinal momentum's long wave in the simulated gas oscillates as cos(c_s k t) e^(-Gamma t),
    c_s the gas's own (dp/d eps at fixed s/n), within 3 per cent."""
    w = waves()
    cs = FL.sound_speed(w.T, 0.0)
    # tolerance: 3e-2 (3%), run 2739 pre-run prediction for finite-amplitude (U=0.1), finite-Knudsen (k1 l ~ 0.1) and ~1.2-cycle wave-fit uncertainty (actual diff ~0.9%)
    assert abs(w.sound_speed / cs - 1) < 3e-2, (w.sound_speed, cs)


# ------------------------------------------------------------------------------------------------- 5. H-theorem, Juttner
def test_the_h_theorem() -> None:
    """Boltzmann 1872, Pauli 1928: from two beams the coarse-grained H = sum N_b ln(N_b / G_b) a walker never rises
    (beyond three times its noise) and falls to the value of a Juttner sample of the same size."""
    r = relaxation()
    h = r.H
    assert h[0] > h[-1] + 1.0, (h[0], h[-1])
    rises = np.diff(h)
    assert rises.max() < 3 * r.H_noise, (rises.max(), r.H_noise)
    assert abs(h[-1] - r.H_juttner) < 3 * r.H_noise, (h[-1], r.H_juttner, r.H_noise)


def test_the_gas_relaxes_to_juttner() -> None:
    """Juttner 1911: the walkers' energies end in f ~ exp(-E/T) on the net (a two-sample Kolmogorov-Smirnov test against
    a Juttner sample at the gas's temperature, p > 0.01), their directions isotropic."""
    r = relaxation()
    p = stats.ks_2samp(r.final_energies, r.juttner_energies).pvalue
    assert p > 0.01, p


# ------------------------------------------------------------------------------------------------- 6. viscosity, KSS
@expected_failure("nu = 62.6 at k1 and 40.9 at 2 k1 (k l = 0.2 and 0.4, l the mean free path, about 120): the waves "
                  "the box holds are not long enough for one nu; run 2739 predicted one nu within 15 per cent")
def test_a_shear_wave_decays_with_one_viscosity() -> None:
    """LL sec. 15: the transverse momentum's long waves decay as exp(-nu k^2 t), one nu at k1 and 2 k1 within 15 per
    cent.
    Pure numerics (63.4 s cold): 3D lattice walker fluid shear-wave relaxation simulation across two wavevectors."""
    w = waves()
    n1, n2 = w.nu
    assert n1 > 0 and n2 > 0
    assert abs(n2 / n1 - 1) < 0.15, (n1, n2)


def test_eta_over_s_is_at_least_one_over_four_pi() -> None:
    """KSS 2005: eta/s >= 1/(4 pi) (hbar = k_B = 1), eta = nu (eps + p) from the shear wave, s Boltzmann's count over
    the net's quasi-momenta and the 248 internal states."""
    w = waves()
    eta_s = FL.eta_over_s(w.nu[0], w.n, w.T, 0.0)
    assert eta_s >= 1 / (2 * TURN), eta_s


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
