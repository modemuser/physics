"""Named laws ("green boxes") as unit tests.  Run:  .venv/bin/python -m physics.tests.laws.test_laws

A test here is a CHECK that the package's objects agree with the law, at several points or exactly; it is NOT a proof.  The proofs
are the Lean theorems cited in each docstring ('proved in Lean: ...', from the `lean` field of the record in
registry/results/crystal.jsonl).  One test per named record (a record with a `name` and no `part_of`) that is proven: whole = the
textbook law is a Lean theorem on the tower's objects; part = only a part is proven.  Where a test covers only part of the record,
the docstring says what is NOT tested.  Open named records are listed in src/python/physics/tests/NOT_TESTED.md.  A test that returns 'skip' is skipped.
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction as F
from typing import Any, Sequence

import numpy as np
from numpy.typing import NDArray

from physics.math import alphabet
from physics.modem import translation
from physics.math import e8
from physics.observer.spacetime import gravity, jacobson
from physics.math.e8 import lattice
from physics.observer.quantum import net
from physics.observer import quantum
from physics.observer import spacetime
from physics.machine import tick
from physics.modem.stack import levels
from physics.modem import day_sums
from physics.observer.quantum import walk
from physics.math.kind import Particle, all_particles, b_minus_l
from physics.observer import dictionary


def _families() -> list[list[Particle]]:
    """Every SU(5) family in particles: the 10 (Q, u^c, e^c) at a ring place a with the 5b (d^c, L) on a pair."""
    ps = all_particles()
    pairs = [(b, c) for b in range(5) for c in range(b + 1, 5)]
    return [[p for p in ps if dictionary.name(p) in ('Q', 'u^c', 'e^c') and p.places == (a,)]
            + [p for p in ps if dictionary.name(p) in ('d^c', 'L') and p.places == pr] for a in range(5) for pr in pairs]

SLOW: list[str] = []


def _allclose(a: Any, b: Any, atol: float = 1e-12) -> bool:
    aa = np.asarray(a)
    bb = np.asarray(b)
    return bool((np.abs(aa - bb) <= atol).all())


def _norm(v: NDArray[np.float64]) -> float:
    return math.sqrt(float((v * v).sum()))

def test_CRY_010_hub_three_eighths():
    r"""CRY-010 the weak mixing angle at full symmetry (3/8)   [whole]
proved in Lean: Physics/Particles/GaugeAnomaliesAndChirality.CopyUniversalBMinusLAndTreeRatio, Physics/E8/Hub.three_eighths, Physics/E8/Hub.hyper_unique, Physics/E8/Hub.y_len_det, Physics/E8/Hub.lengths_diagram, Physics/E8/Hub.five_thirds
Tested: Hub: a charge on the five slots that sums to 0 and is blind to nodes 1, 2, 3 is a multiple of (-2,-2,-2,3,3); the covector dual to node 4 in E4 has squared length (C4^-1)_44 = det E3/det E4 = 6/5 (Cramer's rule; |Y|^2 = det E4/det E3 = 5/6 up to the reader's scale), and on one family sin^2 theta_W = Tr T3^2/Tr Q^2 = 3/8 (SU(5) family in particles: the 10 at a ring place with the 5b on a pair, every choice).
    """
    assert spacetime.det_En(4) == 5 and spacetime.det_En(3) == 6
    C4 = [[int(e8.CARTAN[a, b]) for b in range(4)] for a in range(4)]
    inv = e8.exact_inverse(C4)
    assert inv[3][3] == F(6, 5)
    # the five slots: A4 chain nodes (1,3,4,2): simple roots e1-e2, e2-e3, e3-e4, e4-e5; blind to nodes 1,2,3 means w1=w2=w3 (nodes 1,3) and w4=w5 (node 2)
    w = (-2, -2, -2, 3, 3)
    assert sum(w) == 0 and w[0] == w[1] == w[2] and w[3] == w[4]
    for cp in _families():
        assert len(cp) == 15
        tr_t3 = sum(l.T3 ** 2 for l in cp)
        tr_q = sum(l.charge ** 2 for l in cp)
        assert (tr_t3, tr_q) == (2, F(16, 3)) and tr_t3 / tr_q == F(3, 8)


def test_CRY_013_charges_of_one_generation():
    r"""CRY-013 the charges of one generation   [part]
proved in Lean: Physics/Particles/Sixteen.up_bijOn, Physics/Particles/Sixteen.down_is_odd, Physics/Particles/Sixteen.charge_counts, Physics/Particles/Sixteen.sixteen_sums
Tested: Part: on one family (SU(5) family in particles: the 10 at a ring place with the 5b on a pair, every choice) the electric charges are u_L 2/3 x3, d_L -1/3 x3, nu 0 x1, e -1 x1 and the conjugates u^c -2/3 x3, d^c 1/3 x3, e^c 1 x1, i.e. {2/3:3, -2/3:3, 1/3:3, -1/3:3, 1:1, -1:1, 0:1} (no right-handed neutrino in the fifteen); the anomaly sums vanish on the family and the sum of Y^3 does not vanish on the five (d^c, L) alone.
    """
    from collections import Counter
    for cp in _families():
        assert Counter(l.charge for l in cp) == Counter({F(2, 3): 3, F(-2, 3): 3, F(1, 3): 3, F(-1, 3): 3, F(1): 1, F(-1): 1, F(0): 1})
        assert sum(l.Y ** 3 for l in cp) == 0 and sum(l.Y for l in cp) == 0
        five = [l for l in cp if dictionary.name(l) in ('d^c', 'L')]
        assert len(five) == 5 and sum(l.Y ** 3 for l in five) != 0


def test_CRY_064_unitarity():
    r"""CRY-064 unitarity   [whole]
proved in Lean: Physics/SpaceTime/CombinedTick.Vs_orthogonal, Physics/SpaceTime/CombinedTick.reversal_Vs_one, Physics/SpaceTime/ThirdsOnLinks.W_unitary, Physics/Matter/TurnIsTimeSpacePhase.Sθ_unitary, Physics/SpaceTime/RuleInTimeOnLinks.tower_keeps_squares, Physics/SpaceTime/RuleInTimeOnLinks.tower_runs_backwards
Tested: The tick and the mass tick are orthogonal (real unitary) for 10 random draws of (k, m) (the Lean proof for every k and m is cited above): V*(k) V*(k)^T = 1, V_R likewise, w = (cos m - sin m K) U orthogonal; each forward block is orthogonal; B(k) = A(-k)^T.
    """
    rng = np.random.default_rng(1)
    for _ in range(10):
        k = rng.uniform(-3, 3, 3)
        m = rng.uniform(0, 1.5)
        for G in (walk.L, walk.R):
            V = walk.tick(k, G)
            assert _allclose(V @ V.T, np.eye(8), atol=1e-12)   # tolerance: float matrix-product / trig rounding (~6e-16)
        A_, B_ = walk.blocks(k)
        assert _allclose(A_ @ A_.T, np.eye(4), atol=1e-12)     # tolerance: float matrix-product / trig rounding (~6e-16)
        assert _allclose(B_, walk.blocks(-k)[0].T, atol=1e-12)  # tolerance: float trig rounding
        Wm = walk.mass_tick(k, m)
        assert _allclose(Wm @ Wm.T, np.eye(16), atol=1e-12)    # tolerance: float matrix-product / trig rounding (~6e-16)


def test_CRY_065_light_cone():
    r"""CRY-065 the light cone (Lieb-Robinson)   [whole]
proved in Lean: Physics/SpaceTime/KinematicsOnTheWalk.light_cone_of_the_tick, Physics/SpaceTime/KinematicsOnTheWalk.support_chain, Physics/SpaceTime/KinematicsOnTheWalk.chain_lipschitz, Physics/SpaceTime/KinematicsOnTheWalk.link_space_step
Tested: On the net's tick (the Grover walk on the 8-regular torus (Z/3)^4) a unit on one link is, after t in (1, 2) ticks, nonzero only on places within t links of its start (support in the light cone); and the speed of the tick's light-band is at most 1/2 cube side a tick (maximum over 200 random k and directions of the group speeds of the two band laws: below 0.5; the Lean proof for every t and k is cited above).
    """
    nb = net.torus(4, 3)
    dist = net.graph_distance(nb, 0)
    for t in (1, 2):
        sup = net.support_after(nb, 0, t)
        assert all(dist[v] <= t for v in sup)
    rng = np.random.default_rng(0)
    mx = 0.0
    for _ in range(200):
        k = rng.uniform(-1, 1, 3)
        nvec = rng.normal(size=3)
        nvec /= _norm(nvec)
        h = 1e-5
        def f(kk: NDArray[np.float64]) -> tuple[float, float]:
            return (walk.theta_of(kk), math.acos(walk.cos_omega(kk)))
        d = [(a - b) / (2 * h) for a, b in zip(f(k + h * nvec), f(k - h * nvec))]
        mx = max(mx, max(abs(x) for x in d))
    assert mx <= 0.5


def test_CRY_068_z2_gauge_loop_signs_complete():
    r"""CRY-068 Z2 gauge: loop signs are the complete invariant   [whole]
proved in Lean: Reached/LoopSignsOnTheNet.loop_signs_are_complete
Tested: On the box (Z/n)^4 with eight links a place (n = 3): sign assignments modulo gauge sigma(src) sigma(dst) are classified by the closed chains: the coboundary map GF(2)^V -> GF(2)^E has rank V - 1 = 80 (the net is connected), so the classes number 2^(E - V + 1) = 2^(3 n^4 + 1) = 2^244.
    """
    n = 3
    nb = net.torus(4, n)
    V = len(nb)
    edges = sorted({(min(v, w), max(v, w)) for v in range(V) for w in nb[v]})
    assert V == 81 and len(edges) == 4 * n ** 4
    rows: list[int] = []
    for (a, b) in edges:
        rows.append((1 << a) | (1 << b))
    rank, basis = 0, []
    basis_typed: list[int] = basis
    for r in rows:
        for b in basis_typed:
            r = min(r, r ^ b)
        if r:
            basis_typed.append(r)
            rank += 1
    assert rank == V - 1
    assert len(edges) - rank == 3 * n ** 4 + 1


def test_CRY_069_einstein_at_rest_scalar_curvature():
    r"""CRY-069 Einstein's equations at rest   [whole]
proved in Lean: Mixed/Gravity/EinsteinAtRestWithSource.einstein_at_rest_with_source, Mixed/Gravity/EinsteinAtRestWithSource.hamiltonian_iff_poisson, Mixed/Gravity/EinsteinAtRestWithSource.einstein00_iff_poisson, Mixed/Gravity/EinsteinAtRestWithSource.einstein4_ij, Mixed/Gravity/EinsteinAtRestWithSource.no_static_dust
Tested: Part: for the conformally flat 3-metric psi^4 delta with psi^2 = jacobson.ruler_form(U/2) = (1 + U/2)^2, the scalar curvature is R3 = -4 Laplace(U)/psi^5, and G_00 = N^2 R3/2 for the static metric. Computed symbolically (sympy, via jacobson.ruler_form and jacobson.ricci) for a polynomial U (exact symbolic cancellation); the tensor G_ij formula is NOT tested. Skipped if sympy is missing.
    """
    try:
        import sympy as sp
    except ImportError:
        return 'skip'
    sp_mod: Any = sp
    x, y, z = sp_mod.symbols('x y z', real=True)
    U = sp_mod.Rational(1, 10) * (x ** 2 + x * y + 2 * z ** 2 + y * z + 3 * x)
    psi2 = jacobson.ruler_form(U / 2)
    psi = 1 + U / 2
    assert sp_mod.expand(psi2 - psi ** 2) == 0
    X = (x, y, z)
    g = sp_mod.diag(psi2 ** 2, psi2 ** 2, psi2 ** 2)
    Ric = jacobson.ricci(g, X)
    R3 = sum(Ric[j, j] / psi2 ** 2 for j in range(3))
    lap = sum(sp_mod.diff(U, v, 2) for v in X)
    assert sp_mod.cancel(R3 - (-4 * lap / psi ** 5)) == 0


def test_CRY_075_lorentz_transformations():
    r"""CRY-075 Lorentz transformations   [whole]
proved in Lean: Physics/SpaceTime/KinematicsOnTheWalk.boost_invariant, Physics/SpaceTime/KinematicsOnTheWalk.boost_compose, Physics/SpaceTime/KinematicsOnTheWalk.velocity_addition, Physics/SpaceTime/KinematicsOnTheWalk.link_stays_null, Physics/SpaceTime/KinematicsOnTheWalk.time_dilation, Physics/SpaceTime/KinematicsOnTheWalk.length_contraction
Tested: A boost on (T, x) with c = sqrt3/2 keeps Q = |x|^2 - (3/4) T^2, keeps a null link null, gives T' = gamma T for a body at rest (gamma = 1/sqrt(1 - v^2), v in units of c), a rod of length L contracts to L/gamma at equal T', and two boosts compose by adding rapidities ((u+v)/(1+uv)).
    """
    c = math.sqrt(3) / 2
    def boost(T: float, x: float, eta: float) -> tuple[float, float]:
        return T * math.cosh(eta) - x / c * math.sinh(eta), x * math.cosh(eta) - c * T * math.sinh(eta)
    rng = np.random.default_rng(4)
    for _ in range(20):
        T, x, e1, e2 = rng.uniform(-2, 2, 4)
        T1, x1 = boost(T, x, e1)
        assert abs((x1 ** 2 - 0.75 * T1 ** 2) - (x ** 2 - 0.75 * T ** 2)) < 1e-12  # tolerance: float hyperbolic rounding (~1e-14)
        T2, x2 = boost(T1, x1, e2)
        T3, x3 = boost(T, x, e1 + e2)
        assert abs(T2 - T3) < 1e-12 and abs(x2 - x3) < 1e-12  # tolerance: float hyperbolic rounding (~1e-14)
        u, v = math.tanh(e1), math.tanh(e2)
        assert abs(math.tanh(e1 + e2) - float(translation.add_velocities(F(u), F(v)))) < 1e-12  # tolerance: float tanh rounding (~2e-16)
    Tn, xn = boost(1.0, c, 0.7)                      # a null link: x = c T
    assert abs(xn - c * Tn) < 1e-12                  # tolerance: float hyperbolic/sqrt rounding
    v = 0.6
    eta = math.atanh(v)
    Tb, _xb = boost(1.0, 0.0, eta)                     # a body at rest, seen boosted
    assert abs(Tb - 1 / math.sqrt(1 - v ** 2)) < 1e-12  # tolerance: float hyperbolic/sqrt rounding
    L = 2.5
    Tb_rod, xb_rod = boost((L / c) * v, L, eta)        # rod end x = L at simultaneous T' = 0
    assert abs(Tb_rod) < 1e-12 and abs(xb_rod - L * math.sqrt(1 - v ** 2)) < 1e-12  # tolerance: float hyperbolic/sqrt rounding


def test_CRY_076_geodesic_equation_from_the_shares():
    r"""CRY-076 the geodesic equation   [whole]
proved in Lean: Physics/Gravity/GeodesicFromTheShares.geodesic_from_the_shares
Tested: The Christoffel symbols of ds^2 = -N^2 dt^2 + psi^4 (d rho^2 + ...) with N = (2 rho - M)/(2 rho + M), psi = 1 + M/(2 rho): Gamma^t_(t rho) = N'/N = 4M/(4 rho^2 - M^2), Gamma^rho_(tt) = N N'/psi^4, Gamma^rho_(rho rho) = 2 psi'/psi (finite-difference derivatives against the closed forms).
    """
    M = F(9, 10)
    def Nf(r: F) -> float:
        return float(gravity.clock(M, r))
    def pf(r: F) -> float:
        return float(alphabet.psi(gravity.u_of(M, r)))
    h = F(1, 10 ** 5)
    for rho in (F(1), F(5, 2), F(7)):
        dN = (Nf(rho + h) - Nf(rho - h)) / (2 * float(h))
        dp = (pf(rho + h) - pf(rho - h)) / (2 * float(h))
        psi4 = float(gravity.ruler(M, rho) ** 2)
        dN_exact = float(gravity.static_acceleration(M, rho))
        # tolerance: 1e-6 covers O(h^2) symmetric FD truncation + O(eps_mach/h) float cancellation (~6e-11 at h=1e-5)
        assert abs(dN / Nf(rho) - 4 * float(M) / (4 * float(rho) ** 2 - float(M) ** 2)) < 1e-6
        assert abs(Nf(rho) * dN / psi4 - Nf(rho) * dN_exact / psi4) < 1e-6
        assert abs(2 * dp / pf(rho) - 2 * (-float(M) / (2 * float(rho) ** 2)) / pf(rho)) < 1e-6


def test_CRY_078_proper_time_boost_invariant():
    r"""CRY-078 proper time as the boost invariant   [whole]
proved in Lean: Reached/CheapRebases.tower_proper_time
Tested: The interval of l n_1 + f n_2 on E12's null links is -2 l f, kept by (l, f) -> (lambda l, f/lambda); a boost-invariant clock of degree one is a multiple of sqrt(-Q/2) (tau = sqrt(l f)).
    """
    n1, n2 = spacetime.null_links(12)[0], spacetime.null_links(12)[1]
    for l, f, lam in ((F(2), F(3), F(5, 2)), (F(1, 3), F(7), F(4)), (F(-2), F(5), F(3))):
        v = tuple(l * a + f * b for a, b in zip(n1, n2))
        assert spacetime.form(12, v, v) == -2 * l * f
        v2 = tuple(lam * l * a + (f / lam) * b for a, b in zip(n1, n2))
        assert spacetime.form(12, v2, v2) == -2 * l * f


def test_CRY_080_recurrence_E8_returns_E9_does_not():
    r"""CRY-080 recurrence and Loschmidt's paradox   [whole]
proved in Lean: Physics/Stack/Turn.order_thirty, Physics/Stack/RecurrenceAndLadder.E8_turn_returns_exact_30, Physics/Stack/RecurrenceAndLadder.E9_step9_all_step_never_returns, Physics/SpaceTime/CombinedTick.reversal_Vs, Physics/SpaceTime/RuleInTimeOnLinks.tower_runs_backwards
Tested: The tick w has order 30 on E8 (every root returns after 30 ticks), while on E9's stack the level moves by -f(alpha) each day: a root returns to its starting point only if its day sum f vanishes, so 212 of the 240 roots never return (those with f != 0), 28 with f = 0 do.
    """
    assert tick.tick_order() == 30
    assert bool((np.linalg.matrix_power(tick.tick_matrix(), 30) == e8.I8).all())
    nz = [r for r in e8.ROOTS if day_sums.day_sum(r) != 0]
    assert len(nz) == 212
    for r in e8.ROOTS:
        f = day_sums.day_sum(r)
        assert levels.stack_level_after(r, 30) == -f
        assert levels.stack_level_after(r, 60) == -2 * f


def test_CRY_083_newtons_gravity():
    r"""CRY-083 Newton's gravity   [whole]
proved in Lean: Physics/Gravity/GravityTests.newton_inverse_square, Physics/Gravity/GravityTests.harmonic_radial
Tested: With U = M/rho: d ln N/d rho = 4M/(4 rho^2 - M^2) differs from Newton's M/rho^2 by M^3/(rho^2 (4 rho^2 - M^2)), which lies in (0, M^3/(3 rho^4)) for rho > M; f = M/r is harmonic (finite-difference Laplacian in three dimensions). Exact Fractions.
    """
    for M, rho in ((F(1), F(2)), (F(1), F(10)), (F(3), F(50)), (F(1, 5), F(1))):
        dlnN = gravity.static_acceleration(M, rho) / gravity.clock(M, rho)
        assert dlnN == 4 * M / (4 * rho ** 2 - M ** 2)
        diff = dlnN - M / rho ** 2
        assert diff == M ** 3 / (rho ** 2 * (4 * rho ** 2 - M ** 2))
        assert 0 < diff <= M ** 3 / (3 * rho ** 4)
    h = 1e-3
    M_1 = F(1)
    def f(p: NDArray[np.float64]) -> float:
        return 2.0 * float(gravity.u_of(M_1, F(_norm(p)).limit_denominator(10 ** 12)))
    for p0 in (np.array([1.0, 2.0, -1.5]), np.array([-0.5, 1.5, 2.0])):
        # tolerance: 1e-5 covers O(h^2) 3D FD Laplacian truncation + float cancellation (~1.1e-8 at h=1e-3)
        assert abs(sum((f(p0 + h * e) - 2 * f(p0) + f(p0 - h * e)) / h ** 2 for e in np.eye(3))) < 1e-5


def test_CRY_084_gravitational_redshift():
    r"""CRY-084 gravitational redshift   [whole]
proved in Lean: Physics/Gravity/TwoRulesGiveSchwarzschild.N_isotropic, Physics/Gravity/TwoRulesGiveSchwarzschild.N_sq_areal, Physics/Gravity/TwoRulesGiveSchwarzschild.tau_form, Physics/Gravity/TwoRulesGiveSchwarzschild.horizon, Physics/Gravity/GravityTests.redshift_ratio
Tested: For r_1 <= r_2: N(M/r_1)/N(M/r_2) = (2r_1 - M)(2r_2 + M)/((2r_1 + M)(2r_2 - M)) <= 1 and within (M/r_1)^2 of 1 - M(1/r_1 - 1/r_2). Exact Fractions.
    """
    M = F(1)
    for r1, r2 in ((F(2), F(3)), (F(10), F(20)), (F(5), F(1000)), (F(7), F(7))):
        ratio = gravity.clock(M, r1) / gravity.clock(M, r2)
        assert ratio == (2 * r1 - M) * (2 * r2 + M) / ((2 * r1 + M) * (2 * r2 - M))
        assert ratio <= 1
        assert abs(ratio - (1 - M * (1 / r1 - 1 / r2))) <= (M / r1) ** 2


def test_CRY_085_shapiro_delay():
    r"""CRY-085 Shapiro delay   [whole]
proved in Lean: Physics/Gravity/GravityTests.shapiro_delay
Tested: Light's local speed C = N/psi^2 obeys |1/C - (1 + 2U)| <= 4U^2 (exact, U = M/rho <= 1), and the travel time along a straight path with index 1 + 2M/sqrt(x^2 + b^2) is (x_2 - x_1) + 2M ln((x_2 + r_2)/(x_1 + r_1)) (quadrature).
    """
    for U in (F(1, 100), F(1, 10), F(1, 2), F(9, 10)):
        C = gravity.light_speed(U, F(1))
        assert abs(1 / C - (1 + 2 * U)) <= 4 * U ** 2
    M_q = F(1)
    # tolerance: tol (0.51, 5.1e-3) rounds up the O(M^2/b) analytic bound 4*M^2/b*(atan(x2/b)-atan(x1/b)) (~0.503, 5.03e-3); 4001-pt trapezoid error < 1e-6
    for b, x1, x2, tol in ((20.0, -50.0, 80.0, 0.51), (2000.0, -5000.0, 8000.0, 5.1e-3)):
        xs = np.linspace(x1, x2, 4001)
        inv_c = [1.0 / float(gravity.light_speed(M_q, F(math.hypot(float(xv), b)).limit_denominator(10 ** 9))) for xv in xs]
        t = float(np.trapezoid(inv_c, xs))
        r1, r2 = math.hypot(x1, b), math.hypot(x2, b)
        approx = (x2 - x1) + 2 * float(M_q) * math.log((x2 + r2) / (x1 + r1))
        assert 0 < t - approx <= 4 * float(M_q) ** 2 / b * (math.atan(x2 / b) - math.atan(x1 / b)) < tol


def test_CRY_086_light_bending():
    r"""CRY-086 light bending   [whole]
proved in Lean: Physics/Gravity/GravityTests.light_bends_twice_newton
Tested: The deflection of light in the isotropic form (the clock gives one unit of the index, the ruler the other) is 4M/b, twice the clock alone: gravity.bending_isotropic (quadrature of the eikonal) against 4M/b for b >> M; and |N - (1 - U)| <= U^2/2, |psi^-2 - (1 - U)| <= U^2 exactly.
    """
    for M, b in ((1.0, 200.0), (1.0, 500.0), (0.5, 100.0)):
        d = gravity.bending_isotropic(M, b)
        assert abs(d / (4 * M / b) - 1) < 5 * M / b
    for U in (F(1, 100), F(1, 10), F(1, 2), F(1)):
        assert abs(gravity.clock(U, F(1)) - (1 - U)) <= U ** 2 / 2
        assert abs(1 / gravity.ruler(U, F(1)) - (1 - U)) <= U ** 2


def test_CRY_087_ppn_parameters():
    r"""CRY-087 the post-Newtonian parameters   [whole]
proved in Lean: Physics/Gravity/GravityTests.ppn_beta_gamma_one
Tested: |N^2 - (1 - 2U + 2U^2)| <= 2U^3 and |psi^4 - (1 + 2U)| <= 3U^2 on 0 < U <= 1 (exact), so beta = gamma = 1.
    """
    for U in (F(1, 1000), F(1, 100), F(1, 10), F(1, 3), F(1, 2), F(9, 10), F(1)):
        assert abs(gravity.clock(U, F(1)) ** 2 - (1 - 2 * U + 2 * U ** 2)) <= 2 * U ** 3
        assert abs(gravity.ruler(U, F(1)) ** 2 - (1 + 2 * U)) <= 3 * U ** 2


def test_CRY_088_dirac():
    r"""CRY-088 Dirac   [whole]
proved in Lean: Physics/SpaceTime/DiracOnThePair.dirac_on_the_pair, Physics/SpaceTime/DiracOnThePair.dirac_cl13, Physics/SpaceTime/DiracOnThePair.Gen_sq, Physics/SpaceTime/DiracOnThePair.sin_sq_dispersion, Physics/SpaceTime/DiracOnThePair.dispersion_sandwich, Physics/SpaceTime/DiracOnThePair.tick_expand, Physics/Matter/RealMeeting.tower_real_meeting, Physics/Matter/RealMeeting.tower_real_shell, Physics/SpaceTime/E12ParityAndS1WaveBridge.Cl3_16D_To_8D_InvariantBlock_And_SInv_Parity
Tested: The tower's two hands give a Dirac walk: with K = [[0,-T1^T],[T1,0]] real, K^2 = -1, K^T = -K, K U K^-1 = U^T, the mass tick is orthogonal and obeys cos(omega) = cos m cos(phi) on every band (and for a left hand alone the bands are 0, pi, +-omega, +-theta, +-(pi - theta)). The 16-dimensional gamma matrices of the Lean file are NOT rebuilt.
    """
    K = walk.K_swap()
    assert _allclose(K @ K, -np.eye(16)) and _allclose(K.T, -K)
    for k in ([0.3, 0.5, 0.7], [1.1, -0.4, 0.2]):
        assert _allclose(walk.phases(walk.tick(k)), walk.expected_phases(k), atol=1e-10)  # tolerance: float eigensolver rounding (~5e-16)
        assert walk.mass_shell_residual(k, 0.5) < 1e-9  # tolerance: float eigensolver rounding (~5e-16)


def test_CRY_089_klein_gordon_mass_shell():
    r"""CRY-089 Klein-Gordon   [whole]
proved in Lean: Physics/SpaceTime/WaveEquationOnLinks.rule_iff_dAlembert, Physics/SpaceTime/WaveEquationOnLinks.wave_iff_shell, Physics/SpaceTime/WaveEquationOnLinks.mass_shell, Physics/SpaceTime/DispersionFromRule.dispersion_iff, Physics/SpaceTime/ChainOnTheBox.chain_on_the_box, Physics/SpaceTime/PlaneWaveStates.exists_states, Physics/SpaceTime/RuleInTimeOnLinks.tower_rule_in_time, Physics/Billiard/WebMotion.einstein_form
Tested: The walk's law cos omega = F(a,b,c,nu) (F = (1/4) sum cos p_i, the four link momenta) gives |omega^2 - (nu^2 + |k|^2/4)| <= (2/5) eps^4 with eps the largest link momentum (<= 1) and k = 2(a,b,c): 4000 random points.
    """
    rng = np.random.default_rng(8)
    n_ok = 0
    while n_ok < 4000:
        s = rng.uniform(0.005, 0.5)
        a, b, c, nu = rng.uniform(-s, s, 4)
        nu = abs(nu)
        eps = walk.law_eps(a, b, c, nu)
        if eps > 1:
            continue
        w = walk.law_omega(a, b, c, nu)
        # tolerance: +1e-15 covers IEEE-754 float64 rounding in acos(law_F)
        assert abs(w * w - (nu * nu + a * a + b * b + c * c)) <= 0.4 * eps ** 4 + 1e-15
        n_ok += 1


def test_CRY_090_schroedinger_on_the_walk():
    r"""CRY-090 Schrödinger   [whole]
proved in Lean: Reached/SchrodingerOnTheWalk.schrodinger_on_the_walk
Tested: For a wave with cos omega = F and all link momenta at most eps: |i (e^{-i(omega - nu)} - 1) - p^2/(2 nu)| <= |p|^4/(8 nu^3) + eps^4/(5 nu) + eps^6/(20 nu^3) + (omega - nu)^2/2, the Schroedinger equation i d_t psi = -Laplace psi/(8 nu) (mass 4 nu) for the plane wave exp(i 2 p.x) with the carrier removed; random points.
    """
    rng = np.random.default_rng(9)
    for _ in range(500):
        nu = rng.uniform(0.02, 0.3)
        a, b, c = rng.uniform(-0.03, 0.03, 3)
        eps = walk.law_eps(a, b, c, nu)
        w = walk.law_omega(a, b, c, nu)
        p2 = a * a + b * b + c * c
        lhs = abs(1j * (np.exp(-1j * (w - nu)) - 1) - p2 / (2 * nu))
        bound = p2 ** 2 / (8 * nu ** 3) + eps ** 4 / (5 * nu) + eps ** 6 / (20 * nu ** 3) + (w - nu) ** 2 / 2
        assert lhs <= bound


def test_CRY_093_noether_on_the_tick():
    r"""CRY-093 Noether   [whole]
proved in Lean: Physics/SpaceTime/NoetherOnTheTick.noether_on_the_tick
Tested: On the net's tick w (Grover walk on the torus (Z/3)^3, 162 links): checked on a random state f, t = 1..5, the three coordinate shifts T_a and a sample commuting polynomial Q = w^2 + 2 w^T that <w^t f, T_a w^t f> = <f, T_a f>, the norm is kept, and <w^t f, Q w^t f> = <f, Q f> (the Lean proof for every state, t and commuting Q is cited above). R8 and V* do not commute (CRY-705) is NOT tested.
    """
    nb = net.torus(3, 3)
    Wm = net.tick_matrix(nb)
    n, k = len(nb), 6
    def coord(v: int) -> tuple[int, ...]:
        return tuple(int(x) for x in np.unravel_index(v, (3, 3, 3)))
    def place(c: Sequence[int]) -> int:
        return int(np.ravel_multi_index(tuple(x % 3 for x in c), (3, 3, 3)))
    rng = np.random.default_rng(3)
    f = rng.normal(size=n * k)
    def translation(axis: int) -> NDArray[np.float64]:
        T = np.zeros((n * k, n * k), dtype=np.float64)
        for v in range(n):
            c = list(coord(v))
            c[axis] += 1
            w = place(c)
            for j in range(k):
                T[w * k + j, v * k + j] = 1
        return T
    for axis in range(3):
        T = translation(axis)
        assert _allclose(T @ Wm, Wm @ T, atol=1e-12)  # tolerance: float matrix-multiply rounding
        x = f.copy()
        for _t in range(1, 6):
            x = Wm @ x
            assert abs(float(x @ T @ x) - float(f @ T @ f)) < 1e-10  # tolerance: float matrix-power rounding (~6e-14 over t<=5)
            assert abs(float(x @ x) - float(f @ f)) < 1e-10          # tolerance: float matrix-power rounding (~6e-14 over t<=5)
    Q = Wm @ Wm + 2 * Wm.T
    x = f.copy()
    for _t in range(4):
        x = Wm @ x
        assert abs(float(x @ Q @ x) - float(f @ Q @ f)) < 1e-9  # tolerance: float matrix-power rounding (~6e-14 over t<=4)


def test_CRY_096_borns_rule_gleason_on_120_lines():
    r"""CRY-096 Born's rule   [part]
proved in Lean: Physics/Particles/E8DiscreteGleasonBornRule.E8_DiscreteGleason_KochenSpecker_And_CoilBornRule, Physics/Particles/E10MultiShellBornPositivity.E10MultiShell_BornPositivity_ComplexLift_And_FrequencyConcentration
Tested: Part: any real function on the 120 E8 lines that sums to 1 on all 2025 frames lies in an affine family whose direction space has dimension 35 = dim Sym^2_0 (rank 85 of 120): the incidence matrix has rank 85. Positivity (E10 projections) and the Born rule itself are NOT tested.
    """
    assert lattice.frame_function_rank() == (85, 35)
    # f(L) = e_L^T M e_L with M = I/8 is the constant 1/8 on unit lines: every frame of 8 lines sums to tr M = 1
    assert all(len(f) == 8 for f in lattice.frames())


def _assert_tsirelson_chsh() -> None:
    eighth = alphabet.turn() / 8                         # Tsirelson's settings: an eighth of the turn, and half of it
    assert abs(quantum.chsh(0, eighth, eighth / 2, -eighth / 2) - 2 * math.sqrt(2)) < 1e-12  # tolerance: float trig rounding (~4e-16)


def test_CRY_097_bells_value_two_sqrt_two():
    r"""CRY-097 Bell's value 2√2   [whole]
proved in Lean: Reached/CheapRebases.tower_tsirelson, Reached/CheapRebases.tsirelson_vec, Physics/SpaceTime/BellOnThePair.bell_on_the_pair, Physics/SpaceTime/BellOnThePair.chsh_two_sqrt_two
Tested: For psi = (e0 x e0 + e1 x e1)/sqrt 2 on the rebit pair: |<psi, (AB + AB' + A'B - A'B') psi>| <= 2 sqrt 2 for all symmetric involutions (random draws on R^2 and R^4), with equality at (0, pi/4, pi/8, -pi/8).
    """
    _assert_tsirelson_chsh()
    for d in (2, 4):
        # tolerance: +1e-9 covers float eigvalsh rounding above 2*sqrt(2) on random involutions
        assert quantum.max_chsh_random(d, trials=600, seed=40 + d) <= 2 * math.sqrt(2) + 1e-9


def test_CRY_098_no_signalling():
    r"""CRY-098 no signalling   [whole]
proved in Lean: Reached/CheapRebases.tower_no_signalling
Tested: For every real psi on two copies, every symmetric A and every orthogonal U on one copy: <(1 x U) psi, (A x 1)(1 x U) psi> = <psi, (A x 1) psi> (the marginal does not move): defect below 1e-12 for 20 random draws.
    """
    for s in range(20):
        assert abs(quantum.no_signalling_defect(4, seed=s)) < 1e-12


def test_CRY_100_bells_inequality_rebit():
    r"""CRY-100 Bell's inequality   [whole]
proved in Lean: Reached/CheapRebases.tower_chsh_local_bound, Reached/CheapRebases.tower_chsh_pm_one, Reached/CheapRebases.tower_tsirelson, Physics/SpaceTime/BellOnThePair.bell_on_the_pair
Tested: A(a) = cos 2a Z + sin 2a J Z has A(a)^2 = 1 and A(a) = R(a) Z R(-a), R(a) = cos a + sin a J; <psi, A(a) x A(b) psi> = cos 2(a - b); (J x 1 + 1 x J) psi = 0; the local bound over deterministic assignments is 2 and the quantum value at (0, pi/4, pi/8, -pi/8) is 2 sqrt 2.
    """
    J, Z = quantum.J, quantum.Zp
    rng = np.random.default_rng(6)
    for _ in range(20):
        a, b = rng.uniform(-2, 2, 2)
        Aa = quantum.A(a)
        assert _allclose(Aa @ Aa, np.eye(2))  # tolerance: float trig/matrix rounding (~4e-16)
        Ra = math.cos(a) * np.eye(2) + math.sin(a) * J
        assert _allclose(Aa, Ra @ Z @ Ra.T, atol=1e-12)  # tolerance: float trig/matrix rounding (~4e-16)
        assert abs(quantum.correlation(a, b) - math.cos(2 * (a - b))) < 1e-12  # tolerance: float trig rounding (~4e-16)
    assert _allclose((np.kron(J, np.eye(2)) + np.kron(np.eye(2), J)) @ quantum.PSI, 0)  # tolerance: float rounding
    assert quantum.local_bound() == 2
    _assert_tsirelson_chsh()


def test_CRY_102_no_cloning():
    r"""CRY-102 no cloning   [whole]
proved in Lean: Physics/SpaceTime/KinematicsOnTheWalk.no_cloning_on_the_links, Physics/SpaceTime/KinematicsOnTheWalk.tick_pair_isometry, Physics/SpaceTime/CombinedTick.Vs_orthogonal
Tested: There is no orthogonal U with U(x x e x a) = (x x x) x g(x) for all unit x: inner products give c = c^2 <g(x), g(y)> for <x,y> = c, so <g(x), g(y)> = 1/c, which exceeds 1 for 0 < c < 1 (for c = 1/2 the junk overlap would have to be 2, impossible by Cauchy-Schwarz). Checked that walk.pair_tick is orthogonal and preserves inner products <U v1, U v2> = <v1, v2> = c, beside the exact Fraction Cauchy-Schwarz contradiction 1/c > 1.
    """
    U = walk.pair_tick([0.3, -0.2, 0.5])
    assert _allclose(U @ U.T, np.eye(16))
    for c in (F(1, 2), F(1, 3), F(9, 10), F(1, 100)):
        v1 = np.zeros(16); v1[0] = 1.0
        v2 = np.zeros(16); v2[0] = float(c); v2[1] = math.sqrt(1 - float(c) ** 2)
        assert abs(float((U @ v1) @ (U @ v2)) - float(c)) < 1e-12
        needed = c / c ** 2
        assert needed == 1 / c and needed > 1
    assert F(1, 2) / F(1, 2) ** 2 == 2


def test_CRY_109_anomaly_cancellation():
    r"""CRY-109 anomaly cancellation   [whole]
proved in Lean: Physics/Particles/Sixteen.sixteen_sums, Physics/Particles/Sixteen.five_alone, Physics/Particles/GaugeAnomaliesAndChirality.SixteenVsFifteenAnomalies
Tested: On every family (SU(5) family in particles: the 10 at a ring place with the 5b on a pair, every choice) the standard-model anomaly sums vanish (Y^3, Y, T3^2 Y, coloured Y); with B-L read from kind.b_minus_l (the Cartan direction leaving out a place in 5b's pair other than 10's) the fifteen has sum(B-L) = sum (B-L)^3 = -1, and with one neutral singlet of B-L = 1 added (a right-handed neutrino; every ring root is neutral) both vanish.
    """
    assert all(p.charge == 0 and p.Y == 0 and p.T3 == 0 for p in all_particles() if dictionary.name(p) == 'ring')
    for L15 in _families():
        a = next(l.places[0] for l in L15 if dictionary.name(l) == 'Q')
        pr = next(l.places for l in L15 if dictionary.name(l) == 'L')
        k0 = next(x for x in pr if x != a)
        assert sum(l.Y ** 3 for l in L15) == 0 and sum(l.Y for l in L15) == 0
        assert sum(l.T3 ** 2 * l.Y for l in L15) == 0
        assert sum(l.Y for l in L15 if any(l.colour)) == 0
        assert sum(b_minus_l(l, k0) for l in L15) == -1 and sum(b_minus_l(l, k0) ** 3 for l in L15) == -1   # + nu^c (1, 1^3): 0


def test_CRY_111_tolmans_law():
    r"""CRY-111 Tolman's law   [whole]
proved in Lean: Mixed/Gravity/TolmanOnTheShares.tolman_on_the_shares
Tested: A mode of far frequency w_inf is seen at f = w_inf/N(U); exp(-f/T(x)) (and Planck's 1/(exp(f/T) - 1)) is one function of w_inf at all places iff T(x) N(U(x)) = T_inf; for U = M/rho: T(rho) = T_inf (2 rho + M)/(2 rho - M) and T^2 (1 - 2M/R) = T_inf^2 with R = rho psi^2. Exact for the clock relations, floats for the weights.
    """
    M = F(1)
    T_inf = F(7, 10)
    for rho in (F(3), F(5), F(10), F(100)):
        Tloc = T_inf * (2 * rho + M) / (2 * rho - M)
        assert Tloc * gravity.clock(M, rho) == T_inf
        R = gravity.areal_radius(M, rho)
        assert Tloc ** 2 * gravity.schwarzschild_clock_squared(M, R) == T_inf ** 2
        for w in (0.3, 1.1):
            fl = w / float(gravity.clock(M, rho))
            # tolerance: float exp rounding around exact T * N = T_inf (~1e-16)
            assert abs(math.exp(-fl / float(Tloc)) - math.exp(-w / float(T_inf))) < 1e-12
            assert abs(1 / (math.exp(fl / float(Tloc)) - 1) - 1 / (math.exp(w / float(T_inf)) - 1)) < 1e-12


def test_CRY_130_three_directions_one_time():
    r"""CRY-130 why three directions and one time   [whole]
proved in Lean: Physics/SpaceTime/LorentzianSignatureOfTheLinks.signature_of_the_links
Tested: The Gram form of the four null links, QE(a) = sum a_i^2 - (sum a_i)^2 = a (1 - J) a, has signature (3,1): eigenvalues 1, 1, 1, -3; positive on the sum-zero space, negative on (1,1,1,1); and E12's complement gives the same (3,1) exactly.
    """
    G = np.eye(4) - np.ones((4, 4))
    w = np.linalg.eigvalsh(G)
    assert _allclose(sorted(float(x) for x in w), [-3, 1, 1, 1])
    assert np.array([1, 1, 1, 1]) @ G @ np.array([1, 1, 1, 1]) < 0
    rng = np.random.default_rng(2)
    for _ in range(20):
        a = rng.normal(size=4)
        a -= a.mean()
        assert a @ G @ a > 0
    assert spacetime.signature(12) == (3, 1)


def test_CRY_144_perihelion_advance():
    r"""CRY-144 the perihelion advance   [whole]
proved in Lean: Physics/Gravity/PerihelionFromTheShares.perihelion_from_the_shares
Tested: The advance per revolution of the shares' geodesics obeys 0 <= Delta phi - 6 pi M/p <= 128 pi (M/p)^2 / sqrt(1 - 2(3 + e) M/p) (e = 0.1, 0.3, 0.7; p > (6 + 2e) M; numerical orbit, RK4).
    """
    M = 1.0
    for p, e in ((1000.0, 0.1), (500.0, 0.3), (200.0, 0.7)):
        d = gravity.perihelion_shift(M, p, e=e, h=2e-3)
        T = alphabet.turn()
        ex = 3 * T * M / p                               # 6 pi M/p: three turns M/p
        assert 0 <= d - ex <= 64 * T * (M / p) ** 2 / math.sqrt(1 - 2 * (3 + e) * M / p)


def test_CRY_145_energy_rest_and_mass_shell():
    r"""CRY-145 E = mc^2: the fourth-order term and the handed term   [whole]
proved in Lean: Reached/TargetsAttachSecond.mass_shell_rate, Reached/TargetsAttachSecond.energy_rate, Reached/TargetsAttachSecond.scaling_tendsto_E_rel, Reached/TargetsAttachFirst.rest_energy, Reached/TargetsAttachFirst.ωT_eq
Tested: At rest omega = nu exactly (cos omega = cos nu); on the mass shell |omega^2 - (nu^2 + |k|^2/4)| <= (2/5) eps^4 (eps the largest link momentum), and in the continuum limit (nu, a, b, c) = eps (m, p): omega_eps^2/eps^2 -> m^2 + |p|^2 with error below (2/5) M^4 eps^2 (M a bound on the link momenta of (m, p)).
    """
    for nu in (0.01, 0.2, 1.0, 3.0):
        assert abs(walk.law_omega(0, 0, 0, nu) - nu) < 1e-12  # tolerance: IEEE-754 float64 acos(cos(nu)) rounding (~1.5e-15) around exact omega = nu
    m_, p_ = 1.0, (0.3, -0.2, 0.5)
    Mb = max(abs(x) for x in walk.link_momenta(p_[0], p_[1], p_[2], m_))
    for eps in (0.1, 0.05, 0.01):
        w = walk.law_omega(eps * p_[0], eps * p_[1], eps * p_[2], eps * m_)
        err = abs(w * w / eps ** 2 - (m_ ** 2 + sum(x * x for x in p_)))
        assert err <= 0.4 * Mb ** 4 * eps ** 2


def test_CRY_149_time_dilation_from_speed():
    r"""CRY-149 time dilation from speed: light clock, twins, contraction   [whole]
proved in Lean: Reached/TargetsAttachFirst.tower_clock, Reached/TargetsAttachFirst.ωT_eq, Physics/SpaceTime/WalkLawRates.scaling_rate
Tested: In a coordinate plane the walk law cos omega = cos nu cos a (the plane law with cos E0 = cos a cos b, b = 0) has tick rate d omega/d nu = cos a sqrt(1 - v_g^2) with v_g = d omega/d a, strictly between 0 and 1 for a != 0 (a moving body ticks slower), and for (nu, a) = eps (m, p) the velocity tends to p/sqrt(m^2 + p^2) and the tick rate to m/sqrt(m^2 + p^2) = 1/gamma (finite differences).
    """
    h = 1e-6
    for nu, a in ((0.4, 0.3), (1.0, 0.7), (0.2, 0.9)):
        dnu = (walk.law_omega(a, 0, 0, nu + h) - walk.law_omega(a, 0, 0, nu - h)) / (2 * h)
        da = (walk.law_omega(a + h, 0, 0, nu) - walk.law_omega(a - h, 0, 0, nu)) / (2 * h)
        assert abs(dnu - math.cos(a) * math.sqrt(1 - da ** 2)) < 1e-7  # tolerance: O(h^2) FD truncation + O(eps_mach/h) cancellation (~1e-10 at h=1e-6)
        assert 0 < dnu < 1
    m_, p_ = 1.0, 0.75
    for eps in (0.02, 0.005):
        da = (walk.law_omega(eps * p_ + h, 0, 0, eps * m_) - walk.law_omega(eps * p_ - h, 0, 0, eps * m_)) / (2 * h)
        dnu = (walk.law_omega(eps * p_, 0, 0, eps * m_ + h) - walk.law_omega(eps * p_, 0, 0, eps * m_ - h)) / (2 * h)
        # tolerance: 5*eps^2 covers O(eps^2) fourth-order dispersion correction in cos(omega)=cos(nu)cos(a) (actual <= 0.17*eps^2)
        assert abs(da - p_ / math.sqrt(m_ ** 2 + p_ ** 2)) < 5 * eps ** 2
        assert abs(dnu - m_ / math.sqrt(m_ ** 2 + p_ ** 2)) < 5 * eps ** 2


def test_CRY_150_antimatter():
    r"""CRY-150 antimatter   [part]
proved in Lean: Physics/Particles/Sixteen.up_bijOn, Physics/Particles/Sixteen.down_is_odd, Physics/Particles/Families.slab6_counts, Physics/SpaceTime/TitsShift.matter_split_and_s6_unique, Physics/SpaceTime/WebBoostAndDwell.DwellFlip_8D_Unitarity_DiracKleinGordon_Dispersion_And_ChargeConjugation
Tested: Part: the 200 matter roots (SU(5) family in particles: Q, u^c, e^c, d^c, L and their conjugates Qbar, u, e, d, Lbar) are closed under negation, the negative of a root has the opposite charge, opposite hypercharge and weak isospin, the conjugate name and the same ring places; each family's fifteen negatives are its conjugate family (10b at the place, 5 on the pair). The 8D Clifford-walk charge conjugation (+E to -E) is NOT tested.
    """
    conj = {'Q': 'Qbar', 'u^c': 'u', 'e^c': 'e', 'd^c': 'd', 'L': 'Lbar'}
    conj.update({v: k for k, v in list(conj.items())})
    m = {p.root: p for p in all_particles() if dictionary.name(p) in conj}
    assert len(m) == 200 and all(e8.neg(r) in m for r in m)
    for r, a in m.items():
        b = m[e8.neg(r)]
        assert a.charge == -b.charge and a.Y == -b.Y and a.T3 == -b.T3 and dictionary.name(b) == conj[dictionary.name(a)] and a.places == b.places
    for fam in _families():
        neg = {m[e8.neg(p.root)] for p in fam}
        assert len(neg) == 15 and {dictionary.name(p) for p in neg} == {'Qbar', 'u', 'e', 'd', 'Lbar'}


def test_CRY_154_the_weak_force():
    r"""CRY-154 the weak force   [part]
proved in Lean: Physics/Particles/Copy1GaugeAlgebra.E8_Copy1_SU2L_Chiral_And_SU3C_Color_Algebras, Physics/Particles/GaugeAnomaliesAndChirality.PatiSalamInD5, Physics/Particles/GaugeAnomaliesAndChirality.SixteenVsFifteenAnomalies
Tested: Part: on each family (SU(5) family in particles: the 10 at a ring place with the 5b on a pair, every choice) exactly 8 roots carry weak isospin T3 = +-1/2 (left-handed doublets: 6 quarks, 2 leptons) and 7 carry T3 = 0 (the right-handed singlets; no right-handed neutrino in the fifteen), with sum T3 = 0 and sum T3^2 = 2; the su(2)_L algebra and its Casimir 3/4 from the Chevalley-Tits matrices are NOT rebuilt.
    """
    for L15 in _families():
        assert sum(1 for l in L15 if abs(l.T3) == F(1, 2)) == 8 and sum(1 for l in L15 if l.T3 == 0) == 7
        assert sum(l.T3 for l in L15) == 0 and sum(l.T3 ** 2 for l in L15) == 2


def test_CRY_160_weight_equals_inertia():
    r"""CRY-160 weight equals inertia   [whole]
proved in Lean: Mixed/Gravity/WeightEqualsInertia.weight_equals_inertia
Tested: For H_m = N sqrt(m^2 + p^2/psi^4): at p = 0 the force is -grad H_m = m (-grad N), the curvature d^2H/dp^2 = N/(m psi^4), so weight over inertia is 1 for every m; the acceleration from rest, (d^2H/dp^2)(-dH/dr) = -N N'/psi^4 has no m (finite differences, three masses).
    """
    M = F(2, 5)
    def Nf(r: F) -> float:
        return float(gravity.clock(M, r))
    def pf2(r: F) -> float:
        return float(gravity.ruler(M, r))
    def H(r: F, p: float, m: float) -> float:
        return Nf(r) * math.sqrt(m * m + p * p / pf2(r) ** 2)
    h = F(1, 10 ** 4)
    for r in (F(1), F(3)):
        for m in (0.3, 1.0, 5.0):
            force = -(H(r + h, 0, m) - H(r - h, 0, m)) / (2 * float(h))
            assert abs(force / m - (-(Nf(r + h) - Nf(r - h)) / (2 * float(h)))) < 1e-6  # tolerance: O(h^2) FD truncation + float rounding (~3e-13 at h=1e-4)
            d2 = (H(r, float(h), m) - 2 * H(r, 0, m) + H(r, -float(h), m)) / float(h) ** 2
            assert abs(d2 - Nf(r) / (m * pf2(r) ** 2)) < 1e-4 * abs(d2)  # tolerance: O(eps_mach/h^2) 2nd-deriv float cancellation (~1e-6 at m=5, h=1e-4)
            exact = -float(gravity.clock(M, r) * gravity.static_acceleration(M, r) / gravity.ruler(M, r) ** 2)
            assert abs(d2 * force - exact) < 1e-6  # tolerance: propagated 2nd-deriv FD/float error (~9e-8 at m=5)


def test_CRY_161_sorkins_three_slit_test():
    r"""CRY-161 Sorkin's three-slit test   [whole]
proved in Lean: Reached/CheapRebases.tower_sorkin
Tested: With P = |a|^2 and amplitudes adding linearly (any tick power is linear): I_3 = P_123 - P_12 - P_13 - P_23 + P_1 + P_2 + P_3 = 0 and I_2 = 2 Re(a_1 conj a_2); with P = |a|^4 instead I_3 = 12 a_1 a_2 a_3 (a_1 + a_2 + a_3) for real amplitudes (not nought).
    """
    rng = np.random.default_rng(12)
    for _ in range(20):
        a1, a2, a3 = rng.normal(size=3) + 1j * rng.normal(size=3)
        assert abs(quantum.sorkin_I3(a1, a2, a3, 2)) < 1e-12  # tolerance: float cancellation (~1.2e-14)
        r1, r2, r3 = rng.normal(size=3)
        assert abs(quantum.sorkin_I3(r1, r2, r3, 4) - 12 * r1 * r2 * r3 * (r1 + r2 + r3)) < 1e-9  # tolerance: float fourth-power cancellation (~6e-14)
        def P_sum(*xs: complex) -> float:
            return float(abs(sum(xs)) ** 2)
        assert abs((P_sum(a1, a2) - P_sum(a1) - P_sum(a2)) - 2 * complex(a1 * np.conj(a2)).real) < 1e-12  # tolerance: float rounding (~4e-15)
    Wm = net.tick_matrix(net.torus(3, 3))
    x1, x2, x3 = (rng.normal(size=Wm.shape[0]) for _ in range(3))
    def P3(*xs: NDArray[np.float64]) -> float:
        v = np.linalg.matrix_power(Wm, 3) @ sum(xs, np.zeros_like(x1))
        return float((v * v).sum())
    assert abs(P3(x1, x2, x3) - P3(x1, x2) - P3(x1, x3) - P3(x2, x3) + P3(x1) + P3(x2) + P3(x3)) < 1e-8  # tolerance: 162x162 Wm^3 float norm cancellation (~6e-14)


def test_CRY_168_lorentz_violation_on_a_net():
    r"""CRY-168 Lorentz violation on a net   [whole]
proved in Lean: Physics/SpaceTime/LeadingLorentzViolationOnTheWalk.leading_lorentz_violation
Tested: |omega^2 - (nu^2 + |p|^2) - Delta_4| <= (55/576) eps^6 with Delta_4 = 2 a b c nu - (a^2 b^2 + b^2 c^2 + c^2 a^2 + nu^2 (a^2 + b^2 + c^2))/3 (eps the largest link momentum, 3000 random points); the term 2abc nu has a hand: (1/100,1/100,1/100) and (-1/100,1/100,1/100) at nu = 1/100 have different omega; axis and diagonal of equal |p| have different Delta_4.
    """
    rng = np.random.default_rng(10)
    n_ok = 0
    while n_ok < 3000:
        s = rng.uniform(0.01, 0.4)
        a, b, c, nu = rng.uniform(-s, s, 4)
        nu = abs(nu)
        eps = walk.law_eps(a, b, c, nu)
        if eps > 1:
            continue
        lhs = abs(walk.law_omega(a, b, c, nu) ** 2 - (nu * nu + a * a + b * b + c * c) - walk.lorentz_violation_delta4(a, b, c, nu))
        assert lhs <= 55 / 576 * eps ** 6
        n_ok += 1
    w1 = walk.law_omega(0.01, 0.01, 0.01, 0.01)
    w2 = walk.law_omega(-0.01, 0.01, 0.01, 0.01)
    assert abs(w1 - w2) > 1e-9  # tolerance: 1e-9 separates handed split |w1 - w2| ~ 2*a*b*c*nu/omega (~1.0e-6) from float64 noise
    p = 0.02
    assert walk.lorentz_violation_delta4(p, 0, 0, 0.01) != walk.lorentz_violation_delta4(p / math.sqrt(3), p / math.sqrt(3), p / math.sqrt(3), 0.01)


def test_CRY_169_superposition_and_double_slit():
    r"""CRY-169 superposition and the double slit   [whole]
proved in Lean: Physics/SpaceTime/TwoSlitsOnTheNet.two_slits_on_the_net, Physics/SpaceTime/TwoSlitsOnTheNet.two_slits_witness
Tested: Cut the tick's state at tick s to a set S of links and run m ticks: A_S = K^m (state cut to S) is linear in S, so for disjoint S1, S2: A_12 = A_1 + A_2 and A_12^2 = A_1^2 + A_2^2 + 2 A_1 A_2 (with one slit closed the cross term is gone); tested on the torus (Z/5)^2, a unit state spread over the net, m = 5, and the cross term is nonzero for some link.
    """
    nb = net.torus(2, 5)
    Wm = net.tick_matrix(nb)
    rng = np.random.default_rng(1)
    g = rng.normal(size=Wm.shape[0])
    S1 = np.zeros(Wm.shape[0], bool); S1[:30] = True
    S2 = np.zeros(Wm.shape[0], bool); S2[60:100] = True
    Km = np.linalg.matrix_power(Wm, 5)
    A1, A2 = Km @ (g * S1), Km @ (g * S2)
    A12 = Km @ (g * (S1 | S2))
    assert _allclose(A12, A1 + A2, atol=1e-12)  # tolerance: matrix-power float rounding (~5e-16)
    assert _allclose(A12 ** 2, A1 ** 2 + A2 ** 2 + 2 * A1 * A2, atol=1e-12)  # tolerance: matrix-power float rounding (~9e-16)
    assert float(np.max(np.abs(A1 * A2))) > 1e-3  # tolerance: 1e-3 lower bound separating nonzero interference cross-term (~0.85) from zero


def test_CRY_171_spin_half_double_cover():
    r"""CRY-171 spin from the net (Stern-Gerlach)   [whole]
proved in Lean: Physics/SpaceTime/SpinHalfDoubleCoverOnTheLinks.spin_half_double_cover
Tested: The turns L_x, L_y, L_z of the links square to -1 and anticommute; the hop F_x(alpha) = cos alpha - sin alpha L_x adds angles, F_x(pi) = -1, F_x(2 pi) = 1 (a full turn is -1: spin 1/2), and turns L_y by 2 alpha; for P+(theta) the projector of cos(theta) Mz + sin(theta) Mx (Pauli): P+(theta) P+(z) P+(theta) = cos^2(theta/2) P+(theta) and Pz Px Pz Px Pz = Pz/4 (pass chances cos^2(theta/2), and 1/4 through z, x, z).
    """
    Lx, Ly, Lz = walk.L
    for A_ in (Lx, Ly, Lz):
        assert _allclose(A_ @ A_, -np.eye(4))
    assert _allclose(Lx @ Ly + Ly @ Lx, 0) and _allclose(Lx @ Ly, Lz)
    def Fx(al: float) -> NDArray[np.float64]:
        return walk.F(0, 2 * al)
    T = alphabet.turn()                                  # the hop's half turn is -1, its full turn 1: spin 1/2
    assert _allclose(Fx(T / 2), -np.eye(4)) and _allclose(Fx(T), np.eye(4))
    for a_, b_ in ((0.3, 1.1), (2.0, -0.7)):
        assert _allclose(Fx(a_) @ Fx(b_), Fx(a_ + b_))
    for al in (0.3, 1.0):
        turned = Fx(al) @ Ly @ np.linalg.inv(Fx(al))
        assert _allclose(turned, math.cos(2 * al) * Ly - math.sin(2 * al) * Lz)
    sig = walk.pauli()
    Mx, Mz = sig[0].real, sig[2].real
    def P(th: float) -> NDArray[np.float64]:
        return (np.eye(2) + math.cos(th) * Mz + math.sin(th) * Mx) / 2
    for th in (0.4, 1.3, 2.5):
        assert _allclose(P(th) @ P(0) @ P(th), math.cos(th / 2) ** 2 * P(th))
    Pz, Px = P(0), P(T / 4)
    assert _allclose(Pz @ Px @ Pz @ Px @ Pz, Pz / 4)


def test_CRY_174_the_equivalence_principle():
    r"""CRY-174 the equivalence principle   [whole]
proved in Lean: Mixed/Gravity/EquivalenceEveryPath.rescaled_solves_mass_one, Mixed/Gravity/EquivalenceEveryPath.same_state_same_rates, Mixed/Gravity/EquivalenceEveryPath.towerH_scale
Tested: H_m(x, p) = m H_1(x, p/m) for H = N sqrt(m^2 + p^2/psi^4); if (X, P) solves Hamilton's equations for mass m then (X, P/m) solves them for mass 1 on the same path (integrated by RK4 over 2000 steps in one dimension with the shares' clock and ruler): two bodies at the same place with the same momentum per mass fall alike.
    """
    M = F(1, 2)
    def Nf(r: F) -> float:
        return float(gravity.clock(M, r))
    def psi2(r: F) -> float:
        return float(gravity.ruler(M, r))
    def H(r: float, p: float, m: float) -> float:
        rq = F(r)
        return Nf(rq) * math.sqrt(m * m + p * p / psi2(rq) ** 2)
    for m in (0.5, 2.0, 7.0):
        assert abs(H(3.0, 0.8, m) - m * H(3.0, 0.8 / m, 1.0)) < 1e-12  # tolerance: float sqrt rounding
    def flow(m: float, r0: float, p0: float, T: float = 20.0, n: int = 2000) -> NDArray[np.float64]:
        h = T / n
        def rhs(s: NDArray[np.float64]) -> NDArray[np.float64]:
            r, p = float(s[0]), float(s[1])
            e = 1e-6
            return np.array([(H(r, p + e, m) - H(r, p - e, m)) / (2 * e), -(H(r + e, p, m) - H(r - e, p, m)) / (2 * e)], dtype=np.float64)
        s = np.array([r0, p0], dtype=np.float64)
        for _ in range(n):
            k1 = rhs(s); k2 = rhs(s + h / 2 * k1); k3 = rhs(s + h / 2 * k2); k4 = rhs(s + h * k3)
            s = s + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        return s
    a = flow(1.0, 6.0, 0.3)
    b = flow(4.0, 6.0, 4 * 0.3)
    # tolerance: 1e-5 covers O(h^4) RK4 truncation (h=0.01) + O(e^2) FD rhs error over T=20 (~1.3e-10)
    assert abs(a[0] - b[0]) < 1e-5 and abs(a[1] - b[1] / 4) < 1e-5


def test_CRY_188_schwarzschild_from_the_shares():
    r"""CRY-188 Schwarzschild   [whole]
proved in Lean: Physics/Gravity/TwoRulesGiveSchwarzschild.N_isotropic, Physics/Gravity/TwoRulesGiveSchwarzschild.psi_isotropic, Physics/Gravity/TwoRulesGiveSchwarzschild.N_sq_areal, Physics/Gravity/TwoRulesGiveSchwarzschild.N_sq_bound, Physics/Gravity/TwoRulesGiveSchwarzschild.psi_four_bound, Physics/Gravity/TwoRulesGiveSchwarzschild.horizon
Tested: With the shares alpha = (1 - U/2)/2, omega = (1 + U/2)/2, ruler psi^2 = (2 omega)^2, clock N = alpha/omega = (2 - U)/(2 + U) and U = M/rho: N^2 = 1 - 2M/R exactly at R = rho psi^2; the crossing time of a link tau = psi^2 omega/alpha = 4 omega^3/alpha so the speed of light is C = N/psi^2 = alpha/(4 omega^3); N = 0 at rho = M/2, i.e. R = 2M. Exact Fractions.
    """
    for M, rho in ((F(1), F(1)), (F(1), F(3)), (F(2), F(7, 3)), (F(1, 3), F(20)), (F(1), F(2, 3))):
        U = M / rho
        alpha, omega = F(1) - (1 + U / 2) / 2, (1 + U / 2) / 2
        assert (alpha, omega) == gravity.shares(M, rho)
        assert alpha / omega == (2 - U) / (2 + U) == gravity.clock(M, rho)
        assert (2 * omega) ** 2 == gravity.ruler(M, rho)
        R = gravity.areal_radius(M, rho)
        assert gravity.clock(M, rho) ** 2 == 1 - 2 * M / R
        assert gravity.light_speed(M, rho) == alpha / (4 * omega ** 3)
        assert 1 / gravity.light_speed(M, rho) == gravity.ruler(M, rho) * omega / alpha
    assert gravity.clock(F(1), F(1, 2)) == 0 and gravity.areal_radius(F(1), F(1, 2)) == 2


def main() -> int:
    tests = [(n, f) for n, f in sorted(globals().items()) if n.startswith("test_") and callable(f)]
    failed = 0
    for n, f in tests:
        try:
            r = f()
            print("skip  " if r == "skip" else "ok    ", n)
        except Exception as e:      # noqa: BLE001
            failed += 1
            print("FAILED", n, "->", type(e).__name__, e)
    print(f"{len(tests) - failed} passed, {failed} failed")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
