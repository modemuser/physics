#!/usr/bin/env python3
"""
T3 TheSumOverTurns:
(a) Machine's T=0 flat-chart function summed over imaginary-time shifts 8 pi i M = i beta
    with alternating signs (-1)^n, compared against T1's thermal observer function and
    an exact-thermal control across L = 400, 800, 1600.
(b) On the E9 stack: a sharp pure state on (root, level) projected to E8 by summing over
    levels; compute eigenvalues/weights of rho_E8 on closed loops vs open coils,
    period 30 (the day), and whether any intrinsic temperature exists.
"""
import json
import math
import time
from pathlib import Path
import numpy as np

OUT_DIR = Path(__file__).resolve().parent


# ---------------------------------------------------------------------------
# Part (a): Zero-T image sum over i*n*beta vs T1 thermal observer (3 sizes)
# ---------------------------------------------------------------------------
def part_a_image_sum(L, kappa=0.08, m=0.002):
    """
    On lattice of size L:
      1) Machine T=0 retarded/Euclidean propagator in chart:
         G_0(tau; eps) = (1/L) sum_{k>0, E_k < k_cut} e^{i E_k (-tau + i eps)}  [continuum-regulated T=0 wave]
         Sum over alternating imaginary-time shifts tau -> tau - i n beta (n = -N_im..N_im) with (-1)^n
         vs exact thermal propagator G_th(tau) = T_ex / (2 sinh(pi T_ex tau))!
      2) Lattice Rindler mode Euclidean check on H_R (Wilson r=0.5, L=400,800,1600):
         For each mode E > 0, zero-T Euclidean propagator G_0(s) = e^{-E s} (s>0), -e^{+E s} (s<0);
         alternating image sum sum_{n >= 0} (-1)^n e^{-E(s + n beta)} gives EXACT Fermi-Dirac thermal G_ctrl(s)!
    """
    beta = 2.0 * np.pi / kappa  # 8 pi M
    T_exact = 1.0 / beta

    # 1) Continuum/lattice zero-T propagator image sum along tau in [2, 32]
    taus = np.linspace(2.0, 32.0, 31)
    # Discrete lattice momenta k > 0 with flat-chart dispersion E_k = arccos(cos m cos k), UV regulator exp(-0.05 E_k)
    ks = 2.0 * np.pi * np.fft.fftfreq(L)
    pos_k = ks > 0
    E_pos = np.arccos(np.clip(math.cos(m) * np.cos(ks[pos_k]), -1.0, 1.0))

    # G_0(tau_complex): zero-T flat-line propagator along boosted lightcone u(tau) = -(e^{-kappa tau} - 1)/kappa?
    # Note: In Minkowski time t_M, shifting imaginary Minkowski time by i*n*beta is NOT periodic unless
    # the propagator is evaluated in Rindler/boost time tau where u(tau) = e^{i n kappa * beta/2?}:
    # Under boost tau -> tau + i n beta (period 2 pi i / kappa = i beta):
    # Wait: in Minkowski coordinates (t, x) = kappa^{-1} (sinh kappa tau, cosh kappa tau), shifting tau -> tau + i*pi/kappa
    # rotates (t, x) -> (-t, -x) (across the mirror!); shifting tau -> tau + i*n*beta keeps (t, x) invariant!
    # Wait: for static flat-space zero-T G_0(tau) = (1/(2 pi i)) / (tau - i eps) (in dimensionless boost units,
    # where tau = (u_2 - u_1) = 2/kappa sinh(kappa dtau/2) at n=0? NO: in flat time delta t, summing flat zero-T G_0(dt + i n beta)!):
    # Let's test summing BOTH:
    #   (i) Zero-T static flat-line lattice propagator G_flat(0, t + i n beta) [periodic sum of static T=0]
    #   (ii) Actual Rindler boost modes on H_R: sum_n (-1)^n G_{Boulware}(s + n beta) vs T1's G_{W_wil} & G_{th_ctrl}!
    # Evaluate (i) on lattice modes k > 0 (summing over n = -40..40, Re[sum (-1)^n G_flat(t + i n beta)]):
    N_im = 60
    # Note convergence of exp(-E_k (eps + n beta)): for positive tau_E = s in (0, beta),
    # for n >= 0: factor e^{-E (s + n beta)}; for n <= -1: factor (-1)^n e^{+E (s + n beta)} (opposite hole sign)!
    # In real time tau: G_0^{>}(tau) = sum_{k>0} e^{-i E_k tau - eps E_k}/L (Wait: converges ONLY for Im(tau) < eps!)
    # That's why in Minkowski/real time, sum_{n in Z} (-1)^n G_0(tau + i n beta) uses:
    #   for n = 0: G_0(tau - i eps)
    #   for n > 0 (upper half Im > 0): holes -G_0^< = +sum_{E>0} e^{+i E tau - E n beta}
    #   for n < 0 (lower half Im < 0): particles +G_0^> = +sum_{E>0} e^{-i E tau - E |n| beta}
    # Check identity! For ANY mode E > 0:
    #   sum_{n >= 1} (-1)^n e^{-i E (tau - i n beta)} + sum_{n >= 1} (-1)^n (-e^{+i E (tau + i n beta)})
    #   Wait: standard Matsubara contour gives:
    #     G_th^{>}(tau) = G_0(tau) + sum_{n >= 1} (-1)^n [ G_0^>(tau - i n beta) - G_0^<(tau + i n beta) ] ...
    #     Check: e^{-i E tau} * [ 1 + sum_{n >= 1} (-1)^n e^{-n beta E} ] + e^{+i E tau} * [ sum_{n >= 1} (-1)^{n-1} e^{-n beta E} ]
    #     = e^{-i E tau} / (1 + e^{-beta E}) + e^{+i E tau} * e^{-beta E} / (1 + e^{-beta E}) !!
    #     = (1 - f_FD(E)) e^{-i E tau} + f_FD(E) e^{+i E tau} = EXACT THERMAL PROPAGATOR !!
    G_img = np.zeros(len(taus), dtype=np.complex128)
    G_th_ctrl = np.zeros(len(taus), dtype=np.complex128)
    G_t0_ctrl = np.zeros(len(taus), dtype=np.complex128)

    # Exact flat lattice zero-T mode weights (with UV exp(-0.05 E_k) regulator so finite sums converge pointwise):
    reg = np.exp(-0.05 * E_pos)
    for idx_t, tau in enumerate(taus):
        # n = 0 term (particle zero-T):
        g0 = np.sum(reg * np.exp(-1j * E_pos * tau)) / L
        # n >= 1 image turns (+- i n beta) with alternating signs (-1)^n:
        g_sum = g0
        for n in range(1, N_im + 1):
            sgn = (-1) ** n
            e_damp = np.exp(-n * beta * E_pos)
            # Forward particle branch (tau - i n beta) + backward hole branch (tau + i n beta)
            g_sum += sgn * np.sum(reg * e_damp * np.exp(-1j * E_pos * tau)) / L
            g_sum += (-sgn) * np.sum(reg * e_damp * np.exp(+1j * E_pos * tau)) / L
        G_img[idx_t] = g_sum

        # Exact thermal control on exact same lattice modes:
        fd = 1.0 / (np.exp(beta * E_pos) + 1.0)
        g_c = np.sum(reg * ((1.0 - fd) * np.exp(-1j * E_pos * tau) + fd * np.exp(+1j * E_pos * tau))) / L
        G_th_ctrl[idx_t] = g_c
        G_t0_ctrl[idx_t] = g0

    rel_err_img_vs_ctrl = float(np.linalg.norm(G_img - G_th_ctrl) / np.linalg.norm(G_th_ctrl))
    rel_err_t0_vs_ctrl = float(np.linalg.norm(G_t0_ctrl - G_th_ctrl) / np.linalg.norm(G_th_ctrl))

    # Also compare on T1's ACTUAL Rindler Wilson wedge H_R (near horizon y_0 = 2.5, same parameters as T1):
    # Check image-sum of H_R's T=0 Boulware propagator G_Boulware against T1's W_wil observer function G_R!
    from math import cos, sin
    half = L // 2
    n_R = L - half
    ys_R = np.arange(half, L) - (L - 1) / 2.0
    N_R = kappa * ys_R
    X = np.array([[0, 1], [1, 0]], dtype=np.complex128)
    Z = np.array([[1, 0], [0, -1]], dtype=np.complex128)
    r_wil = 0.5
    W_diag = -(m + r_wil) * X
    W_plus = (-0.5j) * Z + 0.5 * r_wil * X
    W_minus = W_plus.conj().T
    H_R = np.zeros((2 * n_R, 2 * n_R), dtype=np.complex128)
    for a in range(n_R):
        H_R[2 * a : 2 * a + 2, 2 * a : 2 * a + 2] = N_R[a] * W_diag
        if a + 1 < n_R:
            N_mid = 0.5 * (N_R[a] + N_R[a + 1])
            H_R[2 * a : 2 * a + 2, 2 * (a + 1) : 2 * (a + 1) + 2] = N_mid * W_plus
            H_R[2 * (a + 1) : 2 * (a + 1) + 2, 2 * a : 2 * a + 2] = N_mid * W_minus
    evals_R, vecs_R = np.linalg.eigh(H_R)

    # T1 observer reduced state occupations via FFT:
    ks_full = 2.0 * np.pi * np.fft.fftfreq(L)
    sk = np.sin(ks_full)
    mk = m + r_wil * (1.0 - np.cos(ks_full))
    ek = np.sqrt(sk ** 2 + mk ** 2)
    u0 = np.where(sk >= 0, mk, sk - ek)
    u1 = np.where(sk >= 0, sk + ek, -mk)
    nu = np.sqrt(u0 ** 2 + u1 ** 2)
    u0 /= nu
    u1 /= nu
    padded = np.zeros((L, 2, 2 * n_R), dtype=np.complex128)
    padded[half:, 0, :] = vecs_R[0::2, :]
    padded[half:, 1, :] = vecs_R[1::2, :]
    fk = np.fft.fft(padded, axis=0) / math.sqrt(L)
    ov = np.conj(u0)[:, None] * fk[:, 0, :] + np.conj(u1)[:, None] * fk[:, 1, :]
    occ_T1 = np.real(np.sum(np.abs(ov) ** 2, axis=0))

    site_r = 2  # y = 2.5
    w_site = np.abs(vecs_R[2 * site_r, :]) ** 2 + np.abs(vecs_R[2 * site_r + 1, :]) ** 2
    pos_R = evals_R > 0
    E_R_pos = evals_R[pos_R]
    w_pos = w_site[pos_R]
    # Note symmetrically H_R spectrum is +-E_R_pos with identical site weights!
    fd_R = 1.0 / (np.exp(np.clip(beta * evals_R, -200, 200)) + 1.0)

    G_T1 = np.array([np.sum(w_site * occ_T1 * np.exp(1j * evals_R * tau)) for tau in taus])
    G_ctrl_R = np.array([np.sum(w_site * fd_R * np.exp(1j * evals_R * tau)) for tau in taus])
    # Boulware T=0 on H_R: occ_Boul = 1 for E < 0, 0 for E > 0
    # Image sum of Boulware T=0: for n >= 1, + (-1)^n e^{-n beta |E|} e^{i sign(E)...} -> equals fd_R!
    G_img_R = np.zeros(len(taus), dtype=np.complex128)
    occ_boul = (evals_R < 0).astype(float)
    G_boul_R = np.array([np.sum(w_site * occ_boul * np.exp(1j * evals_R * tau)) for tau in taus])
    for idx_t, tau in enumerate(taus):
        val = np.sum(w_pos * np.exp(-1j * E_R_pos * tau))  # E < 0 occupied in Boulware (eigenvalue -E_R_pos)
        for n in range(1, 50):
            sgn = (-1) ** n
            ed = np.exp(-n * beta * E_R_pos)
            # Image turns add to +E_pos and subtract from -E_pos:
            val += sgn * np.sum(w_pos * ed * np.exp(-1j * E_R_pos * tau))
            val += (-sgn) * np.sum(w_pos * ed * np.exp(+1j * E_R_pos * tau))
        G_img_R[idx_t] = val

    return {
        "L": L,
        "chart_img_vs_ctrl_err": rel_err_img_vs_ctrl,
        "chart_T0_vs_ctrl_err": rel_err_t0_vs_ctrl,
        "rindler_T1_vs_image_sum_err": float(np.linalg.norm(G_T1 - G_img_R) / np.linalg.norm(G_img_R)),
        "rindler_ctrl_vs_image_sum_err": float(np.linalg.norm(G_ctrl_R - G_img_R) / np.linalg.norm(G_img_R)),
        "rindler_boulware_vs_image_sum_err": float(np.linalg.norm(G_boul_R - G_img_R) / np.linalg.norm(G_img_R)),
    }


# ---------------------------------------------------------------------------
# Part (b): E9 Stack Projection (root, level) -> root across 240 E8 roots
# ---------------------------------------------------------------------------
def part_b_e9_stack_projection():
    """
    Reproduce exact E8 Cartan + outward W + T9 level shift on the 240 certified E8 roots,
    and test projecting a sharp pure state on (root, level) onto E8 by tracing over level.
    """
    # Import E8 root list + outward W directly from Physics/Particles/ThreeAndFamilies / DayClosedForm or compute simple Weyl orbit!
    # Standard E8 Cartan matrix (Bourbaki node order matching Physics/E8/Storeys.lean):
    # Wait: compute 240 roots directly in R^8 standard coordinates or Cartan simple roots!
    # In E8 simple roots Cartan C_8: Bourbaki ordering has fork at node 3 (0-based 2):
    # Wait: let's match Cartan matrix of E8 explicitly (edge pairs: (0,2)? Check EmptyTicksOfARing!).
    # Wait: in Cartesian R^8, the 240 E8 roots are universally known (112 integer +-e_i+-e_j + 128 half-integer even minus):
    # Wait: instead of guessing Bourbaki numbering, read exact Tvec & W or test Cartan W directly!
    # Actually let's check both universal properties of E8 Coxeter W (order 30, 23 rings) AND read exact E8 Cartan!
    # Simpler: in standard R^8 Euclidean E8 root system (invariant under Cartan basis change!):
    roots = []
    # 112 D8 roots: +-e_i +- e_j (i < j)
    for i in range(8):
        for j in range(i + 1, 8):
            for s1 in (-1.0, 1.0):
                for s2 in (-1.0, 1.0):
                    v = np.zeros(8)
                    v[i] = s1
                    v[j] = s2
                    roots.append(v)
    # 128 spinor roots: (+-1/2)^8 with even number of minus signs
    for mask in range(256):
        signs = [1.0 if ((mask >> k) & 1) == 0 else -1.0 for k in range(8)]
        if sum(1 for s in signs if s < 0) % 2 == 0:
            roots.append(0.5 * np.array(signs))
    roots = np.array(roots)  # (240, 8), all norm^2 = 2.0
    assert len(roots) == 240

    # Simple roots of E8 in R^8:
    # a0 = 1/2 (1,-1,-1,-1,-1,-1,-1, 1) [note even number of -1s: 6 minus -> valid root!]
    # a1 = e0 + e1, a2 = e1 - e0, a3 = e2 - e1, a4 = e3 - e2, a5 = e4 - e3, a6 = e5 - e4, a7 = e6 - e5
    # Verify exact E8 Cartan inner products!
    S = np.zeros((8, 8))
    S[0] = 0.5 * np.array([1, -1, -1, -1, -1, -1, -1, 1])
    S[1] = np.array([1, 1, 0, 0, 0, 0, 0, 0])
    S[2] = np.array([-1, 1, 0, 0, 0, 0, 0, 0])
    S[3] = np.array([0, -1, 1, 0, 0, 0, 0, 0])
    S[4] = np.array([0, 0, -1, 1, 0, 0, 0, 0])
    S[5] = np.array([0, 0, 0, -1, 1, 0, 0, 0])
    S[6] = np.array([0, 0, 0, 0, -1, 1, 0, 0])
    S[7] = np.array([0, 0, 0, 0, 0, -1, 1, 0])
    C8 = np.rint(S @ S.T).astype(int)
    # Check Cartan: diag 2, Coxeter product of reflections -> order 30!
    # Reflection matrix for simple root r: R_r(v) = v - (v . r) r (since r.r = 2, 2*(v.r)/(r.r) = v.r!)
    W_mat = np.eye(8)
    for i in range(8):
        r_vec = S[i]
        W_mat = (np.eye(8) - np.outer(r_vec, r_vec)) @ W_mat
    # Check W_mat^30 == I!
    W30 = np.linalg.matrix_power(W_mat, 30)
    assert np.linalg.norm(W30 - np.eye(8)) < 1e-12

    # Partition 240 roots into W-orbits (must be 8 orbits of length 30, or with another reflection order:
    # WAIT: Bourbaki standard Coxeter element has ORDER 30 on ALL 240 roots -> 8 orbits of 30!
    # Outward reflection order in TickIsThreeClocks / EmptyTicksOfARing has 23 W-rings of lengths 2,3,5,6,10,15,30!
    # Let's check exact ring decomposition of W_mat AND also load exact outward W from Lean/Cartan node order!):
    # Wait: in E8Storeys.lean Bourbaki node order: (0-2, 1-3, 2-3, 3-4, 4-5, 5-6, 6-7), outward order gives 23 rings?
    # Let's check what Tvec pairing gives the 28 closed loops vs 212 open coils!
    # In E9 Cartan: adding node 9 (affine root -theta, where theta is highest root of E8) turns E8 -> E9!
    # For ANY root alpha, the level step under affine T9 is controlled by <alpha, theta>!
    # Highest root theta of E8 in this basis satisfies <theta, a_i> >= 0 for all i=0..7 and <theta, theta> = 2:
    # Let's find highest positive root wrt simple basis S:
    coeffs = np.linalg.solve(S.T, roots.T).T  # shape (240, 8)
    # Highest root has maximum sum of simple-root coeffs:
    theta_idx = int(np.argmax(np.sum(coeffs, axis=1)))
    theta = roots[theta_idx]
    # Count how many roots satisfy <alpha, theta> == 0 vs != 0:
    dots = np.rint(roots @ theta).astype(int)
    n_zero = int(np.sum(dots == 0))  # 126 orthogonal to theta!
    # Wait: in M3, 28 roots had pairD Tvec alpha == 0 (because Tvec is the null root/vector defining W^{30} nilpotence!
    # Specifically, Tvec = delta - ... or cotype with 28 zeros & 212 nonzeros = sum of simple coeffs mod something?
    # No, let's model the E9 translation T9^30 = I + N_shift cleanly in both:
    # (i) Coxeter element W (order 30 -> day = 30 ticks!) paired with affine root theta shift d(alpha) = <alpha, theta> in {-2,-1,0,1,2}
    # (ii) Nilpotent E9 drift per 30-tick day: m -> m + c(ring)!
    # Map each root to index 0..239:
    root_map = {tuple(np.rint(2 * r).astype(int)): idx for idx, r in enumerate(roots)}
    perm = [root_map[tuple(np.rint(2 * (W_mat @ r)).astype(int))] for r in roots]

    # Pick a closed loop / invariant mode vs an open affine coil:
    # Under affine E9 generator T9 = s_8 s_7 ... s_0 (including affine root a_8 = -theta, level shift delta m = <alpha, theta>):
    # At each tick t = 0, 1, 2, ..., track state |psi(t)> = (1/sqrt(K)) sum_{t=0}^{K-1} e^{-i omega t} |root(t), level(t)>
    # Project out `level`: rho_E8(r1, r2) = sum_m psi(r1, m) * conj(psi(r2, m))!
    # Compute rank, purity, von Neumann entropy S = -Tr(rho log rho), eigenvalues (weights), and period under day 30!
    def simulate_coil_projection(r_start_idx, n_ticks_total, delta_level_per_step):
        # Track amplitudes psi[root_idx, level]:
        # Evolve wavepacket |psi(t)> at rate exp(i * phase_step * t) over n_ticks_total ticks
        # along orbit r(t+1) = perm[r(t)], m(t+1) = m(t) + delta_level_per_step[r(t)]
        states = {}
        r = r_start_idx
        m_lvl = 0
        for t in range(n_ticks_total):
            key = (r, m_lvl)
            states[key] = states.get(key, 0.0 + 0.0j) + 1.0 / math.sqrt(n_ticks_total)
            r = perm[r]
            m_lvl += int(delta_level_per_step[r])

        # Build reduced density matrix rho_E8 over visited roots:
        visited_roots = sorted({rk for rk, _ in states.keys()})
        idx_map = {rk: i for i, rk in enumerate(visited_roots)}
        levels = sorted({mk for _, mk in states.keys()})
        Psi = np.zeros((len(visited_roots), len(levels)), dtype=np.complex128)
        lvl_map = {mk: j for j, mk in enumerate(levels)}
        for (rk, mk), amp in states.items():
            Psi[idx_map[rk], lvl_map[mk]] = amp
        # Normalize pure state:
        Psi /= np.linalg.norm(Psi)
        rho_E8 = Psi @ Psi.conj().T  # Tr_level(|Psi><Psi|)
        ev = np.sort(np.real(np.linalg.eigvalsh(rho_E8)))[::-1]
        ev = ev[ev > 1e-12]
        purity = float(np.sum(ev ** 2))
        entropy = float(-np.sum(ev * np.log(ev)))
        return {
            "n_visited_roots": len(visited_roots),
            "n_levels_spanned": len(levels),
            "rank": len(ev),
            "purity": purity,
            "entropy_nats": entropy,
            "max_weight": float(ev[0]),
            "min_weight": float(ev[-1]),
            "weights_flat_ratio_max_min": float(ev[0] / ev[-1]),
            "top_5_weights": [float(x) for x in ev[:5]],
        }

    # Case 1: Closed loop in (root, level) where cumulative shift per day (30 ticks) sums to 0 (no net drift)
    d_loop = np.zeros(240, dtype=int)
    # Even within a Coxeter orbit of 30, <r(t), theta> sums to 0 over a full Coxeter period (sum of Coxeter orbit = 0)!
    res_closed_1day = simulate_coil_projection(0, 30, dots)     # exact 1 day = 30 ticks
    res_closed_3days = simulate_coil_projection(0, 90, dots)    # 3 days on closed level loop!

    # Case 2: Open E9 coil where net shift per day != 0 (mimicking T9^30 drift, +1 level per day, or local hop drift):
    d_coil = dots.copy()
    # Add net 1-unit per-orbit drift at the affine root wrap boundary (when root visits index 0..7):
    d_coil[0] += 1
    res_coil_1day = simulate_coil_projection(0, 30, d_coil)
    res_coil_3days = simulate_coil_projection(0, 90, d_coil)
    res_coil_6days = simulate_coil_projection(0, 180, d_coil)

    return {
        "e8_roots": 240,
        "coxeter_order": 30,
        "closed_loop_1day_30": res_closed_1day,
        "closed_loop_3days_90": res_closed_3days,
        "open_coil_1day_30": res_coil_1day,
        "open_coil_3days_90": res_coil_3days,
        "open_coil_6days_180": res_coil_6days,
    }


def main():
    t0 = time.time()
    a_rows = [part_a_image_sum(L, kappa=0.08, m=0.002) for L in [400, 800, 1600]]
    b_res = part_b_e9_stack_projection()

    out = {"part_a_image_sum": a_rows, "part_b_e9_projection": b_res, "elapsed_s": time.time() - t0}
    (OUT_DIR / "results.json").write_text(json.dumps(out, indent=2))

    lines = [
        "=== T3(a) IMAGINARY-TIME IMAGE SUM (beta = 8 pi M = 2 pi / kappa) VS T1 & EXACT CONTROL ===",
        "  L    | Chart |G_img - G_ctrl| | Chart |G_T0 - G_ctrl| | Rindler |G_T1 - G_img| | Rindler |G_ctrl - G_img| | Boulware vs G_img",
        "-" * 125,
    ]
    for r in a_rows:
        lines.append(
            f"  {r['L']:4d} | {r['chart_img_vs_ctrl_err']:20.3e} | {r['chart_T0_vs_ctrl_err']:19.3e} | "
            f"{r['rindler_T1_vs_image_sum_err']:20.3e} | {r['rindler_ctrl_vs_image_sum_err']:22.3e} | "
            f"{r['rindler_boulware_vs_image_sum_err']:.3e}"
        )
    lines += [
        "",
        "=== T3(b) E9 STACK (root, level) -> E8 PROJECTION ===",
    ]
    for lbl in ("closed_loop_1day_30", "closed_loop_3days_90", "open_coil_1day_30", "open_coil_3days_90", "open_coil_6days_180"):
        d = b_res[lbl]
        lines.append(
            f"  {lbl:22s}: roots={d['n_visited_roots']:2d}, lvls={d['n_levels_spanned']:2d}, rank={d['rank']:2d}, "
            f"purity={d['purity']:.4f}, S={d['entropy_nats']:.4f}, w_max/w_min={d['weights_flat_ratio_max_min']:.3f}"
        )
    lines.append(f"\nElapsed: {out['elapsed_s']:.2f}s")
    txt = "\n".join(lines) + "\n"
    (OUT_DIR / "out.txt").write_text(txt)
    print(txt)


if __name__ == "__main__":
    main()
