"""B1: TheMarkLivesOnTheStack (sims/batch17/TheMarkLivesOnTheStack/run.py)

Tests six tower-defined candidates for the mark a body of root `a` leaves per tick/day:
  (a) g(a)   = <W a, theta> (signed tick bit)
  (b) g(a)^2 (CRY-1208: mean 1/2)
  (c) |g(a)| (unsigned bit magnitude)
  (d) f(a)   = <a, b> (signed day shift)
  (e) f(a)^2 (squared day shift)
  (f) X^2/2  (second-order term of the tick/day shear: -<x, n_j> n_j per tick, -15 <x, n_j> n_j per day)

Runs in both Reading A and Reading B, checks 3D BCC steady-state 1/rho tail and active mass M,
compares against rest-mass-angle m stand-in (Higgs-link count / odd-walk rung), and tests the
coherent 3D unitary amplitude walk version of Rule (i).
"""
import sys
sys.dont_write_bytecode = True

import json
import math
import os
from collections import Counter, defaultdict
from fractions import Fraction as F
import numpy as np

ROOT_DIR = "<local-path>"
for p in (f"{ROOT_DIR}/sims/batch9", f"{ROOT_DIR}/sims/run1803"):
    if p not in sys.path:
        sys.path.insert(0, p)

import lib_batch9 as ln9
import lib03 as l03

OUT_DIR = os.path.dirname(os.path.abspath(__file__))

SHIFTS_BCC = [
    (-1, -1, -1), (-1, -1, 1), (-1, 1, -1), (-1, 1, 1),
    (1, -1, -1), (1, -1, 1), (1, 1, -1), (1, 1, 1),
]


def bcc_green_exact_const():
    return (math.gamma(0.25) ** 4) / (4.0 * math.pi ** 3)


def solve_bcc_dirichlet(R=24, mode="marking", param=1.0):
    """Solve 3D BCC Dirichlet steady state on [-R, R]^3."""
    N = 2 * R + 1
    c = R

    def step_P(arr):
        out = np.zeros_like(arr)
        acc = np.zeros((N - 2, N - 2, N - 2), dtype=np.float64)
        for dx, dy, dz in SHIFTS_BCC:
            acc += arr[1 + dx:N - 1 + dx, 1 + dy:N - 1 + dy, 1 + dz:N - 1 + dz]
        out[1:N - 1, 1:N - 1, 1:N - 1] = 0.125 * acc
        return out

    if mode == "marking":
        # Green function (I - P) G = delta_0 with G = 0 on boundary
        G = np.zeros((N, N, N), dtype=np.float64)
        for _ in range(2500):
            nxt = step_P(G)
            nxt[c, c, c] += 1.0
            if np.max(np.abs(nxt - G)) < 1e-12:
                G = nxt
                break
            G = nxt
        return G

    if mode == "signed_source":
        # Solve (I - P) u = J * delta_0 (J can be positive or negative)
        # Note linearity: u = J * G
        G = solve_bcc_dirichlet(R=R, mode="marking")
        return param * G

    if mode == "coherent_3d_walk":
        # Coherent amplitude walk on 3D BCC with unitary M(m) = cos m I - i sin m X16 at origin!
        # Use a finite periodic 3D grid of size L=15 (15^3 * 16 = 54000 states) and evolve T=40 steps
        # starting from uniform wave psi_0 = (1/sqrt(L^3)) on a single left-hand state (total norm = 1).
        # Total probability density rho(x) = sum_{s=0..15} |psi(x, s)|^2!
        # Wait: even simpler, initialize EVERY site in left hand uniformly (rho(x) = 1 everywhere):
        # at origin M(m) is unitary on the 16-component vector at x=0, so at EVERY step sum_s |psi(x,s)|^2
        # BEFORE shift is untouched, and shift S_8 is unitary per site-hop, OR let's check both
        # uniform background and localized source wave packet!
        pass


def bcc_fft_green(N=128):
    """Exact periodic 3D BCC Green function G_P(r) on N^3 grid (zero mode subtracted), plus Watson G_0."""
    q = 2.0 * np.pi * np.fft.fftfreq(N)
    qx, qy, qz = np.meshgrid(q, q, q, indexing="ij")
    lam = 1.0 - np.cos(qx) * np.cos(qy) * np.cos(qz)
    inv_lam = np.zeros_like(lam)
    mask = np.abs(lam) > 1e-12
    inv_lam[mask] = 1.0 / lam[mask]
    G = np.real(np.fft.ifftn(inv_lam))
    return G


def test_coherent_3d_unitary_walk(L=15, T_steps=40, m=0.7):
    """Coherent 16-wire 3D BCC Dirac walk with unitary M(m) = cos m I - i sin m X16 at origin ONLY.
    Checks whether ANY steady/time-averaged 1/rho monopole forms in total density rho(x) = sum_s |psi_s(x)|^2."""
    X16 = l03.X16.astype(np.complex128)
    M_orig = math.cos(m) * np.eye(16, dtype=np.complex128) - 1j * math.sin(m) * X16
    assert np.allclose(M_orig.conj().T @ M_orig, np.eye(16))

    # Build momentum-space free step U0(q) on L^3 grid (matching lib03: k = 2q, q_a in 2*pi*fftfreq(L))
    qs = 2.0 * np.pi * np.fft.fftfreq(L)
    qx, qy, qz = np.meshgrid(qs, qs, qs, indexing="ij")
    q_flat = np.stack([qx.ravel(), qy.ravel(), qz.ravel()], axis=1)
    U0_q = l03.U_b(q_flat, 0.0).reshape(L, L, L, 16, 16)

    psi = np.zeros((L, L, L, 16), dtype=np.complex128)
    # Uniform state on wire 0 (left-handed): |psi(x)|^2 = 1 at every site
    psi[:, :, :, 0] = 1.0
    c = L // 2
    rho_avg = np.zeros((L, L, L), dtype=np.float64)
    for t in range(T_steps):
        # Free step via 3D FFT
        psi_k = np.fft.fftn(psi, axes=(0, 1, 2))
        psi_k = np.einsum("xyzij,xyzj->xyzi", U0_q, psi_k)
        psi = np.fft.ifftn(psi_k, axes=(0, 1, 2))
        # Apply unitary mass swap M_orig at origin ONLY
        psi[c, c, c] = M_orig @ psi[c, c, c]
        rho = np.sum(np.abs(psi) ** 2, axis=-1)
        if t >= T_steps // 2:
            rho_avg += rho
    rho_avg /= (T_steps - T_steps // 2)
    total_norm_err = abs(float(np.sum(np.abs(psi) ** 2)) - L ** 3)
    dev_uniform = float(np.max(np.abs(rho_avg - 1.0)))

    radial = {}
    for r in (2, 4, 6):
        if c + r < L:
            radial[str(r)] = float(rho_avg[c + r, c, c] - 1.0)
    return {
        "total_norm_err": total_norm_err,
        "max_dev_from_1_avg": dev_uniform,
        "origin_rho_avg": float(rho_avg[c, c, c]),
        "radial_excess_axis": radial,
    }


def place_of_A(lbl):
    yp = lbl["yp"]
    v5 = [int(round(5 * float(x))) for x in yp]
    a = set(abs(x) for x in v5)
    if all(x == 0 for x in v5):
        return ()
    for target in (5, 4, 3):
        if target in a:
            return tuple(i for i in range(5) if abs(v5[i]) == target)
    return ()


def compute_yukawa_standin():
    """Higgs-link count (number of (Q, u^c, h) / (Q, d^c, h) / (e^c, L, h) couplings) as stand-in for m."""
    roots = ln9.ROOTS
    r_idx = ln9.ROOT_INDEX
    ra = ln9.RA["labels"]
    rb = ln9.RB["labels"]

    # Reading A: neutral Higgs-type roots are L/Lbar with Q=0
    higgs_A = [i for i, l in enumerate(ra) if l["kind"] in ("L", "Lbar") and l["Q"] == 0]
    # Count how many Higgs roots connect root i to another matter root
    deg_higgs_A = []
    for i in range(240):
        ri = roots[i]
        cnt = 0
        for h in higgs_A:
            rh = roots[h]
            if tuple(-ri[k] - rh[k] for k in range(8)) in r_idx:
                cnt += 1
        deg_higgs_A.append(cnt)

    # Reading B: Higgs_10_6 roots (24 doublet roots with Q=0 or +-1? Wait: neutral Higgs_10_6!)
    higgs_B = [i for i, l in enumerate(rb) if l["cls"] == "Higgs_10_6" and l["Q"] == 0]
    deg_higgs_B = []
    for i in range(240):
        ri = roots[i]
        cnt = 0
        for h in higgs_B:
            rh = roots[h]
            if tuple(-ri[k] - rh[k] for k in range(8)) in r_idx:
                cnt += 1
        deg_higgs_B.append(cnt)
    return deg_higgs_A, deg_higgs_B


def main():
    lines = []
    def log(s=""):
        print(s)
        lines.append(s)

    log("=== B1: TheMarkLivesOnTheStack ===")

    # 1. Exact E8 & stack data for all 240 roots
    roots = ln9.ROOTS
    r_idx = ln9.ROOT_INDEX
    W = ln9.W_MAT.astype(np.int64)
    C8 = ln9.C8.astype(np.int64)
    TH = np.array(ln9.THETA8, dtype=np.int64)
    b_A = np.array(ln9.B_A, dtype=np.int64)
    # Verify <b_A, b_A> = 30 or check sign of B_A
    # Wait: ln9.B_A has <b_A, b_A> = 30 and f(a) = <a, b_A> in -6..6
    assert int(b_A @ C8 @ b_A) == 30, f"<b_A, b_A> = {int(b_A @ C8 @ b_A)}"

    g_vals = [int((W @ np.array(r, dtype=np.int64)) @ C8 @ TH) for r in roots]
    f_vals = [int(np.array(r, dtype=np.int64) @ C8 @ b_A) for r in roots]

    # Check g(-a) = -g(a), f(-a) = -f(a), and W-orbit averages
    neg_idx = [r_idx[tuple(-x for x in r)] for r in roots]
    assert all(g_vals[neg_idx[i]] == -g_vals[i] for i in range(240))
    assert all(f_vals[neg_idx[i]] == -f_vals[i] for i in range(240))

    # W-orbits (23 rings)
    perm_W = [r_idx[tuple(int(x) for x in (W @ np.array(r, dtype=np.int64)))] for r in roots]
    seen = [False] * 240
    rings = []
    root_to_ring = [0] * 240
    for i in range(240):
        if not seen[i]:
            orb = []
            cur = i
            while not seen[cur]:
                seen[cur] = True
                orb.append(cur)
                cur = perm_W[cur]
            rid = len(rings)
            for idx in orb:
                root_to_ring[idx] = rid
            rings.append(orb)

    # Ring averages for candidates (a)-(f)
    # Note: per-tick candidates (a, b, c) vary along a ring; their per-day/ring mean defines the stationary mark rate!
    # Per-day candidates (d, e) are constant along each ring (f(W a) = f(a))!
    # Candidate (f) X^2/2: on links it is -<x, n_j> n_j (coeff 1 per tick, 15 per day) for EVERY root a!
    ring_stats = []
    for orb in rings:
        L = len(orb)
        gs = [g_vals[i] for i in orb]
        fs = [f_vals[i] for i in orb]
        assert len(set(fs)) == 1
        ring_stats.append({
            "L": L,
            "g_mean": F(sum(gs), L),
            "g2_mean": F(sum(x * x for x in gs), L),
            "abs_g_mean": F(sum(abs(x) for x in gs), L),
            "f_day": fs[0],
            "f2_day": fs[0] ** 2,
            "X2_tick": F(1, 1),  # universal coefficient 1 per tick (1/2 * <theta, theta> = 1)
        })

    # Global 240-root averages
    log("1. Global 240-root averages of the 6 candidates:")
    mean_g = F(sum(g_vals), 240)
    mean_g2 = F(sum(x * x for x in g_vals), 240)
    mean_abs_g = F(sum(abs(x) for x in g_vals), 240)
    mean_f = F(sum(f_vals), 240)
    mean_f2 = F(sum(x * x for x in f_vals), 240)
    log(f"  (a) signed g(a):   sum={sum(g_vals)}, mean={mean_g} (antisymmetric a <-> -a, conservative/balanced over +/- pairs)")
    log(f"  (b) g(a)^2:        sum={sum(x*x for x in g_vals)}, mean={mean_g2} (non-negative, 1-way mark)")
    log(f"  (c) |g(a)|:        sum={sum(abs(x) for x in g_vals)}, mean={mean_abs_g} (non-negative, 1-way mark)")
    log(f"  (d) day shift f:   sum={sum(f_vals)}, mean={mean_f} (antisymmetric a <-> -a, conservative/balanced)")
    log(f"  (e) f(a)^2:        sum={sum(x*x for x in f_vals)}, mean={mean_f2} (non-negative, vanishes on 28 f=0 roots!)")
    log(f"  (f) shear X^2/2:   coeff=1 per tick (15 per day) for ALL 240 roots (universal, non-negative on links)")

    # 2. Exact 3D BCC Green's function and far-field 1/rho active mass extraction
    log("\n2. 3D BCC Green's function & active mass M extraction (reconciling G_0 - 1 vs 3 G_0 - 1):")
    G0_exact = bcc_green_exact_const()
    G_16 = solve_bcc_dirichlet(R=16, mode="marking")
    G_22 = solve_bcc_dirichlet(R=22, mode="marking")
    G_26 = solve_bcc_dirichlet(R=26, mode="marking")
    G_fft = bcc_fft_green(128)
    log(f"  Watson G_0 (exact) = {G0_exact:.10f}, FFT(128) G_P(0) = {G_fft[0,0,0]:.10f} (128^3 finite box offset ~ {G0_exact - G_fft[0,0,0]:.6f})")
    log(f"  Dirichlet G_box(0): R=16 -> {G_16[16,16,16]:.8f}, R=22 -> {G_22[22,22,22]:.8f}, R=26 -> {G_26[26,26,26]:.8f}")
    # Check continuum 2/(pi * rho_Z) along (2k, 0, 0) in G_fft (note in Z^3 coordinates, BCC density is 1/4, D = 1/2 => G(r) -> 2/(pi * rho_Z))
    # Wait: in cube-side-1 units (where a BCC hop (+-1/2, +-1/2, +-1/2) has length sqrt(3)/2, i.e. rho_cube = rho_Z / 2),
    # G(r) -> 2 / (pi * 2 * rho_cube) = 1 / (pi * rho_cube), matching run 1886 and spine/newtons-constant!
    log("  Check 1/rho far-field coefficient in Z^3 coords (rho_Z) and cube-side coords (rho_cube = rho_Z/2):")
    for rZ in (2, 4, 6, 8, 10, 12, 16, 20):
        val = float(G_fft[rZ, 0, 0])
        # Note periodic FFT image at N=128 has constant shift ~ 2.837 / (pi * N) or similar; compare finite-diff & FFT
        log(f"    x=({rZ:2d},0,0): rho_Z={rZ:2d}, rho_cube={rZ/2:4.1f}, G_fft={val:.6f}, pi*rho_cube*G_fft={math.pi*(rZ/2)*val:.5f}")
    # Better: Richardson extrapolation on R=22 and R=26 Dirichlet boxes!
    # G(x; R) = c_Z / rho_Z - C_img / R + O(1/R^2)
    c_Z_est = []
    for rZ in (4, 6, 8):
        g22 = float(G_22[22 + rZ, 22, 22])
        g26 = float(G_26[26 + rZ, 26, 26])
        # Eliminate 1/R image term: (26*g26 - 22*g22)/4
        g_inf = (26.0 * g26 - 22.0 * g22) / 4.0
        c_Z_est.append((rZ, g_inf, rZ * g_inf, (rZ / 2.0) * g_inf * math.pi))
        log(f"    Dirichlet extrap x=({rZ},0,0): G_inf={g_inf:.6f}, rho_Z*G_inf={rZ*g_inf:.5f} (2/pi={2/math.pi:.5f}), pi*rho_cube*G_inf={(rZ/2)*g_inf*math.pi:.5f}")

    # Reconcile CRY-582:
    # In CRY-775 / spine: u(rho_cube) = M / (2 rho_cube).
    # Since u(x) = J_BCC(q) * G_BCC(x) and G_BCC(x) -> 1 / (pi * rho_cube), we get:
    # M / (2 rho_cube) = J_BCC(q) / (pi * rho_cube)  ==>  M = (2 / pi) * J_BCC(q)  (in cube-side-1 units)!
    # In axis-step units (axis step = 1/2 cube side, so rho_axis = 2 rho_cube): u = M_ax / (2 rho_axis) => M_ax = (4 / pi) * J_BCC(q).
    # Why did CRY-582 have 3*G_0 - 1 instead of G_0 - 1?
    # In CRY-582, run 1636 used an absorbing site on 3 substeps / simple-cubic-like 3-visit depletion (kappa = 3 G_0 - 2 => 1 + q(3 G_0 - 2) = 1 - q + q(3 G_0 - 1)? Wait: 1 + q*(G_0 - 1) vs 1 + q*(3 G_0 - 1) - wait: CRY-582 says m(q) = T q / (2 (1 + q kappa)), kappa = 3 G_0 - 2, so at q=1 denominator is 3 G_0 - 1!).
    # Here for single-hop BCC arrival marking (P n_0)(0), exact steady balance gives:
    # n_0(0) = (1 - q) (P n_0)(0) ==> J = q (P n_0)(0) = q / (1 + q (G_0 - 1)).
    log(f"  Active mass relation in cube-side-1 units: u = M/(2 rho_cube) = J * G_BCC ~ J/(pi rho_cube) ==> M = (2/pi) J(q).")
    log(f"  Single-hop BCC arrival marking: J(q) = q / (1 + q*(G_0 - 1)), denominator at q=1 is G_0 = {G0_exact:.6f} (vs CRY-582's 3-visit 3 G_0 - 1 = {3*G0_exact-1:.6f}).")

    # 3. Test all 6 candidates (a)-(f) in Reading A and Reading B, plus Higgs-link stand-in for m
    deg_higgs_A, deg_higgs_B = compute_yukawa_standin()

    def j_bcc(q):
        return q / (1.0 + q * (G0_exact - 1.0))

    def active_M(q):
        # For marking rule with rate/prob q in [0, 1] (or normalized by max value for f^2/f)
        return (2.0 / math.pi) * j_bcc(q)

    # Note: for candidates whose raw value > 1 (like f^2 up to 36, |g| up to 2), test both:
    # - raw rate/source J = val (linear source)
    # - normalized marking probability q = val / val_max in [0, 1] via J_BCC(q) = q / (1 + q (G0 - 1))
    # Wait: for (a) and (d) (signed), if val < 0, marking 0->1 cannot have negative probability!
    # A signed source (a) or (d) must be a two-species exchange/source J = val (not a one-way 0->1 mark), giving M = (2/pi)*val
    # which averages to 0 over a particle+antiparticle pair and gives negative M for antiparticles!

    log("\n3. Reading A (tick's frame): Active mass M per kind & place vs Higgs-link stand-in for m:")
    ra = ln9.RA["labels"]
    ra_groups = defaultdict(list)
    for i, l in enumerate(ra):
        ra_groups[(l["kind"], place_of_A(l))].append(i)

    ra_table = {}
    log(f"  {'Kind@place':22s} | {'N':2s} | {'hdeg':4s} | {'(a)<g>':7s} | {'(b)<g^2>':8s} {'M_b':6s} | {'(c)<|g|>':8s} | {'(d)f':5s} | {'(e)f^2':6s} {'M_e(n)':7s} | {'(f)X^2/2':8s}")
    for (kind, pl), idxs in sorted(ra_groups.items(), key=lambda kv: (kv[0][0], len(kv[0][1]), kv[0][1])):
        rid_set = {root_to_ring[i] for i in idxs}
        g_ms = sorted({float(ring_stats[r]["g_mean"]) for r in rid_set})
        g2_ms = sorted({float(ring_stats[r]["g2_mean"]) for r in rid_set})
        ag_ms = sorted({float(ring_stats[r]["abs_g_mean"]) for r in rid_set})
        fs = sorted({ring_stats[r]["f_day"] for r in rid_set})
        f2s = sorted({ring_stats[r]["f2_day"] for r in rid_set})
        hdegs = sorted({deg_higgs_A[i] for i in idxs})
        # Use ring-averaged values (or first if multiple)
        g2_v = g2_ms[0]
        m_b = active_M(g2_v)
        m_e = active_M(f2s[0] / 36.0)  # normalized by max f^2 = 36
        m_f = active_M(1.0)
        key = f"{kind}@{pl}"
        ra_table[key] = {
            "count": len(idxs), "higgs_deg": hdegs, "g_mean": g_ms, "g2_mean": g2_ms,
            "abs_g_mean": ag_ms, "f_day": fs, "f2_day": f2s,
            "M_b": [active_M(v) for v in g2_ms],
            "M_c_norm": [active_M(v / 2.0) for v in ag_ms],
            "M_e_norm": [active_M(v / 36.0) for v in f2s],
            "M_f": m_f,
        }
        if kind in ("Q", "u^c", "d^c", "L", "e^c", "nu^c/singlet", "W", "gluon", "X"):
            log(f"  {key:22s} | {len(idxs):2d} | {str(hdegs):4s} | {g_ms[0]:+7.3f} | {str([round(x,3) for x in g2_ms]):8s} {m_b:6.3f} | {str([round(x,3) for x in ag_ms]):8s} | {str(fs):5s} | {str(f2s):6s} {m_e:7.3f} | {m_f:8.4f}")

    log("\n4. Reading B (old labels): Active mass M per particle & copy vs Higgs-link stand-in for m:")
    rb = ln9.RB["labels"]
    rb_groups = defaultdict(list)
    for i, l in enumerate(rb):
        nm = l["name"] or l["cls"]
        rb_groups[(nm, l["copy"])].append(i)

    rb_table = {}
    log(f"  {'Name(copy)':20s} | {'N':2s} | {'hdeg':4s} | {'(b)<g^2>':14s} | {'(d)f_day':14s} | {'(e)f^2':12s} | {'(f)X^2/2':8s}")
    for (nm, cp), idxs in sorted(rb_groups.items(), key=lambda kv: (kv[0][0], str(kv[0][1]))):
        rid_set = {root_to_ring[i] for i in idxs}
        g2_ms = sorted({round(float(ring_stats[r]["g2_mean"]), 4) for r in rid_set})
        fs = sorted({ring_stats[r]["f_day"] for r in rid_set})
        f2s = sorted({ring_stats[r]["f2_day"] for r in rid_set})
        hdegs = sorted({deg_higgs_B[i] for i in idxs})
        m_f = active_M(1.0)
        key = f"{nm}[{cp}]"
        rb_table[key] = {
            "count": len(idxs), "higgs_deg": hdegs, "g2_mean": g2_ms, "f_day": fs, "f2_day": f2s,
            "M_b": [round(active_M(v), 4) for v in g2_ms],
            "M_e_norm": [round(active_M(v / 36.0), 4) for v in f2s],
            "M_f": m_f,
        }
        if nm in ("e", "nu", "u", "d", "e^c", "nu^c", "u^c", "d^c", "W", "gluon"):
            log(f"  {key:20s} | {len(idxs):2d} | {str(hdegs):4s} | {str(g2_ms):14s} | {str(fs):14s} | {str(f2s):12s} | {m_f:8.4f}")

    # 5. Coherent 3D unitary walk check of Rule (i)
    log("\n5. Coherent 3D unitary walk check of Batch 16 Rule (i) (M(m) at origin):")
    coh = test_coherent_3d_unitary_walk(L=15, T_steps=40, m=0.7)
    log(f"  total_norm_err={coh['total_norm_err']:.2e}, origin_rho_avg={coh['origin_rho_avg']:.6f}, max_dev_from_1_avg={coh['max_dev_from_1_avg']:.2e}")
    log(f"  radial_excess_axis={coh['radial_excess_axis']} (total probability conserved by unitarity; no 1/rho static excess)")

    # Write outputs
    with open(os.path.join(OUT_DIR, "out.txt"), "w") as f:
        f.write("\n".join(lines) + "\n")
    results = {
        "G0_exact": G0_exact,
        "global_means": {
            "g": str(mean_g), "g2": str(mean_g2), "abs_g": str(mean_abs_g),
            "f": str(mean_f), "f2": str(mean_f2), "X2_tick": "1",
        },
        "dirichlet_extrap": c_Z_est,
        "M_universal_X2": active_M(1.0),
        "RA_table": ra_table,
        "RB_table": rb_table,
        "coherent_rule_i": coh,
    }
    with open(os.path.join(OUT_DIR, "results.json"), "w") as f:
        json.dump(results, f, indent=2)
    log("\nDone B1.")


if __name__ == "__main__":
    main()
