#!/usr/bin/env python3
"""B13 TheHandedRings: Verify f=0 / N-only handed rings across W, H, and all 256 orientations; walk dispersion & MSD per day vs length-2 ring."""
import collections, json, sys, time
from pathlib import Path
import numpy as np

sys.dont_write_bytecode = True
ROOT = Path("<local-path>")
sys.path.insert(0, str(ROOT / "sims/batch9"))
sys.path.insert(0, str(ROOT / "sims/run1660"))
sys.path.insert(0, str(ROOT / "sims/run1803"))
import lib_batch9 as ln9
import lib1659 as L59
import lib03

HERE = Path(__file__).resolve().parent
T0 = time.time()
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True); OUT.append(s)

R = np.array(ln9.ROOTS, dtype=np.int64)
C = ln9.C8.astype(np.int64)
I8 = np.eye(8, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
def ip(u, v): return int(np.asarray(u) @ C @ np.asarray(v))
def refl(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C @ r)
def mpow(M, k):
    o = I8.copy()
    for _ in range(k): o = M @ o
    return o

theta = np.array(ln9.THETA8, dtype=np.int64)
alpha2 = I8[1]
W = ln9.W_MAT.astype(np.int64)
H = ln9.H0_MAT.astype(np.int64)
bA = np.array(ln9.B_A, dtype=np.int64)
LA = ln9.RA["labels"]; LB = ln9.RB["labels"]

def classify_rings(M, probe_vec, b_vec):
    pM = np.array([IDX[tuple((M @ r).tolist())] for r in R], dtype=np.int64)
    seen = set(); rows = []
    for i in range(240):
        if i in seen: continue
        orb = []; cur = i
        while cur not in seen:
            seen.add(cur); orb.append(cur); cur = int(pM[cur])
        L = len(orb)
        g = [ip(M @ R[x], probe_vec) for x in orb]
        f = ip(R[orb[0]], b_vec) if b_vec is not None else -30 * sum(g) // L
        is_P = any(all(g[(r - t) % L] == g[t] for t in range(L)) for r in range(L))
        is_N = any(all(g[(r - t) % L] == -g[t] for t in range(L)) for r in range(L))
        cls = "both(P&N)" if (is_P and is_N) else ("P-only" if is_P else ("N-only" if is_N else "neither"))
        # Cubic cross-correlation tau=1: sum_t g_t^2 g_{t+1} - g_{t+1}^2 g_t (antisym odd!)
        chi_cub = sum(g[t]**2 * g[(t+1)%L] - g[(t+1)%L]**2 * g[t] for t in range(L))
        rows.append(dict(ring=len(rows), L=L, f=f, g=g, P=is_P, N=is_N, cls=cls, chi_cub=chi_cub,
                         kindA=LA[orb[0]]["kind"], clsB=collections.Counter(LB[x]["cls"] for x in orb)))
    return rows

# ==============================================================================
# 1. Verify W (Reading A), H (Reading B), and all 256 orientations of W_ord
# ==============================================================================
say("=== 1. Handed Rings (f = 0 / N-only) across W, H, and all 256 E8 Orders ===")
rows_W = classify_rings(W, theta, bA)
say("W with theta (23 rings):")
say("  class counts:", dict(collections.Counter(r["cls"] for r in rows_W)))
say("  f == 0 vs class:", dict(collections.Counter((r["f"] == 0, r["cls"]) for r in rows_W)))
for r in rows_W:
    if r["cls"] == "N-only" or r["L"] == 2:
        say(f"    ring {r['ring']:2d} (L={r['L']}, {r['kindA']:12s}, f={r['f']:2d}, {r['cls']:9s}): g={r['g']}, chi_cub={r['chi_cub']}")

# H in Reading B: test H with alpha_2 (Reading B closing root), H with theta, and H with pushed g0 theta:
bB = np.array([int(x) for x in ln9.B_A], dtype=np.int64) # wait: find fixed vector of H!
# Actually sum_t <H^t r, alpha_2> * (-30/L)? Use probe alpha_2, theta, and H_0-conjugate:
rows_H_a2 = classify_rings(H, alpha2, None)
rows_H_th = classify_rings(H, theta, None)
say("\nH with alpha_2 (CRY-1113 closing root in B):", dict(collections.Counter(r["cls"] for r in rows_H_a2)))
say("  (f_probe==0, cls):", dict(collections.Counter((r["f"]==0, r["cls"]) for r in rows_H_a2)))
say("H with theta:", dict(collections.Counter((r["f"]==0, r["cls"]) for r in rows_H_th)))
for r in rows_H_th:
    if not r["P"]:
        say(f"    H+theta non-P ring {r['ring']:2d} (L={r['L']}, f={r['f']}, {r['cls']}): g={r['g']}, chi_cub={r['chi_cub']}, clsB={dict(r['clsB'])}")

# All 256 E8 orientations W_ord with theta AND with their own 256 closing roots:
e8_nodes = list(range(0, 9))
e8_simple = {k: I8[k - 1] for k in range(1, 9)}; e8_simple[0] = -theta
e8_edges = [(i, j) for i in e8_nodes for j in e8_nodes if i < j and ip(e8_simple[i], e8_simple[j]) == -1]
ord_stats_theta = collections.Counter()
f0_eq_N_all256 = 0
for bits in range(256):
    before = {x: set() for x in e8_nodes}
    for e, (i, j) in enumerate(e8_edges):
        if (bits >> e) & 1: before[j].add(i)
        else: before[i].add(j)
    ord_l = []; placed = set()
    while len(ord_l) < 9:
        for x in e8_nodes:
            if x not in placed and before[x] <= placed: ord_l.append(x); placed.add(x); break
    M = I8.copy()
    for k in ord_l: M = refl(e8_simple[k]) @ M
    rr = classify_rings(M, theta, None)
    sig = tuple(sorted(collections.Counter((r["f"] == 0, r["cls"]) for r in rr).items()))
    ord_stats_theta[sig] += 1
    # Check if every N-only ring has f == 0 AND f == 0 iff (N-only or both):
    if all((r["f"] == 0) == (r["cls"] in ("N-only", "both(P&N)")) for r in rr):
        f0_eq_N_all256 += 1
say(f"\nAcross ALL 256 E8 orientations (with probe=theta): (f==0) <=> (N-only or both(P&N)) holds in {f0_eq_N_all256}/256 orders!")
for sig, cnt in ord_stats_theta.items():
    say(f"  {cnt:3d} orders: {dict(sig)}")

RES["rows_W_summary"] = {str((r["f"]==0, r["cls"])): sum(1 for x in rows_W if (x["f"]==0)==(r["f"]==0) and x["cls"]==r["cls"]) for r in rows_W}
RES["f0_eq_N_all256"] = f0_eq_N_all256
RES["ord256_sigs"] = {str(k): v for k, v in ord_stats_theta.items()}

# ==============================================================================
# 2. Walk dispersion E(q) and Mean Squared Displacement MSD(T) for f=0 rings
# ==============================================================================
say("\n=== 2. Walk Dispersion & MSD per Day: Singlet (L=5) & Gluon (L=3) vs Light W (L=2) ===")
S8, Rev, X16 = L59.S8, L59.Rev, lib03.X16
Lq, Rq = L59.L, L59.R
def Uh(k, G_):
    return Rev @ L59.blk(L59.A_(np.asarray(k, float), G_), L59.B_(np.asarray(k, float), G_)) @ S8
def blkd(a, b):
    Z = np.zeros((8, 8), dtype=complex); return np.block([[a, Z], [Z, b]])
def dayW(seq, q, m0=0.0):
    Mm = np.cos(m0) * np.eye(16) - 1j * np.sin(m0) * X16
    P = np.eye(16, dtype=complex)
    for g in seq:
        UL = Uh(g * q, Lq); URlag = S8 @ Uh(g * q, Rq) @ S8
        P = Mm @ blkd(UL, URlag) @ P
    return P

# Inspect small-q effective Hamiltonian H_eff(q) = i logm(Day(q)) / L? Compare eigenvalues theta_j(q) / L vs q along [1,0,0] and [1,1,1]:
test_rings = [
    ("W_boson (L=2, +,-)", rows_W[22]["g"], 2),
    ("Gluon   (L=3, +,0,-)", rows_W[20]["g"], 3),
    ("Singlet (L=5, +,-,0,0,0)", rows_W[12]["g"], 5),
    ("Q       (L=30, f=1, f!=0)", rows_W[7]["g"], 30),
]

for m0 in (0.0, 0.3):
    say(f"\n--- Dispersion at m = {m0} ---")
    for label, seq, L_ in test_rings:
        D0 = dayW(seq, np.array([0., 0., 0.]), m0)
        # Look at small q = lam * d_hat along x=[1,0,0] and [1,1,1]/sqrt(3):
        ev0 = np.angle(np.linalg.eigvals(D0))
        lines_q = []
        for qhat_nm, dvec in [("x", np.array([1.,0.,0.])), ("xyz", np.array([1.,1.,1.])/np.sqrt(3.0))]:
            deltas = {}
            for lam in (0.01, 0.02, 0.04):
                Dq = dayW(seq, lam * dvec, m0)
                # Shift from D0 eigenvalues (sorted phase difference mod 2pi):
                evq = np.sort(np.angle(np.linalg.eigvals(Dq)))
                ev0s = np.sort(ev0)
                # Compare Frobenius ||Dq - D0|| and max eigenvalue shift:
                diff_op = float(np.linalg.norm(Dq - D0))
                # Distance of eigvals matching nearest mod 2pi:
                eigs_q = np.linalg.eigvals(Dq); eigs_0 = np.linalg.eigvals(D0)
                from scipy.optimize import linear_sum_assignment
                cost = np.abs(eigs_q[:, None] - eigs_0[None, :])**2
                ri, ci = linear_sum_assignment(cost)
                dtheta = np.max(np.abs(np.angle(eigs_q[ri] / eigs_0[ci])))
                deltas[lam] = (float(dtheta), diff_op)
            r1 = deltas[0.02][0] / max(1e-15, deltas[0.01][0])
            r2 = deltas[0.04][0] / max(1e-15, deltas[0.02][0])
            lines_q.append(f"{qhat_nm}: dtheta(0.01)={deltas[0.01][0]:.3e}, ratios(2x)={r1:.2f},{r2:.2f}, ||D-D0||(0.01)={deltas[0.01][1]:.3e}")
        say(f"  {label:26s}: " + " | ".join(lines_q))

# Real-space 3D/1D lattice wavepacket simulation along x-axis (1D Fourier k_x -> x) over D days!
# Put packet localized at x=0 (width sigma_x=2.0 in real space, Nx=128 periodic box) & measure <x^2(T)> after T days!
say("\n--- Exact Spatial Spreading <x^2(N_days)> of a Localized Packet (Nx=128, sigma_x=2) ---")
Nx = 128
xs = np.arange(Nx); xs_c = np.where(xs <= Nx//2, xs, xs - Nx).astype(float)
kx_vals = 2.0 * np.pi * np.fft.fftfreq(Nx)
psi0_x = np.exp(-0.5 * (xs_c / 2.0)**2)
psi0_x /= np.linalg.norm(psi0_x)
# Distribute evenly or pick random internal 16-spinor:
rng = np.random.default_rng(13)
spinor0 = rng.normal(size=16) + 1j * rng.normal(size=16)
spinor0 /= np.linalg.norm(spinor0)
psi0_k = np.fft.fft(psi0_x)[:, None] * spinor0[None, :]  # Nx x 16
x2_0 = float(np.sum((xs_c**2) * (np.abs(np.fft.ifft(psi0_k, axis=0))**2).sum(axis=1)))

RES["msd"] = {}
for m0 in (0.0, 0.3):
    say(f"  [m = {m0}] (initial <x^2(0)> = {x2_0:.4f}):")
    RES["msd"][str(m0)] = {}
    for label, seq, L_ in test_rings:
        D_k = np.array([dayW(seq, np.array([kx, 0.0, 0.0]), m0) for kx in kx_vals]) # Nx x 16 x 16
        # Measure at n_days = 1, 2, 5, 10, 20, 40 (note 1 day here = 30 ticks = (30//L_) ring cycles!):
        n_rep = 30 // L_
        D_day_k = np.array([np.linalg.matrix_power(Dk, n_rep) for Dk in D_k])
        msd_list = []
        state_k = psi0_k.copy()
        cur_day = 0
        for target_d in (1, 2, 5, 10, 20, 40):
            while cur_day < target_d:
                state_k = np.einsum("kij,kj->ki", D_day_k, state_k)
                cur_day += 1
            state_x = np.fft.ifft(state_k, axis=0)
            prob_x = np.sum(np.abs(state_x)**2, axis=1)
            prob_x /= prob_x.sum()
            x2 = float(np.sum((xs_c**2) * prob_x)) - x2_0
            x1 = float(np.sum(xs_c * prob_x))
            msd_list.append((target_d, x1, x2))
        # Fit log(x2)/log(T) between T=10 and T=40:
        slope = np.log(max(1e-12, msd_list[-1][2]) / max(1e-12, msd_list[-3][2])) / np.log(40.0 / 10.0) if msd_list[-1][2] > 1e-10 else 0.0
        say(f"    {label:26s}: <x>(40d)={msd_list[-1][1]:+.3f}, d<x^2>(1,10,20,40d)=({msd_list[0][2]:.3e}, {msd_list[3][2]:.3e}, {msd_list[4][2]:.3e}, {msd_list[5][2]:.3e}), power alpha(T^alpha)={slope:.2f}")
        RES["msd"][str(m0)][label] = dict(msd=msd_list, slope=float(slope))

json.dump(RES, open(HERE / "results.json", "w"), indent=1, default=str)
(HERE / "out.txt").write_text("\n".join(OUT))
say(f"\nDone in {time.time() - T0:.1f}s")
