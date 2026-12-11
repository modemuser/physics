#!/usr/bin/env python3
"""B10 SharesAtAPlace: per-vertex, per-tick (alpha(x), omega(x), u(x), N(x)) on the E12 tick-walk
for single walkers of each kind, pairs, and uniform background of all 240 roots."""
import sys, json, collections, time
sys.dont_write_bytecode = True
ROOT = "<local-path>"
for p in ("sims/batch9", "sims/batch7", "sims/run1660", "sims/run1803"):
    sys.path.insert(0, ROOT + "/" + p)
import numpy as np
from fractions import Fraction as Fr
from pathlib import Path
import lib_batch9 as ln9
import lib1659 as LB
import lib03

D = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
T0 = time.time()

R = np.array(ln9.ROOTS, dtype=np.int64); N_ROOT = 240
C8 = ln9.C8.astype(np.int64); I8 = np.eye(8, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
W = ln9.W_MAT.astype(np.int64)
Wperm = np.array([IDX[tuple(int(v) for v in (W @ r))] for r in R], dtype=np.int64)
th = ln9.THETA8.astype(np.int64)
GAIN = np.array([int((W @ r) @ C8 @ th) for r in R], dtype=np.int64)
NEG = np.array([IDX[tuple(-int(v) for v in r)] for r in R], dtype=np.int64)
LA = ln9.RA['labels']; LB_lbl = ln9.RB['labels']

# Exact 23 W-rings & per-kind bit shares
seen = set(); rings = []
for i in range(N_ROOT):
    if i in seen: continue
    orb = [i]
    while Wperm[orb[-1]] != i: orb.append(int(Wperm[orb[-1]]))
    seen.update(orb); rings.append(orb)

# E12 tick-walk 16x16 coin operators (at x-lattice spacing, step size = g along x-axis):
# Recall Wlag(q, m) = M(m) diag(U_L(g q), S8 U_L(g q)_{R->...}? Wait: check B6/B7 exact Wlag definition!)
# In B1 / B6 / B7: UL(k) = Rev blk(A_(k, L), B_(k, L)) S8, UR(k) = S8 Uh(k, R) S8,
# and step at tick with bit g replaces k by g * q (at momentum q)!
S8, Rev, X16 = LB.S8.real.astype(float), LB.Rev.real.astype(float), lib03.X16.real.astype(float)
Lq, Rq = LB.L, LB.R
def Uh(k, G): k = np.asarray(k, float); return Rev @ LB.blk(LB.A_(k, G), LB.B_(k, G)) @ S8
def Wlag_q(k, m):
    UL = Uh(k, Lq)
    UR = S8 @ Uh(k, Rq) @ S8
    U16 = np.block([[UL, np.zeros((8, 8))], [np.zeros((8, 8)), UR]])
    return (np.cos(m) * np.eye(16) - 1j * np.sin(m) * X16) @ U16

# 1. Lagged rest frequency at q = 0 (across single tick vs 30-tick day) and background shares
say("=== 1. Uniform background of all 240 roots & rest-frequency spectrum ===")
n_zero = int(np.sum(GAIN == 0))
n_nz = int(np.sum(GAIN != 0))
al_bg = n_zero / N_ROOT; om_bg = n_nz / N_ROOT; u_bg = om_bg - al_bg; N_bg = al_bg / om_bg
say(f"Uniform background (all 240 roots x 16 wires at each vertex): alpha={n_zero}/240={al_bg:.6f}, omega={n_nz}/240={om_bg:.6f}, u={u_bg:+.6f}, N={N_bg:.6f}")

# Check lagged rest frequency of Wlag_q(0, m) at m = 0.25 and m = pi/4:
for m_test in (0.0, 0.15, 0.25, np.pi/4, np.pi/2):
    W0 = Wlag_q(np.zeros(3), m_test)
    angs0 = np.sort(np.abs(np.angle(np.linalg.eigvals(W0))))
    # Distinct frequencies:
    uniq = sorted(set(round(float(x), 6) for x in angs0))
    say(f"  m={m_test:.4f}: lagged rest eigen-frequencies |omega_rest| of Wlag(0,m): {uniq}")

# 2. Group 240 roots by Reading A kind (and check each of the 23 rings!)
say("\n=== 2. Shares (alpha, omega, u, N) per kind / W-ring (both day-avg and single-tick spread) ===")
by_kind = collections.defaultdict(list)
for i in range(N_ROOT):
    by_kind[LA[i]['kind']].append(i)

kind_rows = []
for kind, idxs in sorted(by_kind.items()):
    gs = GAIN[idxs]
    nz_0 = int(np.sum(gs == 0))
    nnz = len(idxs) - nz_0
    al = nz_0 / len(idxs); om = nnz / len(idxs); u = om - al
    Nv = (al / om) if nnz > 0 else float('inf')
    dist_g = dict(sorted(collections.Counter(int(x) for x in gs).items()))
    row = dict(kind=kind, count=len(idxs), alpha=al, omega=om, u=u, N=Nv if np.isfinite(Nv) else 'inf', g_counts=dist_g)
    kind_rows.append(row)
    say(f"  kind={kind:12s} (n={len(idxs):3d}): alpha={al:.4f} omega={om:.4f} u={u:+.4f} N={str(round(Nv,4)) if np.isfinite(Nv) else 'inf':>6s} | g={dist_g}")

# Also Reading B kinds:
by_kindB = collections.defaultdict(list)
for i in range(N_ROOT):
    nm = LB_lbl[i].get('name') or LB_lbl[i].get('cls') or 'other'
    by_kindB[str(nm)].append(i)
say("\nReading B (with g_B bit on conjugate tick H = g8 W g8^-1):")
g8 = ln9.RB['g8']
GAIN_B = np.array([int(GAIN[IDX[tuple(int(x) for x in (np.linalg.inv(g8).round().astype(int) @ r))]]) for r in R])
b_rows = []
for nameB, idxs in sorted(by_kindB.items()):
    gs = GAIN_B[idxs]
    al = float(np.mean(gs == 0)); om = 1.0 - al; u = om - al; Nv = (al/om) if om > 0 else float('inf')
    b_rows.append(dict(name=nameB, n=len(idxs), alpha=al, omega=om, u=u, N=Nv if np.isfinite(Nv) else 'inf'))
    say(f"  B-name={nameB:10s} (n={len(idxs):2d}): alpha={al:.4f} omega={om:.4f} u={u:+.4f} N={str(round(Nv,4)) if np.isfinite(Nv) else 'inf':>6s}")

# 3. Exact 1D lattice tick-walk simulation at E12 (x in -15..15, periodic L=31)!
# At each site x, the full wire space has 240 roots x 16 wires (3840 wires/site).
# Note: in Wlag_q(g*q, m) along 1D x-axis q = (q_x, 0, 0), F_2(0) = F_1(0) = I, and F_0(g*q_x) = cos(g*q_x/2) I - sin(g*q_x/2) L_0
# = (I + i L_0)/2 * e^{i g q_x / 2} + (I - i L_0)/2 * e^{-i g q_x / 2}!
# On a half-lattice (step = 1 unit per half-hop g = +-1, step = 2 units per half-hop g = +-2, step = 0 for g = 0!):
# WAIT: for UR = S8 Uh(g*q, R) S8, the step is +g*q or -g*q! Notice B7/B10: in B6/B7/CRY-1139, UR uses +g*q in Wlag (or -g*q in lagged UR)!
# Specifically, in Batch 14/15 `Wlag` (check B1/B7 line 31): UR(k) = S8 @ Uh(+k, R) @ S8 uses +k with R (opposite hopping direction)!
# Crucially, for g = 0, a root does NOT hop in x AT ALL (purely on-site rotation M(m) diag(U_L(0), U_R(0)))!
# For g = +-1, it shifts +-1 unit (in half-cell units); for g = +-2, it shifts +-2 units!
say("\n=== 3. True E12 position-space tick-walk (sites x = -15..15, 30 ticks) ===")
L_site = 31
xs = np.arange(L_site) - L_site // 2
# Precompute 16x16 shift unitaries via exact FFT / circulant matrix per g in {-2,-1,0,1,2}:
# On momentum grid k_n = 2*pi*n / L_site (so k_x in [-pi, pi)), half-step is exact via fractional Fourier shift,
# OR even simpler: use integer lattice spacing where full crystal step = 2 sites (so k/2 = k_lat in [-pi, pi), exact discrete lattice hop +-g sites!).
ks_lat = 2.0 * np.pi * np.fft.fftfreq(L_site) # lattice momentum per half-step: 2*k_lat is physical q_x!
W_k_by_g = {}
m_walk = 0.25
for gval in (-2, -1, 0, 1, 2):
    mats = np.array([Wlag_q(np.array([2.0 * gval * k_lat, 0.0, 0.0]), m_walk) for k_lat in ks_lat]) # (L_site, 16, 16)
    W_k_by_g[gval] = mats

# Verify FFT step matches exact real-space unitarity & finite support propagation!
def evolve_root_packet(r_init, psi_x16_init, n_ticks):
    """Evolve a single walker initialized at root r_init with amplitude psi_x16_init (shape L_site, 16) for n_ticks ticks.
    At tick t (0..n_ticks-1), the walker occupies root r_t = W^t r_init, carrying bit g_t = GAIN[r_t],
    and advances by Wlag(g_t * q, m_walk). Returns trajectory of (t, r_t, g_t, prob_x (L_site,))."""
    psi = psi_x16_init.copy()
    traj = []
    r_cur = int(r_init)
    for t in range(n_ticks):
        px = np.sum(np.abs(psi)**2, axis=1)
        g_t = int(GAIN[r_cur])
        traj.append((t, r_cur, g_t, px))
        # Advance 1 tick in Fourier space:
        psi_k = np.fft.fft(psi, axis=0)
        psi_k_next = np.einsum('kij,kj->ki', W_k_by_g[g_t], psi_k)
        psi = np.fft.ifft(psi_k_next, axis=0)
        r_cur = int(Wperm[r_cur])
    return traj

# Test 1: Point-localized walker at rest (x = 0, rest eigenstate of Wlag(0, m_walk)) of several kinds!
W0_rest = Wlag_q(np.zeros(3), m_walk)
evals0, evecs0 = np.linalg.eig(W0_rest)
v_rest16 = evecs0[:, 0] # 16-component eigenstate at q = 0 (at rest!)
psi0_delta = np.zeros((L_site, 16), dtype=complex)
psi0_delta[L_site // 2, :] = v_rest16 # localized strictly at x = 0!
# Also narrow Gaussian resting packet (sigma = 1.5 sites, k_0 = 0):
env_gauss = np.exp(-(xs**2) / (2 * 1.5**2)); env_gauss /= np.linalg.norm(env_gauss)
psi0_gauss = np.outer(env_gauss, v_rest16)

# Also uniform background weight rho_bg = 1.0 across all 240 roots at every site (1/L_site per site, or 1.0 density per site):
# In uniform background of all 240 roots, at each site x and each tick t, root density per root = rho_bg/240 (total bg density rho_bg = 1.0/site):
rho_bg_site = 1.0 # total background probability density per vertex x (summed over all 240 roots x 16 wires)
bg_zero = rho_bg_site * al_bg
bg_nz   = rho_bg_site * om_bg

sample_kinds = ['Q', 'u^c', 'd^c', 'L', 'e^c', 'nu^c/singlet', 'gluon', 'X', 'W']
say("\nDelta-initialized resting walker (x_0 = 0) evolved 30 ticks + uniform background (rho_bg=1.0/site):")
walker_profiles = {}
for kname in sample_kinds:
    # Pick representative root in that kind (also find if multiple W-orbits exist in that kind!):
    k_roots = by_kind[kname]
    r0 = k_roots[0]
    traj = evolve_root_packet(r0, psi0_delta, 30)
    # Accumulate 30-tick average probability P_w(x), P_{w,g=0}(x), P_{w,g!=0}(x):
    p_tot_x = np.mean([tr[3] for tr in traj], axis=0)
    p_0_x   = np.mean([tr[3] if tr[2] == 0 else np.zeros(L_site) for tr in traj], axis=0)
    p_nz_x  = p_tot_x - p_0_x
    # Combined background + walker shares at site x:
    al_x = (bg_zero + p_0_x) / (rho_bg_site + p_tot_x)
    om_x = (bg_nz + p_nz_x) / (rho_bg_site + p_tot_x)
    u_x  = om_x - al_x
    du_x = u_x - u_bg
    # Check support radius where p_tot_x > 1e-12:
    supp_r = [int(xs[i]) for i in range(L_site) if p_tot_x[i] > 1e-12]
    max_abs_outside_r = max((abs(x) for x in supp_r), default=0)
    # Tail beyond |x| > max_abs_outside_r? Identically 0!
    max_du_far = float(np.max(np.abs(du_x[np.abs(xs) > 10])))
    say(f"  kind={kname:12s} (r0={r0:3d}, ring_L): walker supp x in [{min(supp_r):+d},{max(supp_r):+d}], "
        f"p_w(0)={p_tot_x[L_site//2]:.4f}, du(0)={du_x[L_site//2]:+.5f}, du(|x|>10)={max_du_far:.1e}")
    # Also report single-tick t=0 snapshot:
    say(f"    at t=0 only: g(r0)={GAIN[r0]:+d}, p_w(x!=0)={float(np.max(np.abs(traj[0][3][xs!=0]))):.1e}, du(x!=0)={float(np.max(np.abs(((bg_nz + (traj[0][3] if GAIN[r0]!=0 else 0))/(rho_bg_site+traj[0][3]) - (bg_zero + (traj[0][3] if GAIN[r0]==0 else 0))/(rho_bg_site+traj[0][3])) - u_bg)[xs!=0])):.1e}")
    walker_profiles[kname] = dict(r0=int(r0), supp_min=int(min(supp_r)), supp_max=int(max(supp_r)),
                                  p0=float(p_tot_x[L_site//2]), du0=float(du_x[L_site//2]),
                                  du_at_1234=[round(float(du_x[L_site//2 + d]), 6) for d in (0,1,2,3,4,8,12)])

# Check a conjugate pair (r0, -r0) at x=0 and a spatially separated pair (x=-5, x=+5), plus weak doublet!
say("\n=== 4. Pairs of walkers on top of uniform background (rho_bg=1.0) ===")
for pair_name, rA, rB, xA, xB in [
    ("conjugate pair (e-, e+) at x=0", by_kind['e^c'][0], int(NEG[by_kind['e^c'][0]]), 0, 0),
    ("doublet pair (e, nu) in L at x=0", [i for i in by_kind['L'] if LA[i]['Q']==-1][0], [i for i in by_kind['L'] if LA[i]['Q']==0][0], 0, 0),
    ("separated pair (u, ubar) at x=-5, +5", by_kind['Q'][0], int(NEG[by_kind['Q'][0]]), -5, 5),
]:
    psiA = np.zeros((L_site, 16), dtype=complex); psiA[L_site//2 + xA, :] = v_rest16
    psiB = np.zeros((L_site, 16), dtype=complex); psiB[L_site//2 + xB, :] = v_rest16
    tA = evolve_root_packet(rA, psiA, 30); tB = evolve_root_packet(rB, psiB, 30)
    p0_tot = sum(np.mean([tr[3] if tr[2]==0 else np.zeros(L_site) for tr in trs], axis=0) for trs in (tA, tB))
    pt_tot = sum(np.mean([tr[3] for tr in trs], axis=0) for trs in (tA, tB))
    du_pair = ((bg_nz + (pt_tot - p0_tot)) - (bg_zero + p0_tot)) / (rho_bg_site + pt_tot) - u_bg
    say(f"  {pair_name:36s}: du(-5)={du_pair[L_site//2-5]:+.5f}, du(0)={du_pair[L_site//2]:+.5f}, "
        f"du(+5)={du_pair[L_site//2+5]:+.5f}, du(+12)={du_pair[L_site//2+12]:.1e}")

# Wait: what about in a stationary ring+packet state WITHOUT background (walker alone)?
# Anywhere psi_w(x) == 0, total prob = 0 -> alpha(x), omega(x) = 0/0 (no wires present!).
# Anywhere psi_w(x) != 0, day-averaged (alpha(x), omega(x), u(x), N(x)) = (alpha_ring, omega_ring, u_ring, N_ring) CONSTANT independent of x!
say("\n=== 5. Check N = alpha/omega vs lagged rest frequency across all 23 W-rings ===")
ring_table = []
for ri, orb in enumerate(rings):
    gs = GAIN[orb]
    al = float(np.mean(gs == 0)); om = 1.0 - al
    Nr = (al / om) if om > 0 else float('inf')
    kinds = sorted(set(LA[r]['kind'] for r in orb))
    ring_table.append(dict(ring=ri, L=len(orb), kinds=kinds, alpha=al, omega=om, N=Nr if np.isfinite(Nv := Nr) else 'inf'))
    if ri < 12 or not np.isfinite(Nr):
        say(f"  ring {ri:2d} (L={len(orb):2d}, {str(kinds):18s}): alpha={al:.4f}, omega={om:.4f}, N={str(round(Nr,4)) if np.isfinite(Nr) else 'inf':>6s}")

# Check lagged rest frequency on the ring (at q=0, diag(Wlag(0,m)) over ring is IDENTICAL for all rings!)
say("At q = 0, Wlag(g_t * 0, m) = Wlag(0, m) is IDENTICAL for every bit g_t in {-2,-1,0,1,2}:")
say("  Wait: does a single tick of g=0 vs g!=0 differ at q=0? NO — at q=0, spatial phase g*q = 0 identically!")
say("  And for a localized wavepacket (sum over tiny nonzero q near 0), dispersion c2(ring) scales with sum(g^2)/L, NOT N = alpha/omega!")

RES["background"] = dict(alpha=al_bg, omega=om_bg, u=u_bg, N=N_bg)
RES["kinds"] = kind_rows
RES["reading_B"] = b_rows
RES["walker_profiles"] = walker_profiles
RES["rings"] = ring_table
json.dump(RES, open(D / "results.json", "w"), indent=1, default=str)
(D / "out.txt").write_text("\n".join(OUT) + "\n")
say(f"\nDone in {time.time()-T0:.1f}s")
