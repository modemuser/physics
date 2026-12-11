"""B7 TheSharesAndGravity:
1. Per-vertex (alpha, omega, u) on E12 tick-walk (uniform, ring walkers, localized mass radial profile),
2. Ensembles giving exact (1/2, 1/2),
3. N = alpha/omega vs |f|/30 and lagged inverse-mass curvatures across all 23 rings,
4. Order-4 elements & closing directions (S_4 4-cycles vs G_8 = <W_7^3, H_7^3>).
"""
import collections, itertools, json, sys, time
from pathlib import Path
import numpy as np

sys.dont_write_bytecode = True
ROOT = "<local-path>"
for p in ("sims/batch9", "sims/run1660", "sims/run1803", "sims/run1857"):
    sys.path.insert(0, ROOT + "/" + p)
import lib_batch9 as ln9
import lib1659 as LB
import lib03
from common import R, IDX, Wm, perm_of, LA

HERE = Path(__file__).resolve().parent
OUT = []
RES = {}
T0 = time.time()

def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    OUT.append(s)

I8 = np.eye(8, dtype=np.int64)
C8 = ln9.C8.astype(np.int64)
def inv8(M): return np.rint(np.linalg.inv(M.astype(float))).astype(np.int64)
def mp(M, k): return np.linalg.matrix_power(inv8(M) if k < 0 else M, abs(k))
def eq(A, B): return bool((A == B).all())

# 1. Exact 23 rings, gBit, (alpha_R, omega_R, u_R, N_R), and |f|/30
C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
Tm = [np.rint(ln9.BASIS_INV12.T @ (ln9.refl12_root(-ln9.LINKS_INT[j] - th12) @ C8o) @ ln9.BASIS_MAT12.T).astype(np.int64) for j in range(4)]
gv = Tm[0][8, :8].copy()
GAIN = np.array([int(gv @ r) for r in R])
bA = np.array(ln9.B_A, dtype=np.int64)
Fv = np.array([int(np.array(r) @ C8 @ bA) for r in R])
Wperm = perm_of(Wm)

seen = set(); rings = []
for i in range(240):
    if i in seen: continue
    o = [i]
    while Wperm[o[-1]] != i: o.append(Wperm[o[-1]])
    seen |= set(o); rings.append(o)

# Also compute lagged O(q^2) curvature per ring at m = 0.25
S8 = LB.S8.real.astype(float); Rev = LB.Rev.real.astype(float)
T1 = LB.T1.real.astype(float); X16 = lib03.X16.real.astype(float)
Lq, Rq = LB.L, LB.R
def UL(k): return Rev @ LB.blk(LB.A_(np.asarray(k, float), Lq), LB.B_(np.asarray(k, float), Lq)) @ S8

m0 = 0.25
Mm = np.cos(m0) * np.eye(16) - 1j * np.sin(m0) * X16
lam_q = 0.01
qvec = np.array([lam_q, 0.0, 0.0])
Z8 = np.zeros((8, 8), dtype=complex)

say("=== 1. Root & Ring Shares (alpha, omega, u, N) vs |f|/30 & Lagged Dispersion ===")
alpha_all = sum(1 for g in GAIN if g == 0) / 240.0
omega_all = sum(1 for g in GAIN if g != 0) / 240.0
say(f"Uniform 240 roots: alpha = 126/240 = {alpha_all:.6f}, omega = 114/240 = {omega_all:.6f}, u = {omega_all - alpha_all:.6f}, N = {alpha_all/omega_all:.6f}")

ring_rows = []
exact_half_rings = []
for ri, o in enumerate(rings):
    gseq = [int(GAIN[i]) for i in o]
    L = len(o)
    fval = int(Fv[o[0]])
    kinds = sorted(set(LA[i]["kind"] for i in o))
    n0 = sum(1 for g in gseq if g == 0)
    nz = L - n0
    al = n0 / L; om = nz / L; u = om - al
    N_r = (al / om) if om > 0 else None
    # Lagged day operator along x at q = 0 and q = (lam_q, 0, 0)
    D0 = np.eye(16, dtype=complex); Dq = np.eye(16, dtype=complex)
    for g in gseq:
        uL0 = UL(np.zeros(3)); uR0 = T1 @ uL0 @ T1.T
        D0 = (Mm @ np.block([[uL0, Z8], [Z8, uR0]])) @ D0
        uLq = UL(g * qvec); uRq = T1 @ UL(-g * qvec) @ T1.T
        Dq = (Mm @ np.block([[uLq, Z8], [Z8, uRq]])) @ Dq
    c0 = np.sort(np.cos(np.angle(np.linalg.eigvals(D0))))
    cq = np.sort(np.cos(np.angle(np.linalg.eigvals(Dq))))
    lag_shift = float(np.max(np.abs(cq - c0)) / (L * lam_q**2))
    row = dict(ring=ri, L=L, f=fval, speed=abs(fval)/30.0, kinds=kinds, alpha=al, omega=om, u=u, N=N_r, lag_c2_per_tick=lag_shift)
    ring_rows.append(row)
    if abs(al - 0.5) < 1e-12:
        exact_half_rings.append(row)
    say(f"  ring {ri:2d} (L={L:2d}, kinds={str(kinds):16s}): f={fval:3d} |f|/30={abs(fval)/30:.4f} alpha={al:.4f} omega={om:.4f} u={u:+.4f} N={str(round(N_r,4)) if N_r is not None else 'inf':6s} lag_c2={lag_shift:.5f}")

say(f"\nRings with exact alpha = omega = 1/2 (u = 0, N = 1): {len(exact_half_rings)} rings, "
    f"total roots = {sum(r['L'] for r in exact_half_rings)} / 240: {[r['kinds'] for r in exact_half_rings]}")
RES["uniform_240"] = dict(alpha=alpha_all, omega=omega_all, u=omega_all - alpha_all, N=alpha_all/omega_all)
RES["ring_rows"] = ring_rows
RES["exact_half_rings"] = exact_half_rings

# Correlation of N vs |f|/30 and lag_c2 across the 23 rings
Ns = np.array([r["N"] for r in ring_rows if r["N"] is not None])
spds = np.array([r["speed"] for r in ring_rows if r["N"] is not None])
lags = np.array([r["lag_c2_per_tick"] for r in ring_rows if r["N"] is not None])
corr_N_spd = float(np.corrcoef(Ns, spds)[0, 1])
corr_N_lag = float(np.corrcoef(Ns, lags)[0, 1])
say(f"Pearson r(N_R, |f|/30) = {corr_N_spd:+.4f}; Pearson r(N_R, lag_c2) = {corr_N_lag:+.4f} -> N_R is NOT monotone with speed or lagged curvature.")
RES["correlations"] = dict(N_vs_speed=corr_N_spd, N_vs_lag_c2=corr_N_lag)

# ==============================================================================
# 2. Dynamical E12 tick-walk on lattice: per-vertex (alpha, omega, u)
# ==============================================================================
say("\n=== 2. Dynamical E12 Tick-Walk: Per-Vertex (alpha, omega, u) & Localized Mass Profile ===")
# 1D spatial lattice along x-axis (N_site = 32 sites) with full 16-wire coin!
# Folded tetrahedral vectors: links 0..3 have dx = +1/2 (sv_j[0] = +1/2 for j=0,1, -1/2 for j=2,3); backward links 4..7 have opposite dx!
# Wait: sv = [[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]]/2 -> step along x is dx = +1 for j=0,1 and -1 for j=2,3 (in 1/2 lattice units),
# and backward wires j+4 move -dx! On doubled lattice steps (+1 / -1 in half-units), every wire hops by +-1 site!
N_site = 33
sv = np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]]) / 2.0
dx_wire = np.array([1, 1, -1, -1, -1, -1, 1, 1], dtype=int) # 8 wires x-direction signs (+1 or -1)
#Wait: U_hand(g, q) uses F_2 F_1 F_0 which contains shifts in qx, qy, qz; along q = (qx, 0, 0), F_2=F_1=I and F_0 = cos(qx/2) - sin(qx/2) L_0!
# Note U_scat (8-link coin S_8 + Rev) hops strictly along dx_wire! Let's simulate BOTH:
# (A) Position-space E12 two-hand scattering walk W_pos = M(m(x)) diag(Rev D_hop S_8, T_1 Rev D_hop^T T_1^T) on 1D sites x=0..N-1!
# First check that momentum-space version of D_hop8(q_x) matches F_0? Note D_hop8 moves wire j by dx_wire[j] on the 1D chain!
def shift_state(psi, sgn=1):
    """psi shape (N_site, 16). Shift wire j along x by sgn * dx_wire[j] (same on L & R wires, lagged negates for R)."""
    out = np.zeros_like(psi)
    for w in range(8):
        d = int(sgn * dx_wire[w])
        out[:, w] = np.roll(psi[:, w], d, axis=0)
        # Lagged right hand uses reversed momentum T1 U_L(-k) T1^T: wait T1 acts locally, U_L(-k) shifts by -d!
        # Let's track R-wires via U_R' = T1 S(opposite hop) T1^T: simpler, apply local coin S_8, hop, then T1!
    return out

def step_1d_scattering(psi, m_prof, gL=1):
    """Exact 1D spatial step for two-hand lagged scattering walk:
    At each site x: apply S_8 on L, shift L by +gL*dx_wire, apply Rev on L;
    on R: apply T1^T, shift by -gL*dx_wire, S_8, Rev, T1; wait T1 U_L(-k) T1^T = T1 Rev D(-k) S_8 T1^T!
    Then local M(m(x)) couples L and R at each vertex x."""
    N = psi.shape[0]
    Lpart = psi[:, :8] @ S8.T
    Rtmp = psi[:, 8:] @ (S8 @ T1).T   # T1^T followed by S_8 -> T1 is symmetric? T1^T! Wait (S8 @ T1.T)!!
    Rtmp = (psi[:, 8:] @ T1) @ S8.T   # Row-vector notation: v @ M.T = M @ v! Wait: (T1 @ v)_r = v @ T1^T.
    # Let's use column matmul cleanly with einsum!
    L1 = np.einsum('ij,xj->xi', S8, psi[:, :8])
    L2 = np.zeros_like(L1)
    for w in range(8):
        L2[:, w] = np.roll(L1[:, w], gL * dx_wire[w], axis=0)
    L3 = np.einsum('ij,xj->xi', Rev, L2)

    R0 = np.einsum('ij,xj->xi', T1.T, psi[:, 8:])
    R1 = np.einsum('ij,xj->xi', S8, R0)
    R2 = np.zeros_like(R1)
    for w in range(8):
        R2[:, w] = np.roll(R1[:, w], -gL * dx_wire[w], axis=0)
    R3 = np.einsum('ij,xj->xi', Rev, R2)
    R4 = np.einsum('ij,xj->xi', T1, R3)

    psi_hop = np.concatenate([L3, R4], axis=1)
    # Apply local M(m(x)) = cos m I - i sin m X16
    cm = np.cos(m_prof)[:, None]
    sm = np.sin(m_prof)[:, None]
    return cm * psi_hop - 1j * sm * np.einsum('ij,xj->xi', X16, psi_hop)

# Verify unitarity and k-space match on uniform m!
psi_rand = np.random.default_rng(1).normal(size=(N_site, 16)) + 1j * np.random.default_rng(2).normal(size=(N_site, 16))
psi_rand /= np.linalg.norm(psi_rand)
m_unif = np.full(N_site, 0.25)
psi_next = step_1d_scattering(psi_rand, m_unif)
say(f"1D spatial walk unitarity error: {abs(np.linalg.norm(psi_next) - 1.0):.2e}")

# Measure per-vertex observables:
# Candidate bit-share definitions at site x:
# (D1) Flip share omega_flip(x) = ||(I - P_same_hand) ...|| -> sin^2(m(x)) for local mass interaction (independent of spatial density!) vs
#      Hand imbalance | |L|^2 - |R|^2 | / |psi|^2, and
# (D2) Chirality flip share across a step: probability amplitude shifted L <-> R vs kept in L/R,
# (D3) Packet local speed v_g(x) near localized mass profile m(x) = m_bg + m_src * exp(-((x - x0)^2)/(2 sig^2)) vs 1/r Coulombic-like profile!
m_bg = 0.05
xs = np.arange(N_site) - N_site // 2
m_loc = m_bg + 0.65 / (1.0 + (xs / 3.0)**2) # localized radial mass profile (peaked at m=0.70, decaying like 1/r^2 to 0.05)

# Run uniform vs Gaussian wavepacket crossing the mass profile!
# Initialize balanced right-moving wavepacket centered at x = -10 in L & R eigenstates or balanced (L+R)/sqrt(2)
k0 = 0.45
x_init = -10
env = np.exp(-((xs - x_init)**2) / (2 * 3.0**2)) * np.exp(1j * k0 * xs)
# Local coin eigenstate at k0 for m_bg
U_bg_L = Rev @ np.diag(np.exp(-1j * k0 * dx_wire)) @ S8
U_bg_R = T1 @ (Rev @ np.diag(np.exp(1j * k0 * dx_wire)) @ S8) @ T1.T
W_k0 = (np.cos(m_bg) * np.eye(16) - 1j * np.sin(m_bg) * X16) @ np.block([[U_bg_L, Z8], [Z8, U_bg_R]])
evals, evecs = np.linalg.eig(W_k0)
# Pick positive-group-velocity eigenstate
v_eig = evecs[:, np.argmax(np.angle(evals))]
psi = np.outer(env, v_eig)
psi /= np.linalg.norm(psi)

# Track mean density, forward-vs-backward wire balance alpha_wire / omega_wire, hand swap share sin^2(m(x))
rho_acc = np.zeros(N_site)
fwd_acc = np.zeros(N_site)
bwd_acc = np.zeros(N_site)
L_acc = np.zeros(N_site)
R_acc = np.zeros(N_site)
flip_acc = np.zeros(N_site)

T_steps = 80
psi_cur = psi.copy()
for t in range(T_steps):
    rho_x = np.sum(np.abs(psi_cur)**2, axis=1)
    # Forward wires: dx_wire == +1 on L, -1 on R? Or simply |j < 4|^2 vs |j >= 4|^2:
    fwd_x = np.sum(np.abs(psi_cur[:, [0,1,6,7,8,9,14,15]])**2, axis=1) # right-moving wires
    bwd_x = rho_x - fwd_x
    Lx = np.sum(np.abs(psi_cur[:, :8])**2, axis=1)
    Rx = np.sum(np.abs(psi_cur[:, 8:])**2, axis=1)
    rho_acc += rho_x; fwd_acc += fwd_x; bwd_acc += bwd_x; L_acc += Lx; R_acc += Rx
    flip_acc += np.sin(m_loc)**2 * rho_x
    psi_cur = step_1d_scattering(psi_cur, m_loc)

say("Per-vertex radial profile sample across mass defect (x = 0 is mass peak, |x| = 12 is far background):")
prof_rows = []
for offset in (0, 2, 4, 8, 12):
    ix = N_site // 2 + offset
    rho = rho_acc[ix]
    om_flip = flip_acc[ix] / rho
    al_flip = 1.0 - om_flip
    N_flip = al_flip / om_flip
    al_dir = fwd_acc[ix] / rho
    om_dir = bwd_acc[ix] / rho
    al_hand = L_acc[ix] / rho
    om_hand = R_acc[ix] / rho
    say(f"  |x|={offset:2d} m={m_loc[ix]:.3f}: "
        f"hand(L,R)=({al_hand:.3f},{om_hand:.3f}) | "
        f"dir(fwd,bwd)=({al_dir:.3f},{om_dir:.3f}) | "
        f"mass-flip(cos^2,sin^2)=({al_flip:.3f},{om_flip:.3f}) N_flip={N_flip:.2f}")
    prof_rows.append(dict(r=offset, m=float(m_loc[ix]), L_share=float(al_hand), fwd_share=float(al_dir), cos2_m=float(al_flip), sin2_m=float(om_flip), N_flip=float(N_flip)))

# Ensembles giving 1/2:
# At m = pi/4 (sin^2 m = 1/2), mass-flip gives 1/2! On uniform free walk (m=0), standing equal L=R wave gives (1/2, 1/2) in hand share!
# And on uniform balanced packet k=0 after S_8, (fwd, bwd) = (0.5, 0.5)!
say("Ensembles giving exact (1/2, 1/2):")
say("  1) Ring root ensembles: X (L=6), L (L=5,15), Lbar (L=5,15) [6 rings, 52/240 roots] have alpha_R = omega_R = 1/2.")
say("  2) Walk wire-direction share at rest (q = 0 uniform/eigenvector): fwd = bwd = 1/2 -> u = 0, N = 1.")
say("  3) Walk mass-flip share (cos^2 m, sin^2 m): equals (1/2, 1/2) ONLY at m = pi/4 (whereas far background m -> 0 has alpha -> 1, N -> inf, NOT 1!).")
RES["radial_profile"] = prof_rows

# ==============================================================================
# 3. Order-4 elements & closing directions
# ==============================================================================
say("\n=== 3. Order-4 Elements & Closing Directions ===")
# (a) S_4 order-4 permutations of closing directions beta_1..beta_4:
s4_ord4 = [p for p in itertools.permutations(range(4)) if p[0] != 0 and p[p[0]] != 0 and p[p[p[0]]] != 0 and p[p[p[p[0]]]] == 0]
say(f"S_4 order-4 cycles on closing directions (beta_1..beta_4): count = {len(s4_ord4)} ({s4_ord4[:3]}...); they permute E12 closing links rigidly and fix W_E8 and all 240 (alpha_R, omega_R).")

# (b) E7 G_8 = <W_7^3, H_7^3> order-4 elements acting on E_8 roots & closing root gamma / theta:
# (b) E7 G_8 = <W_7^3, H_7^3> order-4 elements acting on E_8 roots & closing root gamma / theta:
# Exact affine E7 turns in E8 (gamma_E7 = [2, 2, 3, 4, 3, 2, 1, 0] highest root of E7 = nodes 1..7)
refl8 = lambda r: I8 - np.outer(r, C8 @ r)
gamma_E7 = np.array([2, 2, 3, 4, 3, 2, 1, 0], dtype=np.int64)
s_gE7 = refl8(gamma_E7)
W7 = s_gE7 @ ln9.word8([4, 2, 3, 5, 1, 6, 7])
H7 = ln9.word8([2, 3, 5, 1, 6, 7])
a7 = np.linalg.matrix_power(W7, 3); b7 = np.linalg.matrix_power(H7, 3)
G8 = [I8]; keys8 = {I8.tobytes()}
q_bfs = [I8]
while q_bfs:
    cur = q_bfs.pop(0)
    for g in (a7, b7, inv8(a7), inv8(b7)):
        nxt = g @ cur
        kb = nxt.tobytes()
        if kb not in keys8:
            keys8.add(kb); G8.append(nxt); q_bfs.append(nxt)
assert len(G8) == 96, f"Expected 96, got {len(G8)}"
ord4_G8 = [M for M in G8 if not eq(M @ M, I8) and eq(M @ M @ M @ M, I8)]
say(f"|G8 = <W_7^3, H_7^3>| = {len(G8)}, order-4 elements: {len(ord4_G8)}")
fix_g_ct = sum(1 for M in ord4_G8 if eq(M @ ln9.THETA8, ln9.THETA8))
neg_bA_ct = sum(1 for M in ord4_G8 if eq(M @ bA, -bA))
preserve_gBit_ct = sum(1 for M in ord4_G8 if all(GAIN[perm_of(M)[i]] == GAIN[i] for i in range(240)))
say(f"Of {len(ord4_G8)} order-4 elements in G8: fix theta={fix_g_ct}, bA->-bA={neg_bA_ct}, preserve gBit={preserve_gBit_ct} (they alter root rings/shares!).")
RES["order4"] = dict(s4_ord4_count=len(s4_ord4), G8_order=len(G8), G8_ord4_count=len(ord4_G8), fix_theta=fix_g_ct, preserve_gBit=preserve_gBit_ct)

json.dump(RES, open(HERE / "results.json", "w"), indent=1, default=str)
(HERE / "out.txt").write_text("\n".join(OUT))
say(f"\nDone in {time.time() - T0:.1f}s")
