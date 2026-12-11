#!/usr/bin/env python3
"""B9 GenerationsOnTheWalk: combined lagged step on matter rings (Q, u^c, d^c, L, e^c),
Fourier modes k = j mod 5, fixed-link {3,4} coupling, hierarchy & see-saw scaling."""
import sys, json, collections, itertools, time, math
sys.dont_write_bytecode = True
ROOT = "<local-path>"
for p in ("sims/batch9", "sims/run1660", "sims/run1803"):
    sys.path.insert(0, ROOT + "/" + p)
import numpy as np
import sympy as sp
from scipy.linalg import expm, block_diag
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

R = np.array(ln9.ROOTS, dtype=np.int64); N = 240
C = ln9.C8.astype(np.int64); I8 = np.eye(8, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
NEG = np.array([IDX[tuple(-int(v) for v in r)] for r in R])
def rid(v): return IDX.get(tuple(int(x) for x in v))

# Gains and rings (as run 1859)
C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
B12 = ln9.BASIS_MAT12; B12_inv = ln9.BASIS_INV12
Tm0 = np.rint(B12_inv.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ B12.T).astype(np.int64)
gv = Tm0[8, :8].copy()
GAIN = np.array([int(gv @ np.array(r)) for r in ln9.ROOTS])
W = ln9.W_MAT.astype(np.int64)
Widx = [IDX[tuple(int(x) for x in (W @ r))] for r in R]
Fv = np.array([int(r @ C @ ln9.B_A) for r in R])
LA = ln9.RA['labels']; KIND = [l['kind'] for l in LA]
Y5 = [[int(5 * v) for v in l['yp']] for l in LA]
def involved(v5):
    a = set(abs(x) for x in v5)
    if all(x == 0 for x in v5): return ()
    if 5 in a: return tuple(i for i in range(5) if abs(v5[i]) == 5)
    if 4 in a: return tuple(i for i in range(5) if abs(v5[i]) == 4)
    if 3 in a: return tuple(i for i in range(5) if abs(v5[i]) == 3)
SET = [involved(y) for y in Y5]

seen = set(); rings = []
for i in range(240):
    if i in seen: continue
    o = [i]
    while Widx[o[-1]] != i: o.append(Widx[o[-1]])
    seen |= set(o); rings.append(o)

# Walk blocks (as run 1859)
S8, Rev, T1, X16 = LB.S8, LB.Rev, LB.T1, lib03.X16
Lq, Rq = LB.L, LB.R
def Uh(k, G): k = np.asarray(k, float); return Rev @ LB.blk(LB.A_(k, G), LB.B_(k, G)) @ S8
def Mm(m): return np.cos(m) * np.eye(16) - 1j * np.sin(m) * X16
def Wlag_1tick(g_val, q, m):
    k = g_val * np.asarray(q, float)
    UL = Uh(k, Lq)
    UR_lag = S8 @ Uh(k, Rq) @ S8
    U16 = np.block([[UL, np.zeros((8, 8))], [np.zeros((8, 8)), UR_lag]])
    return Mm(m) @ U16

# Identify matter rings of Q, u^c, d^c, L, e^c
matter_rings = []
for ri, o in enumerate(rings):
    ks = collections.Counter(KIND[i] for i in o)
    if any(k in ('Q', 'u^c', 'd^c', 'L', 'e^c') for k in ks):
        matter_rings.append((ri, o, dict(ks)))
say("Matter rings (Reading A):")
for ri, o, ks in matter_rings:
    say(f"  ring {ri:2}: L={len(o):2} f={Fv[o[0]]:3} kinds={ks} places[:5]={[SET[i] for i in o[:5]]} gains[:6]={[int(GAIN[i]) for i in o[:6]]}")

# === (a) Combined step with lag on ring of length L (16L x 16L operator) ===
# One tick shifts root index t -> (t + 1) mod L while applying Wlag_1tick(g_t, q, m)
def ring_tick_op(o, q, m):
    L = len(o)
    U = np.zeros((16 * L, 16 * L), dtype=complex)
    for t in range(L):
        t_next = (t + 1) % L
        U[16*t_next:16*(t_next+1), 16*t:16*(t+1)] = Wlag_1tick(int(GAIN[o[t]]), q, m)
    return U

def mod5_weight(vec, L):
    """Project a vector of length 16*L onto Fourier modes k = j mod 5 (using FFT along t=0..L-1)."""
    V = vec.reshape(L, 16)
    VF = np.fft.fft(V, axis=0) / np.sqrt(L)
    w = [float(np.sum(np.abs(VF[j::5])**2)) for j in range(5)]
    return w

say("\n=== (a) Tick-by-tick rest frequencies & speeds per mode k = j mod 5 (m = 0.2) ===")
m_val = 0.2
RES["part_a"] = {}
for ri, o, ks in matter_rings:
    L = len(o)
    # At q = 0: Wlag_1tick is independent of g_t! So eigenstates are exact Fourier modes j=0..L-1 times eigenstates of Mm(m) @ blk(Rev S8, S8 Rev S8)!
    # Wait: at q = 0, Uh(0, Lq) = Rev @ S8, and Uh(0, Rq) = Rev @ S8 -> UR_lag(0) = S8 @ Rev @ S8 @ S8 = S8 @ Rev!
    # Let's diagonalize at q = 0 and small q along [1,0,0] and [1,1,1]/sqrt(3)!
    U0 = ring_tick_op(o, [0, 0, 0], m_val)
    ev0, vec0 = np.linalg.eig(U0)
    angs0 = np.angle(ev0)
    # Also evaluate at q = 0.02 along [1,0,0] and [1,1,1]/sqrt(3) to get dispersion curvature (omega - omega0) / q^2!
    # Better: compute U_day(q) = U_tick(q)^L and track eigenvalues near 1 (Wait: U_tick(q)^L = diag_{t} W_day_t(q)!)
    # Notice: because U_tick shifts t -> t+1, U_tick^L is BLOCK-DIAGONAL in t! Each block t is W_day starting at t, so all L blocks are conjugate and have the SAME L-tick day eigenvalues!
    # Wait: the tick-by-tick eigenphases of U_tick(q) are (day_eigenphases + 2 pi j) / L!
    # Let's verify that!
    q_x = np.array([0.02, 0.0, 0.0])
    q_d = np.array([0.02, 0.02, 0.02]) / np.sqrt(3.0)
    Ux = ring_tick_op(o, q_x, m_val)
    Ud = ring_tick_op(o, q_d, m_val)
    evx = np.linalg.eigvals(Ux); evd = np.linalg.eigvals(Ud)
    # Match each U0 eigenmode by overlap or sorted angle within each k-mode
    # Wait: at q=0, check which j modes exist and their Mm(m)*U16(0) rest frequencies!
    U16_0 = block_diag(Uh([0,0,0], Lq), S8 @ Uh([0,0,0], Rq) @ S8)
    ev_base = np.sort(np.angle(np.linalg.eigvals(Mm(m_val) @ U16_0)))
    # Base eigenangles at q=0: let's see what they are!
    # Group U0 eigenmodes by dominant k = j mod 5
    by_k = collections.defaultdict(list)
    for idx_e in range(len(ev0)):
        w5 = mod5_weight(vec0[:, idx_e], L)
        k_dom = int(np.argmax(w5))
        by_k[k_dom].append(float(angs0[idx_e]))
    # Compare day operator W_day(q) (16x16) curvature!
    # For each tick-mode omega_0(j, band) = (omega_day_0(band) + 2 pi j) / L:
    # Since U_tick(q)^L is block-diagonal with L identical blocks W_day(q) (up to cyclic shift),
    # EVERY mode j = 0..L-1 inherits the EXACT SAME day dispersion omega_day(q), shifted by 2 pi j / L!
    # Let's verify this numerically by comparing eigenvalues of U_tick(q)^L vs W_day(q)!
    Wday0 = np.eye(16, dtype=complex)
    Wdayx = np.eye(16, dtype=complex)
    Wdayd = np.eye(16, dtype=complex)
    for t in range(L):
        Wday0 = Wlag_1tick(int(GAIN[o[t]]), [0,0,0], m_val) @ Wday0
        Wdayx = Wlag_1tick(int(GAIN[o[t]]), q_x, m_val) @ Wdayx
        Wdayd = Wlag_1tick(int(GAIN[o[t]]), q_d, m_val) @ Wdayd
    # Speeds from Wdayx vs Wday0:
    ang0_day = np.sort(np.angle(np.linalg.eigvals(Wday0)))
    angx_day = np.sort(np.angle(np.linalg.eigvals(Wdayx)))
    angd_day = np.sort(np.angle(np.linalg.eigvals(Wdayd)))
    # Match block 0 of Ux^L against Wdayx directly
    UxL = np.linalg.matrix_power(Ux, L)
    match_err = float(np.max(np.abs(UxL[:16, :16] - Wdayx)))
    say(f"  ring {ri:2} ({list(ks.keys())[0]}, L={L:2}): base 16-wire q=0 angles (unique rounded)={sorted(set(round(float(x),5) for x in ev_base))}")
    say(f"     U_tick^L == L copies of W_day err={match_err:.2e}; distinct j mod 5 rest freqs at q=0: { {k: len(v) for k, v in sorted(by_k.items())} }")
    # Compute exact effective speed c_eff = sqrt(2 * m * L * |d omega_day / dq^2|) or d(omega^2)/dq^2 from Wdayx
    # Actually at q=0, rest frequency of U_tick(0) is (+/- m + 2 pi j / L) (Wait: let's check ev_base!)
    RES["part_a"][str(ri)] = dict(
        L=L, kinds=ks, base_q0_angles=sorted(set(round(float(x), 6) for x in ev_base)),
        UxL_matches_Wday_err=match_err,
        k_mode_counts={str(k): len(v) for k, v in sorted(by_k.items())},
        k_mode_sample_freqs={str(k): sorted(set(round(x, 5) for x in v))[:6] for k, v in sorted(by_k.items())},
    )

# === (b) & (c) Mass term on fixed link {3, 4} only: coupled pairs (Q_p, u^c_q) and (e^c_p, L_{qr}) ===
say("\n=== (b) & (c) Fixed link {3,4} on generations: (e^c, L) and (Q, u^c) ===")
# Let's build two concrete coupled sectors with fixed link {3, 4}:
# 1) Up sector: Q(+2/3) (1 ring of L=30, 6 roots per place) + u^c (1 ring of L=15, 3 roots per place),
#    or at one colour: 5 places of Q (6 per place -> 2? wait: 1 colour has 2 weak components? No: Q(+2/3) has 1 per place per colour = 5 roots, and u^c has 5 roots!).
#    Wait: inside Q(+2/3), ALL 15 roots of Q(2/3) lie in ONE ring of length 30 (along with 15 roots of Q(-1/3))!
#    Wait: let's check! In one colour block of run 1871: rows Q(2/3) (5 roots, one at each place 0..4), cols u^c (5 roots, one at each place 0..4)!
#    How do W^t act on those 5 roots? W permutes places 0->1->2->3->4->0 AND cycles colours!
#    At the place-level (or ring-level), let's model:
#    Case 1: Charged lepton sector (colourless!): e^c (1 ring of length 5, 1 root per place 0..4) + L(-1) (10 roots, 1 per pair, sitting in the two L-rings of length 10)!
#    Wait: which ring of length 10 holds L(-1) on adjacent pairs vs non-adjacent pairs? Let's check!
for ri, o, ks in matter_rings:
    if 'e^c' in ks or 'L' in ks or 'u^c' in ks:
        sets_q = [(KIND[i], str(LA[i]['Q']), SET[i], int(GAIN[i])) for i in o]
        say(f"  ring {ri:2} (L={len(o):2}): first 6 (kind, Q, place, gain) = {sets_q[:6]}")

# Wait! In e^c + L(-1):
# e^c has 5 roots (all in ring of length 5). L(-1) has 10 roots: 5 on adjacent pairs (in one L-ring of length 10, mixed with 5 L(0)!) and 5 on non-adjacent pairs (in the other L-ring of length 10)!
# Notice how a ring of length 10 for L has 5 roots with Q=-1 (say t=0,2,4,6,8 or similar) and 5 with Q=0! Let's check exact positions!
# Even cleaner: in the 5-place + 10-pair generation Hilbert space (16 wires per root/place):
# Let's build BOTH:
# Model I (Clean place-ring model, 16 wires per place/pair):
#   e^c on 5 places (5 * 16 = 80 states), W shifts p -> p+1 mod 5;
#   L on 10 pairs (or 5 pairs of one orbit, 5 * 16 = 80 states), W shifts pair -> pair+1 mod 5!
#   Wait: on the actual E8 rings, e^c has L=5, L-ring has L=10 (or in 1-colour Q+u^c, Q has L=30, u^c has L=15!).
#   Let's check the ACTUAL E8 ring coupling! Take ALL roots of e^c (5) + L(-1) (10) -> 15 roots, OR ALL 5 + 10 = 15 roots in E8!
#   Wait: W permutes the 5 e^c roots (order 5) AND permutes the 10 L(-1) roots! Does W preserve Q=-1?
#   Wait: T3' = <r, gamma>/2 flips sign under W (W gamma = -gamma), while Y = f/6 is kept by W!
#   Aha!! So W does NOT preserve Q = T3 + Y! W flips T3 -> -T3 each tick, so W^2 preserves Q, while W swaps L(0) <-> L(-1) and Q(2/3) <-> Q(-1/3) every single tick!!
#   That is why L's ring has length 10 (5 pairs x 2 values of T3) and Q's ring has length 30 (5 places x 3 colours x 2 values of T3)!
#   WAIT A SECOND! That's a HUGE structural point! Let's verify it in code right now!

e_roots = [i for i in range(N) if KIND[i] == 'e^c']
L_roots = [i for i in range(N) if KIND[i] == 'L']
Q_roots = [i for i in range(N) if KIND[i] == 'Q']
uc_roots = [i for i in range(N) if KIND[i] == 'u^c']
dc_roots = [i for i in range(N) if KIND[i] == 'd^c']

# Check W action on Q and L:
say("\n=== Checking W action on Q, u^c, d^c, L, e^c ===")
for nm, rlist in [("e^c", e_roots), ("L", L_roots), ("u^c", uc_roots), ("d^c", dc_roots), ("Q", Q_roots)]:
    same_Q = sum(1 for i in rlist if LA[Widx[i]]['Q'] == LA[i]['Q'])
    say(f"  {nm:4} ({len(rlist):2} roots): W keeps Q on {same_Q}/{len(rlist)}; keeps T3 on {sum(1 for i in rlist if LA[Widx[i]]['T3'] == LA[i]['T3'])}/{len(rlist)}")

# Build the exact E8 walk on (all matter roots or sector) with fixed link {3, 4}:
# Sector 1 (Up-type): Q (30 roots) + u^c (15 roots) = 45 roots (closed under W AND under neutral Higgs {3,4}!).
#   Wait: Higgs Lbar^0 on {3,4} couples Q(+2/3) at 3 <-> u^c at 4 and Q(+2/3) at 4 <-> u^c at 3.
#   Since W flips Q(2/3) <-> Q(-1/3), over a 30-tick day (or 2 ticks) Q(2/3) visits both Q(2/3) and Q(-1/3)!
# Sector 2 (Lepton): e^c (5 roots) + L (20 roots) = 25 roots (closed under W AND under neutral Higgs L^0 on {3,4}!).
# Sector 3 (Place-mode 5+5 or 5+10 simplified model, 16 wires per place, W^2-frame / fixed Q):
#   Let's run BOTH:
#   (1) Full exact E8 root-sector walk on Q + u^c (45 roots x 16 = 720 states) and e^c + L (25 roots x 16 = 400 states) with fixed link {3,4} coupling!
#   (2) Clean 16-wire place-mode model on e^c (5) + L_adj (5) + L_nonadj (5) (or Q_place (5) + u^c_place (5)) where W shifts place p -> p+1 mod 5 (so each site has 16 wires and the unperturbed eigenvalues are exact k=0, +-1, +-2)!

def build_full_sector_walk(root_indices, h_roots, q, m, lam, use_gain=True):
    """States: len(root_indices) * 16.
    Tick: U_tick = (W_perm (x) I16) @ diag_r(Wlag_1tick(g_r, q, m)) @ exp(-i lam H_yukawa).
    H_yukawa couples (r_a, r_b) whenever r_a + r_b + h = 0 for h in h_roots, via eps(r_a, r_b) * X_16 (or I_16)!"""
    #Wait: what wire matrix should H_yukawa use? Let's test both I_16 and X_16 (the Dirac mass swap)!
    idx_map = {r: k for k, r in enumerate(root_indices)}
    M_roots = len(root_indices)
    # Frenkel-Kac cocycle
    E_fk = np.zeros((8, 8), dtype=np.int64)
    for i in range(8):
        for j in range(8):
            if i == j: E_fk[i, j] = 1
            elif i < j: E_fk[i, j] = int(C[i, j]) % 2
    def eps(a, b): return -1 if int(np.asarray(a) @ E_fk @ np.asarray(b)) % 2 else 1

    # Yukawa adjacency matrix on root_indices: since <a,b> = -1 when a+b+h=0, eps(b,a) = -eps(a,b), so Ymat is antisymmetric and i*Ymat is Hermitian!
    Ymat = np.zeros((M_roots, M_roots), dtype=complex)
    for ia, a in enumerate(root_indices):
        for ib, b in enumerate(root_indices):
            h = rid(-(R[a] + R[b]))
            if h is not None and h in h_roots:
                Ymat[ia, ib] = 1j * eps(R[a], R[b])
    assert np.allclose(Ymat, Ymat.T.conj()), "Ymat not hermitian!"

    # Permutation matrix P_W of W on root_indices
    PW = np.zeros((M_roots, M_roots), dtype=complex)
    for ia, a in enumerate(root_indices):
        ib = idx_map[Widx[a]]
        PW[ib, ia] = 1.0

    # Build 16*M_roots operator
    # Free walk step per root:
    U_free = np.zeros((16 * M_roots, 16 * M_roots), dtype=complex)
    for ia, a in enumerate(root_indices):
        ib = idx_map[Widx[a]]
        g_val = int(GAIN[a]) if use_gain else 0
        U_free[16*ib:16*(ib+1), 16*ia:16*(ia+1)] = Wlag_1tick(g_val, q, m)

    # Yukawa unitary exp(-i lam Ymat (x) X_16)
    H_yuk = np.kron(Ymat, X16)
    U_yuk = expm(-1j * lam * H_yuk)
    return U_free @ U_yuk, Ymat, PW

# Exact E8 lepton sector (25 roots = 400x400) and up-quark sector (45 roots = 720x720)
h34_L0    = [i for i in range(N) if KIND[i] == 'L'    and SET[i] == (3, 4) and LA[i]['Q'] == 0]
h34_Lbar0 = [i for i in range(N) if KIND[i] == 'Lbar' and SET[i] == (3, 4) and LA[i]['Q'] == 0]
say("h34_L0:", h34_L0, "h34_Lbar0:", h34_Lbar0)

# Sector 2: e^c (5) + L (20) = 25 roots, 400x400
lep_roots = e_roots + L_roots
RES["part_bc_lepton_sector"] = {}
say("\n=== Lepton sector (25 roots = 400 states) at q=0, m=0.2 ===")
for lam in (0.0, 0.01, 0.03, 0.1, 0.3):
    U_tick, Ymat, PW = build_full_sector_walk(lep_roots, h34_L0, [0,0,0], m_val, lam, use_gain=False)
    ev = np.linalg.eigvals(U_tick)
    # Also look at U_tick^10 (one L-ring period) and U_tick^30 (one day)!
    # At m=0.2, q=0, unperturbed eigenphases are (+/- 0.2 + 2 pi j / L_ring).
    # Let's track splitting around the k=0, +-1, +-2 modes!
    # Wait: compute |eigenphases| of U_tick^30 (at lam=0, U_tick^30 = exp(-i 30 m X16) or similar)!
    # Wait: let's check U_tick^30 at lam=0 vs lam>0!
    U30 = np.linalg.matrix_power(U_tick, 30)
    ev30 = np.sort(np.angle(np.linalg.eigvals(U30)))
    # Also compute distances from unperturbed day angle (+- 30*m mod 2pi)!
    # Wait: 30 * 0.2 = 6.0 rad (< 2*pi)! So all 400 eigenvalues of U30 at lam=0 are +-6.0 mod 2pi = +-0.283185!
    # Even better: use m = 0.05 so 30 * m = 1.5 rad (< pi/2), NO wrapping!
    U_tick_m05, _, _ = build_full_sector_walk(lep_roots, h34_L0, [0,0,0], 0.05, lam, use_gain=False)
    U30_m05 = np.linalg.matrix_power(U_tick_m05, 30)
    ang30 = np.sort(np.abs(np.angle(np.linalg.eigvals(U30_m05))))
    # Effective mass gap / shifts from 30*0.05 = 1.5:
    shifts = np.sort(ang30 - 1.5)
    # Unique rounded shifts
    uniq_s = collections.Counter(round(float(x), 7) for x in shifts)
    say(f"  lam={lam:5.2f} (m=0.05, 30m=1.5): day angle shifts from 1.5 (count): {sorted(uniq_s.items())[:10]} ... max={max(abs(shifts)):.7f}")
    RES["part_bc_lepton_sector"][str(lam)] = sorted((round(float(k), 8), int(v)) for k, v in uniq_s.items())

# Also test U_tick at m = 0.05 for the UP-QUARK sector (Q + u^c = 45 roots, 720 states)
up_roots = Q_roots + uc_roots
RES["part_bc_up_sector"] = {}
say("\n=== Up-quark sector (45 roots = 720 states) at q=0, m=0.05 ===")
for lam in (0.0, 0.01, 0.03, 0.1, 0.3):
    U_tick, Ymat, PW = build_full_sector_walk(up_roots, h34_Lbar0, [0,0,0], 0.05, lam, use_gain=False)
    U30 = np.linalg.matrix_power(U_tick, 30)
    ang30 = np.sort(np.abs(np.angle(np.linalg.eigvals(U30))))
    shifts = np.sort(ang30 - 1.5)
    uniq_s = collections.Counter(round(float(x), 7) for x in shifts)
    say(f"  lam={lam:5.2f} (m=0.05): day angle shifts from 1.5 (count): {sorted(uniq_s.items())[:10]} ... max={max(abs(shifts)):.7f}")
    RES["part_bc_up_sector"][str(lam)] = sorted((round(float(k), 8), int(v)) for k, v in uniq_s.items())

# === Exact 2nd-order analytic & symbolic calculation on the 5-place ring model ===
# On a 5-place ring (e.g. Q_place (5) + u^c_place (5), or e^c (5) + L_adj (5) + L_nonadj (5)):
# Why did we see shifts of O(lam) vs O(lam^2) above? Let's check both analytically on the 5-place model!
# In the 5-place ring (say 5 + 5 = 10 sites, shift P5 on each):
# U_tick = (P5 (x) I2 (x) U16_0) @ exp(-i lam Y_5x5 (x) X16).
# Wait: for the UP sector on {3, 4}: Y_up has nonzeros ONLY at (3, 4) and (4, 3)!
# In Fourier modes k = 0, 1, 2, 3, 4 (frequency 2 pi k / 5):
# Does (Q_k, u^c_k) with the SAME k have the SAME unperturbed frequency omega_k = m + 2 pi k / 5?
# YES! Because BOTH Q and u^c have a 5-cycle, the k-th mode of Q and the k-th mode of u^c are DEGENERATE at q = 0!
# Therefore, ANY coupling matrix V between Q and u^c gives a FIRST-ORDER splitting inside each k-mode equal to +- lam |V_{kk}|, PLUS a SECOND-ORDER shift O(lam^2 / Delta_omega) from coupling k to k' != k!
# Let's compute the EXACT 5x5 matrix of V_{kk'} for:
# (1) Up-type on {3, 4}: Y_34 = |3><4| - |4><3| (antisymmetric!). What is <k| Y_34 |k>?
#     <k| (|3><4| - |4><3|) |k> = (zeta^{-3k} zeta^{4k} - zeta^{-4k} zeta^{3k}) / 5 = (zeta^k - zeta^{-k}) / 5 = 2i sin(2 pi k / 5) / 5!
#     AT k = 0: <0| Y_34 |0> = 0 !! Because 1 - 1 = 0 (antisymmetry!)!
#     So for k = 0: the FIRST-ORDER shift vanishes identically! Does k = 0 get a SECOND-ORDER see-saw shift O(lam^2 / Delta_omega), or does antisymmetry + rank 2 keep modes massless?
# (2) Lepton/Down-type on {3, 4}: e^c_{0,1,2} couples to L_{12, 02, 01} (3 pairs!).
#     For L_adj (pairs {01,12,23,34,40}) vs L_nonadj (pairs {02,13,24,30,41}):
#     {3,4} joins e^c_0 <-> L_{12} (adj), e^c_2 <-> L_{01} (adj), and e^c_1 <-> L_{02} (non-adj)!
#     Let's compute exact eigenvalues of U_5 = (P5 (x) I_n) @ exp(-i lam H_yuk) vs lam symbolically/numerically!

say("\n=== Exact 5-place model: up (5+5) and lepton (5+5+5) with fixed link {3,4} ===")
P5 = np.zeros((5, 5), dtype=float)
for m in range(5): P5[(m + 1) % 5, m] = 1.0
F5 = np.array([[np.exp(2j * np.pi * p * k / 5) / np.sqrt(5) for k in range(5)] for p in range(5)])
# Up-type 5x5 on {3,4}: Y_up[3,4] = 1, Y_up[4,3] = -1 (or Y_up[3,4] = 1 on Q_3 u^c_4, Y_up[4,3] = -1 on Q_4 u^c_3)
Y_up_5 = np.zeros((5, 5), dtype=float)
Y_up_5[3, 4] = 1.0; Y_up_5[4, 3] = -1.0
P5_c = P5.astype(complex)
H_up_10 = np.block([[np.zeros((5,5)), Y_up_5], [Y_up_5.T, np.zeros((5,5))]])
P_10 = np.block([[P5_c, np.zeros((5,5))], [np.zeros((5,5)), P5_c]])

say("  Up 5+5 Fourier diagonal <k|Y_up|k>:", [round(abs(v), 6) for v in np.diag(F5.conj().T @ Y_up_5 @ F5)])
# Wait: check eigenvalues of U_5 = (P_10 @ expm(-1j * lam * H_up_10))^5!
# Notice that U_5 = exp(-i 5 lam H_eff) has eigenvalues exp(-i 5 lam * mu_a)!
RES["part_bc_5place_up"] = {}
for lam in (1e-4, 1e-3, 1e-2, 0.05, 0.1, 0.2):
    U1 = P_10 @ expm(-1j * lam * H_up_10)
    U5 = np.linalg.matrix_power(U1, 5)
    # Also check day (30 ticks = U5^6)
    mus = np.sort(np.abs(np.angle(np.linalg.eigvals(U5)))) / (5.0 * lam)
    say(f"  Up 5+5 lam={lam:7.4f}: |angle(U5)|/(5*lam) = {[round(float(x), 8) for x in mus]}")
    RES["part_bc_5place_up"][str(lam)] = [round(float(x), 9) for x in mus]

# Also test Down/Lepton 5 + 10 (5 places + 10 pairs) with fixed link {3,4}!
# Place/pair shift matrices & lepton flavour matrix helper
pairs = list(itertools.combinations(range(5), 2))
pair_idx = {p: k for k, p in enumerate(pairs)}
P10 = np.zeros((10, 10), dtype=float)
for k, (a, b) in enumerate(pairs):
    npair = tuple(sorted(((a + 1) % 5, (b + 1) % 5)))
    P10[pair_idx[npair], k] = 1.0

def flavour_mat_lept(G, signed=True):
    E_fk = np.zeros((8, 8), dtype=np.int64)
    for i in range(8):
        for j in range(8):
            if i == j: E_fk[i, j] = 1
            elif i < j: E_fk[i, j] = int(C[i, j]) % 2
    def eps(a, b): return -1 if int(np.asarray(a) @ E_fk @ np.asarray(b)) % 2 else 1
    rows = sorted([i for i in range(N) if KIND[i] == 'e^c'], key=lambda i: SET[i])
    cols = sorted([i for i in range(N) if KIND[i] == 'L' and LA[i]['Q'] == -1], key=lambda i: SET[i])
    M = np.zeros((len(rows), len(cols)), dtype=float)
    for ri, a in enumerate(rows):
        for ci, b in enumerate(cols):
            h = rid(-(R[a] + R[b]))
            if h is not None and KIND[h] == 'L' and LA[h]['Q'] == 0 and SET[h] in G:
                M[ri, ci] = eps(R[a], R[b]) if signed else 1.0
    return M

M_lept_34 = flavour_mat_lept({(3, 4)}, signed=True) # shape 5 x 10
H_lp_15 = np.block([[np.zeros((5, 5)), M_lept_34], [M_lept_34.T, np.zeros((10, 10))]])
P_15 = np.block([[P5_c, np.zeros((5, 10))], [np.zeros((10, 5)), P10.astype(complex)]])
RES["part_bc_5place_lept"] = {}
for lam in (1e-4, 1e-3, 1e-2, 0.05, 0.1, 0.2):
    U1 = P_15 @ expm(-1j * lam * H_lp_15)
    U5 = np.linalg.matrix_power(U1, 5)
    mus = np.sort(np.abs(np.angle(np.linalg.eigvals(U5)))) / (5.0 * lam)
    say(f"  Lept 5+10 lam={lam:7.4f}: |angle(U5)|/(5*lam) = {[round(float(x), 8) for x in mus]}")
    RES["part_bc_5place_lept"][str(lam)] = [round(float(x), 9) for x in mus]

# Also test non-degenerate frequency gap between Q and u^c (or e^c and L) or finite m with M(m) at each tick!
# Wait! On the actual walk, U_tick = (P_R (x) Mm(m) @ ...) @ exp(-i lam Y (x) X_16)!
# Let's check what happens to the eigenvalues of U_5 = (P_10 @ (I_10 (x) exp(-i m X_16)) @ exp(-i lam H_up_10 (x) X_16))^5 (or with X_16 vs I_16)!
# Note X_16^2 = I_16, eigenvalues +-1! So on the X_16 = +1 eigenspace, M(m) acts as exp(-i m), which is just an overall phase exp(-i 5 m) on U_5!
# Wait: what if one of the sectors has DIFFERENT m, or what if H_yuk is I_16 vs X_16, or what if the tick shifts e^c (L=5) vs L (L=10) with Q-flip?
# Wait: on the actual E8 rings (400 states for e^c + L, 720 states for Q + u^c) we ALREADY ran U30 at m=0.05! Let's check why the shifts in E8 lepton sector and up sector behaved as they did!
# Let's also check 1-tick eigenvalues of U_tick (full 400 and 720 matrices) at small lam to check for exact see-saw O(lam^2 / Delta_omega)!
RES["part_bc_seesaw_scan"] = {}
for name, roots, hset in [("lept_25", lep_roots, h34_L0), ("up_45", up_roots, h34_Lbar0)]:
    rows_l = []
    for lam in (1e-3, 3e-3, 1e-2, 3e-2, 1e-1):
        U_tick, Ymat, PW = build_full_sector_walk(roots, hset, [0,0,0], 0.05, lam, use_gain=False)
        U30 = np.linalg.matrix_power(U_tick, 30)
        ang30 = np.sort(np.abs(np.angle(np.linalg.eigvals(U30))))
        shifts = np.sort(np.abs(ang30 - 1.5))
        # Find distinct nonzero scales (binned by round to 1e-10)
        nz = sorted(set(round(float(x), 9) for x in shifts if x > 1e-10))
        rows_l.append(dict(lam=lam, min_nz=nz[0] if nz else 0.0, max_nz=nz[-1] if nz else 0.0, unique_nz=nz[:12]))
    RES["part_bc_seesaw_scan"][name] = rows_l
    say(f"  See-saw scan {name}:", [(r['lam'], r['min_nz'], r['max_nz']) for r in rows_l])

# Check exact symbolic 1st & 2nd order effective Hamiltonian of U_5 = prod_{t=4}^0 exp(-i lam H_t) in the 5-place basis for Up and Lept!
lam_s = sp.Symbol('lam', real=True)
# Exact 5x5 Fourier unitary
w5 = sp.exp(2 * sp.pi * sp.I / 5)
# H_avg and Omega2 for Up 5+5:
M_up_sym = sp.Matrix(Y_up_5.astype(int).tolist())
H_up_sym = sp.zeros(10, 10)
H_up_sym[:5, 5:] = M_up_sym
H_up_sym[5:, :5] = M_up_sym.T
P10_sym = sp.zeros(10, 10)
for m in range(5):
    P10_sym[(m+1)%5, m] = 1
    P10_sym[5 + (m+1)%5, 5 + m] = 1
Hs_sym = [P10_sym.T**t * H_up_sym * P10_sym**t for t in range(5)]
H1_up = sum(Hs_sym, sp.zeros(10, 10)) / 5
comm_up = sp.zeros(10, 10)
for t1 in range(5):
    for t2 in range(t1):
        comm_up += Hs_sym[t1]*Hs_sym[t2] - Hs_sym[t2]*Hs_sym[t1]
# U_5 = exp(-i 5 lam (H1 + lam * O2)) -> let's check sign of O2:
# For exp(A) exp(B) = exp(A + B + 1/2 [A, B]), with A = -i lam H_1, B = -i lam H_0: 1/2 [A, B] = -lam^2/2 [H_1, H_0] = -i (5 lam) * (-i lam / 10 [H_1, H_0])
O2_up = -sp.I * comm_up / 10
say("Exact symbolic H1_up charpoly:", sp.factor(H1_up.charpoly(sp.Symbol('x')).as_expr()))
# Evaluate eigenvalues of H1_up + lam * O2_up at lam = 0.01 symbolically (or check O(lam) and O(lam^2)!)
# Wait: H1_up has eigenvalues 0 (mult 2), +-sqrt((5+-sqrt(5))/10) (wait: let's print!)
# Wait: at k=0, H1_up has eigenvalue 0 (2-dimensional: Q_{k=0}, u^c_{k=0})!
# Does O2_up have nonzero matrix elements inside the 2D nullspace of H1_up?! Let's check!
ns_H1 = H1_up.nullspace()
V0 = sp.Matrix.hstack(*ns_H1)
O2_proj = V0.T * O2_up * V0 * (V0.T * V0).inv() # wait V0 columns are orthogonal!
say("Exact O2_up projected onto nullspace of H1_up (k=0):", O2_proj.tolist())
RES["part_bc_symbolic_seesaw_up_k0"] = str(O2_proj.tolist())

json.dump(RES, open(D / "results.json", "w"), indent=1, default=str)
(D / "out.txt").write_text("\n".join(OUT) + "\n")
say(f"Done in {time.time()-T0:.1f}s")
