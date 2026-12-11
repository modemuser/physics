#!/usr/bin/env python3
"""B3 SecondOrderMassesInFull: exact state decomposition, second-order formula,
golden ratio proof, m=0 check, O(lam^3) link scan, and q != 0 mass shells."""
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
C = ln9.C8.astype(np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
def rid(v): return IDX.get(tuple(int(x) for x in v))
W = ln9.W_MAT.astype(np.int64)
Widx = [IDX[tuple(int(x) for x in (W @ r))] for r in R]
LA = ln9.RA['labels']; KIND = [l['kind'] for l in LA]
Y5 = [[int(5 * v) for v in l['yp']] for l in LA]
def involved(v5):
    a = set(abs(x) for x in v5)
    if all(x == 0 for x in v5): return ()
    if 5 in a: return tuple(i for i in range(5) if abs(v5[i]) == 5)
    if 4 in a: return tuple(i for i in range(5) if abs(v5[i]) == 4)
    if 3 in a: return tuple(i for i in range(5) if abs(v5[i]) == 3)
SET = [involved(y) for y in Y5]

C8o = ln9.word12(ln9.OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
Tm0 = np.rint(ln9.BASIS_INV12.T @ (ln9.refl12_root(-ln9.LINKS_INT[0] - th12) @ C8o) @ ln9.BASIS_MAT12.T).astype(np.int64)
gv = Tm0[8, :8].copy()
GAIN = np.array([int(gv @ np.array(r)) for r in ln9.ROOTS])

S8, Rev, X16 = LB.S8, LB.Rev, lib03.X16
Lq, Rq = LB.L, LB.R
def Uh(k, G): k = np.asarray(k, float); return Rev @ LB.blk(LB.A_(k, G), LB.B_(k, G)) @ S8
def Mm(m): return np.cos(m) * np.eye(16) - 1j * np.sin(m) * X16
def Wlag_1tick(g_val, q, m):
    k = g_val * np.asarray(q, float)
    UL = Uh(k, Lq)
    UR_lag = S8 @ Uh(k, Rq) @ S8
    U16 = np.block([[UL, np.zeros((8, 8))], [np.zeros((8, 8)), UR_lag]])
    return Mm(m) @ U16

E_fk = np.zeros((8, 8), dtype=np.int64)
for i in range(8):
    for j in range(8):
        if i == j: E_fk[i, j] = 1
        elif i < j: E_fk[i, j] = int(C[i, j]) % 2
def eps(a, b): return -1 if int(np.asarray(a) @ E_fk @ np.asarray(b)) % 2 else 1

# Exact 5-place and 10-pair shift operators
pairs = list(itertools.combinations(range(5), 2))
pair_idx = {p: k for k, p in enumerate(pairs)}
P5 = np.zeros((5, 5), dtype=float)
for m in range(5): P5[(m + 1) % 5, m] = 1.0
P10 = np.zeros((10, 10), dtype=float)
for k, (a, b) in enumerate(pairs):
    P10[pair_idx[tuple(sorted(((a + 1) % 5, (b + 1) % 5)))], k] = 1.0

def flavour_mat_kind(kind_nm, G, signed=True):
    if kind_nm == 'lept':
        rows = sorted([i for i in range(N) if KIND[i] == 'e^c'], key=lambda i: SET[i])
        cols = sorted([i for i in range(N) if KIND[i] == 'L' and LA[i]['Q'] == -1], key=lambda i: SET[i])
        h_test = lambda h: KIND[h] == 'L' and LA[h]['Q'] == 0 and SET[h] in G
    elif kind_nm == 'up':
        w_q = next(LA[i]['w'] for i in range(N) if KIND[i] == 'Q')
        w_anti = tuple(-x for x in w_q)
        rows = sorted([i for i in range(N) if KIND[i] == 'Q' and LA[i]['Q'] == Fr(2, 3) and LA[i]['w'] == w_q], key=lambda i: SET[i])
        cols = sorted([i for i in range(N) if KIND[i] == 'u^c' and LA[i]['w'] == w_anti], key=lambda i: SET[i])
        h_test = lambda h: KIND[h] == 'Lbar' and LA[h]['Q'] == 0 and SET[h] in G
    elif kind_nm == 'down':
        w_q = next(LA[i]['w'] for i in range(N) if KIND[i] == 'Q')
        w_anti = tuple(-x for x in w_q)
        rows = sorted([i for i in range(N) if KIND[i] == 'Q' and LA[i]['Q'] == Fr(-1, 3) and LA[i]['w'] == w_q], key=lambda i: SET[i])
        cols = sorted([i for i in range(N) if KIND[i] == 'd^c' and LA[i]['w'] == w_anti], key=lambda i: SET[i])
        h_test = lambda h: KIND[h] == 'L' and LA[h]['Q'] == 0 and SET[h] in G
    M = np.zeros((len(rows), len(cols)), dtype=int)
    for ri, a in enumerate(rows):
        for ci, b in enumerate(cols):
            h = rid(-(R[a] + R[b]))
            if h is not None and h_test(h):
                M[ri, ci] = eps(R[a], R[b]) if signed else 1
    return M, [SET[i] for i in rows], [SET[i] for i in cols]

# ==============================================================================
# PART (a) & (b): Exact 5-place model (lept 5+10, up 5+5, down 5+10) on {3,4}
# ==============================================================================
say("=== (a) & (b) Exact 5-place operator and 2nd-order Floquet expansion ===")
RES["part_ab"] = {}

def analyze_5place_sector(kind_nm, link_set):
    M, r_places, c_places = flavour_mat_kind(kind_nm, link_set, signed=True)
    nr, nc = M.shape
    M_sp = sp.Matrix(M.tolist())
    H0 = sp.zeros(nr + nc, nr + nc)
    H0[:nr, nr:] = M_sp
    H0[nr:, :nr] = M_sp.T
    Pr_sp = sp.Matrix((P5 if nr == 5 else P10).astype(int).tolist())
    Pc_sp = sp.Matrix((P5 if nc == 5 else P10).astype(int).tolist())
    P_sp = sp.diag(Pr_sp, Pc_sp)
    # Unitary Floquet operator over 5 ticks:
    # U1 = P @ exp(-i lam H0), so U5 = prod_{t=4}^0 exp(-i lam H_t), where H_t = P^{-t} H0 P^t!
    # Wait: (P exp(-i lam H0))^5 = P^5 exp(-i lam H_4) ... exp(-i lam H_0) with H_t = P^{-t} H0 P^t (since P^5 = I)!
    Hs = [P_sp.T**t * H0 * P_sp**t for t in range(5)]
    H1 = sum(Hs, sp.zeros(nr + nc, nr + nc)) / 5
    # Magnus 2nd order: prod_{t=4}^0 exp(-i lam H_t) = exp(-i 5 lam (H1 + lam * O2 + O(lam^2)))
    # Check sign: exp(-i lam H_4)...exp(-i lam H_0) = exp(-i lam sum H_t - lam^2/2 sum_{t1 > t2} [H_{t1}, H_{t2}] + ...)
    # Wait: -i (5 lam) * (lam * O2) = -lam^2/2 sum_{t1>t2} [H_{t1}, H_{t2}] => O2 = (1 / (10 i)) sum_{t1>t2} [H_{t1}, H_{t2}] = (-i / 10) sum_{t1>t2} [H_{t1}, H_{t2}]!
    comm = sp.zeros(nr + nc, nr + nc)
    for t1 in range(5):
        for t2 in range(t1):
            comm += Hs[t1] * Hs[t2] - Hs[t2] * Hs[t1]
    O2 = -sp.I * comm / 10
    # Note: in degenerate perturbation theory for H_eff(lam) = H1 + lam O2 + lam^2 O3,
    # Wait! Does H_eff ALSO get a 2nd-order Rayleigh-Schrodinger shift from O2 connecting ker(H1) to im(H1), OR wait:
    # Check: (H1 + lam O2) on degenerate subspace ker(H1):
    # Inside P_0 = proj onto ker(H1), effective operator to order lam^2 is:
    #   H_deg^{(2)} = P_0 O2 P_0 - P_0 (Q_0 / H1) ... WAIT! Wait: H1 is order 1 in lam in U5 = exp(-i 5 lam H_eff)!
    # Because H_eff = H1 + lam O2 + lam^2 O3 + ..., H1 has O(1) eigenvalues (non-zero) and O(0) nullspace!
    # An eigenvalue of H_eff = H1 + lam O2 + lam^2 O3 of order O(lam) satisfies:
    #   E_deg(lam) = lam * eig(P_0 O2 P_0) + lam^2 * (...)!
    # Wait! Multiply by 5 lam to get phase of U_5:
    #   angle(U_5) = 5 lam * (E_0 + lam E_1 + ...) = 5 lam * 0 + 5 lam^2 * eig(P_0 O2 P_0)!!
    # So P_0 O2 P_0 IS THE EXACT SECOND-ORDER EFFECTIVE MASS OPERATOR (in units of 5 lam^2)!
    # Wait: let's also check if O(1) off-diagonal coupling O2 between ker(H1) and im(H1) cancels or contributes at O(lam^3) in U_5!
    # By Brillouin-Wigner / Schrieffer-Wolff on H_eff(lam) = H1 + lam O2 + lam^2 O3:
    #   E = eig(lam * P_0 O2 P_0) + O(lam^2) => 5 lam * E = 5 lam^2 eig(P_0 O2 P_0) + O(lam^3)!!
    # Let's verify P_0 O2 P_0 matches numerical eig(U_5) / (5 lam^2) to O(lam)!
    ns = H1.nullspace()
    V0 = sp.Matrix.hstack(*ns) if ns else sp.zeros(nr + nc, 0)
    if ns:
        G0 = V0.T * V0
        # Symmetrized / exact orthogonal projection matrix in V0 basis: G0^{-1} (V0^* O2 V0)
        O2_deg = G0.inv() * (V0.H * O2 * V0)
        cp_O2 = sp.factor(O2_deg.charpoly(sp.Symbol('x')).as_expr())
        eigs_O2 = [complex(ev.evalf()) for ev in O2_deg.eigenvals().keys() for _ in range(O2_deg.eigenvals()[ev])]
    else:
        O2_deg = sp.zeros(0, 0)
        cp_O2 = sp.Integer(1)
        eigs_O2 = []
    cp_H1 = sp.factor(H1.charpoly(sp.Symbol('x')).as_expr())
    # Numerical check at lam = 1e-4, 1e-3, 1e-2
    H0_np = np.array(H0.tolist(), dtype=complex)
    P_np = np.array(P_sp.tolist(), dtype=complex)
    num_check = {}
    for lam in (1e-4, 1e-3, 1e-2):
        U1 = P_np @ expm(-1j * lam * H0_np)
        U5 = np.linalg.matrix_power(U1, 5)
        evals, evecs = np.linalg.eig(U5)
        angs = np.angle(evals)
        order1 = sorted([float(abs(a) / (5 * lam)) for a in angs if abs(a) > 0.1 * 5 * lam])
        light_idx = [idx for idx, a in enumerate(angs) if abs(a) <= 0.1 * 5 * lam]
        order2 = sorted([float(abs(angs[idx]) / (5 * lam**2)) for idx in light_idx])
        num_check[str(lam)] = dict(
            n_order1=len(order1), order1_unique=sorted(set(round(x, 7) for x in order1)),
            n_light=len(light_idx), order2_vals=[round(x, 8) for x in order2],
        )
        if lam == 1e-3:
            # Inspect eigenvectors of nonzero O(lam^2) modes!
            vecs_info = []
            for idx in light_idx:
                val2 = float(abs(angs[idx]) / (5 * lam**2))
                if val2 > 1e-6:
                    v = evecs[:, idx]
                    w_r = [round(float(abs(v[k])**2), 6) for k in range(nr)]
                    w_c = [round(float(abs(v[nr + k])**2), 6) for k in range(nc)]
                    # Projection on Fourier modes of P5 / P10:
                    vecs_info.append(dict(mu2=round(val2, 8), sum_row_w=round(sum(w_r), 6), sum_col_w=round(sum(w_c), 6), row_w=w_r, col_w=w_c))
            num_check["light_vecs_lam1e3"] = vecs_info
    say(f"  [{kind_nm}] M shape {M.shape}: H1 charpoly = {cp_H1}")
    say(f"  [{kind_nm}] nullity(H1)={len(ns)}, O2_deg charpoly = {cp_O2}")
    say(f"  [{kind_nm}] exact |O2_deg eigs| = {sorted(round(abs(x), 8) for x in eigs_O2)}")
    say(f"  [{kind_nm}] num lam=1e-3 light eigs/(5 lam^2) = {num_check['0.001']['order2_vals']}")
    for vi in num_check.get("light_vecs_lam1e3", []):
        say(f"    light vec mu2={vi['mu2']}: sum_row={vi['sum_row_w']}, sum_col={vi['sum_col_w']}, row_w={vi['row_w']}, col_w={vi['col_w']}")
    return dict(H1_charpoly=str(cp_H1), nullity=len(ns), O2_deg_charpoly=str(cp_O2),
                O2_deg_mat=str(O2_deg.tolist()), eigs_O2=sorted(round(abs(x), 10) for x in eigs_O2),
                num_check=num_check, r_places=r_places, c_places=c_places)

for knm in ("up", "down", "lept"):
    RES["part_ab"][knm] = analyze_5place_sector(knm, {(3, 4)})

# ==============================================================================
# Check Fourier-basis formula for lept O2_deg & prove the golden ratio!
# ==============================================================================
say("\n=== Exact Fourier-basis derivation of m_light = lam^2 K / gap (Lepton 5+10) ===")
M_lp, _, _ = flavour_mat_kind('lept', {(3, 4)}, signed=True)
# Decompose 10 pairs into 2 5-cycles:
# P_adj: pairs (0,1), (1,2), (2,3), (3,4), (0,4) -> wait in sorted order, let's build the 2 5-cycles explicitly!
adj_cycle = [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]
non_cycle = [(0, 2), (1, 3), (2, 4), (0, 3), (1, 4)]
col_order = [pair_idx[p] for p in adj_cycle] + [pair_idx[p] for p in non_cycle]
M_lp_ord = M_lp[:, col_order]
say("  M_lept(3,4) with cols [adj(01,12,23,34,04) | non(02,13,24,03,14)]:")
for row in M_lp_ord:
    say("   ", row.tolist())
RES["part_ab"]["M_lept_34_ordered"] = M_lp_ord.tolist()

# Also compute on the 5-cycle in exact Fourier space:
w5 = sp.exp(2 * sp.pi * sp.I / 5)
F5_sp = sp.Matrix([[w5**(p * k) / sp.sqrt(5) for k in range(5)] for p in range(5)])
F15_sp = sp.diag(F5_sp, F5_sp, F5_sp)
M_sp = sp.Matrix(M_lp_ord.tolist())
H_ord = sp.zeros(15, 15)
H_ord[:5, 5:] = M_sp
H_ord[5:, :5] = M_sp.T
H_F = sp.simplify(F15_sp.H * H_ord * F15_sp)
# Diagonal blocks in Fourier modes k=0..4 are the 5 3x3 blocks (e^c_k, L_adj_k, L_non_k)!
# Off-diagonal blocks (k != k') have gaps omega_{k'} - omega_k = 2 pi (k' - k) / 5!
# Wait: look at Magnus O2 in terms of Fourier blocks V_{k, k'}:
# In U_5 = prod_{t=4}^0 exp(-i lam H_t), what is the exact relation between O2 in ker(H1) and sum_{k' != k} V_{k,k'} V_{k',k} / (something)?
# Let's compute! Recall sum_{t=4}^0 e^{i a t} ... Wait: in U_5 = (P exp(-i lam H_ord))^5,
# each Fourier sector k has unperturbed phase P |k> = e^{-i 2 pi k / 5} |k> (since P shifts p -> p+1)!
# Let's check exact eigenvalues of U1 = P @ exp(-i lam H_ord) directly in Q(sqrt 5)!
# Compute U5 in the k=0..4 Fourier basis explicitly!
Hs_F = []
P_ord_F = sp.diag(*([w5**(-k) for k in range(5)] * 3)) # check!
P5_ord = sp.diag(sp.Matrix(P5.astype(int).tolist()), sp.Matrix(P5.astype(int).tolist()), sp.Matrix(P5.astype(int).tolist()))
say("  Is F15^* P5_ord F15 diagonal?", sp.simplify(F15_sp.H * P5_ord * F15_sp).is_diagonal())
P5_diag = [sp.simplify((F15_sp.H * P5_ord * F15_sp)[i, i]) for i in range(15)]
say("  P5_diag[:5] =", P5_diag[:5])
# In Magnus 2nd order: sum_{0 <= t2 < t1 <= 4} [H_{t1}, H_{t2}] = sum_{k' != k} [H_{k, k'}, H_{k', k}] * sum_{0 <= t2 < t1 <= 4} zeta^{(k-k')(t1 - t2)}!
# Wait: for m = zeta^d (d = k - k' != 0 mod 5), what is C(d) = sum_{0 <= t2 < t1 <= 4} m^{t1 - t2}?
# Let s = t1 - t2 in {1,2,3,4}: there are (5 - s) pairs!
# sum_{s=1}^4 (5 - s) m^s = 5 (m + m^2 + m^3 + m^4) - (m + 2m^2 + 3m^3 + 4m^4)
# Wait: m + m^2 + m^3 + m^4 = -1, and sum_{s=1}^4 s m^s = 5 / (m - 1)! Let's check!
# Indeed: (m - 1) sum_{s=1}^4 s m^s = sum_{s=1}^4 s m^{s+1} - sum_{s=1}^4 s m^s = 4 m^5 - sum_{s=1}^4 m^s = 4 - (-1) = 5!
# So sum_{s=1}^4 (5 - s) m^s = -5 - 5 / (m - 1) = -5 m / (m - 1) = -5 / (1 - m^{-1}) = 5 / (m^{-1} - 1) = -5/2 - 5i/2 cot(pi d / 5)!!
# Wait: because only the antisymmetric part in (k, k') enters [H_{k,k'}, H_{k',k}], we take (C(d) - C(-d)) / 2 = -5i/2 cot(pi d / 5)!!
# And dividing by (-i / 10) gives O2_{k, k} = sum_{k' != k} (1 / 4) cot(pi (k - k') / 5) * H_{k, k'} H_{k', k} ... let's check sign & factor with SymPy!!
for d in range(1, 5):
    c_d = sum((5 - s) * w5**(d * s) for s in range(1, 5))
    say(f"  d={d}: sum (5-s) w^(ds) = {sp.simplify(c_d)}, real={sp.simplify(sp.re(c_d))}, imag/cot={sp.simplify(sp.im(c_d) / sp.cot(sp.pi * d / 5))}")

# ==============================================================================
# PART (c): Full E8 sectors + m = 0 check (is lambda alone a mass?)
# ==============================================================================
say("\n=== (c) Full E8 sectors & m = 0 check ===")
e_roots = [i for i in range(N) if KIND[i] == 'e^c']
L_roots = [i for i in range(N) if KIND[i] == 'L']
Q_roots = [i for i in range(N) if KIND[i] == 'Q']
uc_roots = [i for i in range(N) if KIND[i] == 'u^c']
dc_roots = [i for i in range(N) if KIND[i] == 'd^c']
h34_L0 = [i for i in range(N) if KIND[i] == 'L' and SET[i] == (3, 4) and LA[i]['Q'] == 0]
h34_Lbar0 = [i for i in range(N) if KIND[i] == 'Lbar' and SET[i] == (3, 4) and LA[i]['Q'] == 0]

def build_full_sector_walk(root_indices, h_roots, q, m, lam, use_gain=True):
    idx_map = {r: k for k, r in enumerate(root_indices)}
    M_roots = len(root_indices)
    Ymat = np.zeros((M_roots, M_roots), dtype=complex)
    for ia, a in enumerate(root_indices):
        for ib, b in enumerate(root_indices):
            h = rid(-(R[a] + R[b]))
            if h is not None and h in h_roots:
                Ymat[ia, ib] = 1j * eps(R[a], R[b])
    U_free = np.zeros((16 * M_roots, 16 * M_roots), dtype=complex)
    for ia, a in enumerate(root_indices):
        ib = idx_map[Widx[a]]
        g_val = int(GAIN[a]) if use_gain else 0
        U_free[16*ib:16*(ib+1), 16*ia:16*(ia+1)] = Wlag_1tick(g_val, q, m)
    U_yuk = expm(-1j * lam * np.kron(Ymat, X16))
    return U_free @ U_yuk

RES["part_c_m0"] = {}
for name, roots, hset in [
    ("lept_25", e_roots + L_roots, h34_L0),
    ("up_45", Q_roots + uc_roots, h34_Lbar0),
    ("down_45", Q_roots + dc_roots, h34_L0),
]:
    RES["part_c_m0"][name] = {}
    for m_val in (0.0, 0.05):
        rows_m = []
        for lam in (0.01, 0.03, 0.1):
            U_tick = build_full_sector_walk(roots, hset, [0,0,0], m_val, lam, use_gain=False)
            U30 = np.linalg.matrix_power(U_tick, 30)
            ang30 = np.abs(np.angle(np.linalg.eigvals(U30)))
            shifts = np.sort(np.abs(ang30 - 30.0 * m_val))
            nz = sorted(set(round(float(x), 8) for x in shifts if x > 1e-10))
            n_zero = int(np.sum(shifts <= 1e-10))
            # Classify O(lam) vs O(lam^2) using ratios between lam=0.01 and 0.03
            rows_m.append(dict(lam=lam, n_exact_zero=n_zero, uniq_shifts_30=nz[:10], min_nz=nz[0] if nz else 0.0, max_nz=nz[-1] if nz else 0.0))
        RES["part_c_m0"][name][f"m={m_val}"] = rows_m
        say(f"  {name} m={m_val}: lam=0.01 min={rows_m[0]['min_nz']} max={rows_m[0]['max_nz']} n0={rows_m[0]['n_exact_zero']}; lam=0.03 min={rows_m[1]['min_nz']} (ratio={rows_m[1]['min_nz']/rows_m[0]['min_nz'] if rows_m[0]['min_nz'] else 0:.2f})")

# Also check full-E8 lept_25 eigenvector decomposition at m=0.05, q=0!
say("\n=== Full E8 lept_25 (25 roots = 400 states) & up_45 (720 states) light mode content ===")
U_tick_lp = build_full_sector_walk(e_roots + L_roots, h34_L0, [0,0,0], 0.05, 0.01, use_gain=False)
U30_lp = np.linalg.matrix_power(U_tick_lp, 30)
ev_lp, vec_lp = np.linalg.eig(U30_lp)
angs_lp = np.abs(np.angle(ev_lp)) - 1.5
# Group by |shift|
by_shift = collections.defaultdict(list)
for i in range(len(angs_lp)):
    by_shift[round(float(abs(angs_lp[i])), 7)].append(i)
lep_25_decomp = []
for sh, idxs in sorted(by_shift.items()):
    # Sum probabilities across degenerate subspace to be basis-invariant
    V = vec_lp[:, idxs]
    P = V @ np.linalg.pinv(V) # wait orthonormalize!
    Q_orth, _ = np.linalg.qr(V)
    diag_probs = np.sum(np.abs(Q_orth)**2, axis=1).real
    by_root = [float(np.sum(diag_probs[16*k:16*(k+1)])) for k in range(25)]
    by_kind = collections.defaultdict(float)
    by_place = collections.defaultdict(float)
    for k, ridx in enumerate(e_roots + L_roots):
        by_kind[(KIND[ridx], str(LA[ridx]['Q']))] += by_root[k]
        by_place[SET[ridx]] += by_root[k]
    wL = float(sum(diag_probs[16*k:16*k+8].sum() for k in range(25)))
    wR = float(sum(diag_probs[16*k+8:16*k+16].sum() for k in range(25)))
    info = dict(shift=sh, mult=len(idxs), L_wt=round(wL, 4), R_wt=round(wR, 4),
                kinds={f"{k[0]}({k[1]})": round(v, 4) for k, v in sorted(by_kind.items()) if v > 1e-4},
                places={str(k): round(v, 4) for k, v in sorted(by_place.items()) if v > 1e-4})
    lep_25_decomp.append(info)
    say(f"  lept_25 shift={sh:.7f} mult={len(idxs):3}: L/R=({wL:.1f},{wR:.1f}) kinds={info['kinds']} places={info['places']}")
RES["part_a_full_e8_lept25"] = lep_25_decomp

# ==============================================================================
# PART (d): Third-order scan over link sets ({3,4}, {3,4}+1 triple link, path 0-1-2-3-4)
# ==============================================================================
say("\n=== (d) Link-set scan for orders 1, 2, 3, never (on 5-place models & full E8) ===")
SCAN_SETS = [
    ("fixed_34", {(3, 4)}),
    ("34_plus_01", {(3, 4), (0, 1)}),
    ("34_plus_02", {(3, 4), (0, 2)}),
    ("34_plus_12", {(3, 4), (1, 2)}),
    ("path_01234", {(0, 1), (1, 2), (2, 3), (3, 4)}),
]
RES["part_d_scan"] = {}
for sname, lset in SCAN_SETS:
    RES["part_d_scan"][sname] = {}
    for knm in ("up", "down", "lept"):
        M, _, _ = flavour_mat_kind(knm, lset, signed=True)
        nr, nc = M.shape
        H0_np = np.zeros((nr + nc, nr + nc), dtype=complex)
        H0_np[:nr, nc*0+nr:] = M
        H0_np[nr:, :nr] = M.T
        Pr = P5 if nr == 5 else P10
        Pc = P5 if nc == 5 else P10
        P_np = np.block([[Pr, np.zeros((nr, nc))], [np.zeros((nc, nr)), Pc]]).astype(complex)
        # Measure log-log slope of eigenvalues vs lam at lam = 3e-3, 1e-2, 3e-2
        lams = [3e-3, 1e-2, 3e-2]
        evals_by_lam = []
        for lam in lams:
            U5 = np.linalg.matrix_power(P_np @ expm(-1j * lam * H0_np), 5)
            angs = np.sort(np.abs(np.angle(np.linalg.eigvals(U5))))
            evals_by_lam.append(angs)
        orders = collections.Counter()
        sample_modes = []
        for idx in range(nr + nc):
            a1, a2, a3 = evals_by_lam[0][idx], evals_by_lam[1][idx], evals_by_lam[2][idx]
            if a3 < 1e-11:
                orders["never"] += 1
            else:
                slope = math.log(a3 / max(a1, 1e-16)) / math.log(lams[2] / lams[0])
                ord_round = round(slope)
                orders[f"O(lam^{ord_round})"] += 1
                sample_modes.append((ord_round, round(float(a2 / (5 * lams[1]**ord_round)), 6)))
        # Group non-zero modes into pairs (+-mu) -> generations/modes
        say(f"  [{sname:12}] {knm:4}: counts={dict(sorted(orders.items()))} coeffs={collections.Counter(sample_modes)}")
        RES["part_d_scan"][sname][knm] = dict(counts=dict(orders), modes=[list(x) for x in sample_modes])

# Also run the full E8 root-sector scan (m=0.05) on the same 5 link sets!
RES["part_d_full_e8"] = {}
for sname, lset in SCAN_SETS:
    RES["part_d_full_e8"][sname] = {}
    for knm, roots, hfilt in [
        ("up_45", Q_roots + uc_roots, lambda h: KIND[h] == 'Lbar' and LA[h]['Q'] == 0 and SET[h] in lset),
        ("down_45", Q_roots + dc_roots, lambda h: KIND[h] == 'L' and LA[h]['Q'] == 0 and SET[h] in lset),
        ("lept_25", e_roots + L_roots, lambda h: KIND[h] == 'L' and LA[h]['Q'] == 0 and SET[h] in lset),
    ]:
        h_roots = [i for i in range(N) if hfilt(i)]
        lams = [3e-3, 1e-2, 3e-2]
        shifts_by_lam = []
        for lam in lams:
            U30 = np.linalg.matrix_power(build_full_sector_walk(roots, h_roots, [0,0,0], 0.05, lam, use_gain=False), 30)
            sh = np.sort(np.abs(np.abs(np.angle(np.linalg.eigvals(U30))) - 1.5))
            shifts_by_lam.append(sh)
        orders = collections.Counter()
        for idx in range(len(roots) * 16):
            a1, a3 = shifts_by_lam[0][idx], shifts_by_lam[2][idx]
            if a3 < 1e-10: orders["never"] += 1
            else:
                slope = math.log(a3 / max(a1, 1e-16)) / math.log(lams[2] / lams[0])
                orders[f"O(lam^{round(slope)})"] += 1
        say(f"  [E8 {sname:12}] {knm:7}: counts={dict(sorted(orders.items()))}")
        RES["part_d_full_e8"][sname][knm] = dict(orders)

# ==============================================================================
# PART (e): q != 0 dispersion and speeds of light O(lam^2) modes!
# ==============================================================================
say("\n=== (e) q != 0 mass shells and effective speeds (with full GAIN on E8 walk!) ===")
# Test both: (1) 5-place model with 16-wire lagged walk (constant gain g=1,2 vs true E8 gains),
# (2) Full E8 lept_25 (400 states) with REAL gains GAIN[r] at m=0.05, lam=0.02, q along x and [1,1,1]!
RES["part_e_q_nonzero"] = {}
for name, roots, hset in [("lept_25", e_roots + L_roots, h34_L0), ("up_45", Q_roots + uc_roots, h34_Lbar0)]:
    U0_tick = build_full_sector_walk(roots, hset, [0,0,0], 0.05, 0.05, use_gain=True)
    Ux_tick = build_full_sector_walk(roots, hset, [0.02, 0, 0], 0.05, 0.05, use_gain=True)
    Ud_tick = build_full_sector_walk(roots, hset, [0.02/math.sqrt(3)]*3, 0.05, 0.05, use_gain=True)
    U30_0 = np.linalg.matrix_power(U0_tick, 30)
    U30_x = np.linalg.matrix_power(Ux_tick, 30)
    U30_d = np.linalg.matrix_power(Ud_tick, 30)
    # Match eigenstates at q=0 with q!=0 via max overlap!
    ev0, vec0 = np.linalg.eig(U30_0)
    evx, vecx = np.linalg.eig(U30_x)
    evd, vecd = np.linalg.eig(U30_d)
    # Also compute bare (lam=0) q!=0 shifts for reference!
    Ux0_tick = build_full_sector_walk(roots, hset, [0.02, 0, 0], 0.05, 0.0, use_gain=True)
    ang0 = np.abs(np.angle(ev0))
    # Group unique q=0 frequencies and compute delta(ang)/q^2 along x and diag
    uniq_0 = sorted(set(round(float(x), 7) for x in ang0))
    # Wait: use Rayleigh quotient <v| U30(q) |v> or Hungarian matching? Even cleaner: match within small q=0.02 using overlap!
    # For each degenerate eigenspace of U30_0, diagonalize P_sub U30(q) P_sub (degenerate perturbation!)
    by_ang0 = collections.defaultdict(list)
    for i, a in enumerate(ang0):
        by_ang0[round(float(a), 7)].append(i)
    shell_rows = []
    for a_val, idxs in sorted(by_ang0.items()):
        V, _ = np.linalg.qr(vec0[:, idxs])
        ex_sub = np.angle(np.linalg.eigvals(V.conj().T @ U30_x @ V))
        ed_sub = np.angle(np.linalg.eigvals(V.conj().T @ U30_d @ V))
        # Match sign of angle of V^H U30_0 V
        e0_sub = np.angle(np.linalg.eigvals(V.conj().T @ U30_0 @ V))
        # Curvature: delta(|angle|) / q^2 for q = 0.02 (note degenerate split can shift slightly)
        dx = sorted(round(float((abs(x) - a_val) / (0.02**2)), 4) for x in ex_sub)
        dd = sorted(round(float((abs(x) - a_val) / (0.02**2)), 4) for x in ed_sub)
        shell_rows.append(dict(ang30_q0=a_val, shift_from_1p5=round(a_val - 1.5, 7), mult=len(idxs),
                               curv_x_uniq=sorted(set(dx))[:6], curv_d_uniq=sorted(set(dd))[:6]))
    RES["part_e_q_nonzero"][name] = shell_rows
    say(f"  {name} (lam=0.05, m=0.05, real GAINs):")
    for sr in shell_rows:
        say(f"    ang0={sr['ang30_q0']:.7f} (sh={sr['shift_from_1p5']:+.7f}) mult={sr['mult']:3}: d|ang|/dq^2 x={sr['curv_x_uniq'][:4]}, d={sr['curv_d_uniq'][:4]}")

json.dump(RES, open(D / "results.json", "w"), indent=1, default=str)
(D / "out.txt").write_text("\n".join(OUT) + "\n")
say(f"Done in {time.time()-T0:.1f}s")
