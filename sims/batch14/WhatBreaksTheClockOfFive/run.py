#!/usr/bin/env python3
"""B1 WhatBreaksTheClockOfFive: day operator on the 5 tens and 10 five-bars under static & co-rotating links,
W^5 stopped, and anomaly-free chiral sets under W_7, W_7 W^5, <W^5, W_7^4>. Exact where marked."""
import sys, json, collections, itertools, time, math
sys.dont_write_bytecode = True
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch9")
sys.path.insert(0, ROOT + "/sims/batch7")
import numpy as np
import sympy as sp
from fractions import Fraction as Fr
from pathlib import Path
from sympy.combinatorics import Permutation, PermutationGroup
import lib_batch9 as ln9
import lib_hinge as lh

D = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
T0 = time.time()

R = np.array(ln9.ROOTS, dtype=np.int64); N = 240
C = ln9.C8.astype(np.int64); I8 = np.eye(8, dtype=np.int64)
PR = R @ C @ R.T
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
NEG = np.array([IDX[tuple(-int(v) for v in r)] for r in R])
def rid(v): return IDX.get(tuple(int(x) for x in v))
def ip(u, v): return int(np.asarray(u) @ C @ np.asarray(v))
def fip(u, v): return sum(Fr(u[i]) * int(C[i, j]) * Fr(v[j]) for i in range(8) for j in range(8) if C[i, j])
def refl(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C @ r)
S = {k: refl(I8[k - 1]) for k in range(1, 9)}
def word(ws, sth):
    M = I8.copy()
    for k in ws: M = (sth if k == 0 else S[k]) @ M
    return M
def perm(M): return np.array([IDX[tuple(int(v) for v in (M @ r))] for r in R], dtype=np.int64)
def mpow(M, k):
    o = I8.copy()
    for _ in range(k): o = M @ o
    return o

TH = {8: np.array([2, 3, 4, 6, 5, 4, 3, 2]), 7: np.array([2, 2, 3, 4, 3, 2, 1, 0]), 6: np.array([1, 2, 2, 3, 2, 1, 0, 0])}
STH = {n: refl(TH[n]) for n in TH}
OUTW = {n: [4, 2, 3, 5, 1] + list(range(6, n + 1)) + [0] for n in (6, 7, 8)}
W = ln9.W_MAT.astype(np.int64)
W7 = word(OUTW[7], STH[7])
W6 = word(OUTW[6], STH[6])
W5 = mpow(W, 5); W6p = mpow(W, 6); W74 = mpow(W7, 4); W63 = mpow(W6, 3)

LA = ln9.RA['labels']; KIND = [l['kind'] for l in LA]
YAv = tuple(ln9.RA['Yv'])
cT = [tuple(x) for x in ln9.RA['c_turn']]
Y5 = [[int(5 * v) for v in l['yp']] for l in LA]
def involved(v5):
    a = set(abs(x) for x in v5)
    if all(x == 0 for x in v5): return ()
    if 5 in a: return tuple(i for i in range(5) if abs(v5[i]) == 5)
    if 4 in a: return tuple(i for i in range(5) if abs(v5[i]) == 4)
    if 3 in a: return tuple(i for i in range(5) if abs(v5[i]) == 3)
SET = [involved(y) for y in Y5]
Qch = [LA[i]['Q'] for i in range(N)]

# Frenkel-Kac cocycle (as run 1871)
E = np.zeros((8, 8), dtype=np.int64)
for i in range(8):
    for j in range(8):
        if i == j: E[i, j] = 1
        elif i < j: E[i, j] = int(C[i, j]) % 2
def eps(a, b): return -1 if int(np.asarray(a) @ E @ np.asarray(b)) % 2 else 1

# One-colour blocks for up, down, lept (as run 1871)
pairs = list(itertools.combinations(range(5), 2))
TYPES = {
 'up':   (lambda i: KIND[i] == 'Q' and Qch[i] == Fr(2, 3), lambda i: KIND[i] == 'u^c', lambda h: KIND[h] == 'Lbar' and Qch[h] == 0),
 'down': (lambda i: KIND[i] == 'Q' and Qch[i] == Fr(-1, 3), lambda i: KIND[i] == 'd^c', lambda h: KIND[h] == 'L' and Qch[h] == 0),
 'lept': (lambda i: KIND[i] == 'e^c', lambda i: KIND[i] == 'L' and Qch[i] == -1, lambda h: KIND[h] == 'L' and Qch[h] == 0),
}
def block(rs, cs, hs):
    rows = [i for i in range(N) if rs(i)]; cols = [i for i in range(N) if cs(i)]
    ent = {}
    for ri, a in enumerate(rows):
        for ci, b in enumerate(cols):
            h = rid(-(R[a] + R[b]))
            if h is not None and hs(h): ent[(ri, ci)] = (eps(R[a], R[b]), SET[h])
    return rows, cols, ent
def components(rows, cols, ent):
    par = list(range(len(rows) + len(cols)))
    def f(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for (r, c) in ent: par[f(r)] = f(len(rows) + c)
    comp = collections.defaultdict(list)
    for x in range(len(rows) + len(cols)): comp[f(x)].append(x)
    return [c for c in comp.values() if any(x < len(rows) for x in c) and any(x >= len(rows) for x in c)]

SUB = {}
for nm in ('up', 'down', 'lept'):
    rows, cols, ent = block(*TYPES[nm])
    if nm in ('up', 'down'):
        c0 = components(rows, cols, ent)[0]
        rows0, cols0 = rows, cols
        rows = [rows0[x] for x in c0 if x < len(rows0)]
        cols = [cols0[x - len(rows0)] for x in c0 if x >= len(rows0)]
    # Sort rows by SET[i] and cols by SET[j] for clean place indexing
    rows.sort(key=lambda i: SET[i])
    cols.sort(key=lambda i: SET[i])
    SUB[nm] = (rows, cols)
    say(f"Block {nm}: {len(rows)} rows {[SET[i] for i in rows]}, {len(cols)} cols {[SET[i] for i in cols]}")

def flavour_mat(nm, G, signed=True):
    rows, cols = SUB[nm]
    hs = TYPES[nm][2]
    M = np.zeros((len(rows), len(cols)), dtype=float)
    for ri, a in enumerate(rows):
        for ci, b in enumerate(cols):
            h = rid(-(R[a] + R[b]))
            if h is not None and hs(h) and SET[h] in G:
                M[ri, ci] = eps(R[a], R[b]) if signed else 1.0
    return M

# Place shift matrix P5 on 5 places: m -> (m+1)%5, so (P5 v)[(m+1)%5] = v[m]
P5 = np.zeros((5, 5), dtype=float)
for m in range(5): P5[(m + 1) % 5, m] = 1.0
# Pair shift matrix P10 on 10 pairs sorted lexicographically
P10 = np.zeros((10, 10), dtype=float)
pair_idx = {p: k for k, p in enumerate(pairs)}
for k, (a, b) in enumerate(pairs):
    npair = tuple(sorted(((a + 1) % 5, (b + 1) % 5)))
    P10[pair_idx[npair], k] = 1.0

# Also construct signed permutation matrices of W on rows/cols directly (including cocycle sign? Wait: check how W permutes roots!)
# For the place-level walk: W shifts place m -> m+1 mod 5 on tens and {a,b} -> {a+1, b+1} mod 5 on five-bars.
# Let's test BOTH: (i) pure geometric shift P_rows, P_cols in place basis; (ii) direct W action on the chosen root representatives? Wait: W permutes colours too (W^3 fixes colour? No, W^10 is colour clock, W^6 fixes colour, W^5 doesn't fix colour)! Wait: W permutes the 3 colour blocks!
# That's why Working in place-basis (one colour) uses P5 on tens and P10 on five-bars!

def sv_list(M):
    return [round(float(x), 8) for x in np.sort(np.linalg.svd(M, compute_uv=False))[::-1]]

def make_dirac_step(M, lam, P_R, P_C):
    """Build 1-tick unitary or linear mass step on (R_chiral, L_chiral) = (tens, tens) or (tens, 5bars).
    Here M has shape (nR, nC). Wait: for up-type nR=5, nC=5; for down/lept nR=5, nC=10.
    In 2-component chiral Dirac step: H_mass = [[0, M], [M^T, 0]] (hermitian!),
    and U_tick(lam) = diag(P_R, P_C) @ exp(-i lam H_mass), OR U_tick = exp(-i lam H_mass) @ diag(P_R, P_C).
    Over 30 ticks: U_day = U_tick^30 = exp(-i 30 lam M_eff) since diag(P_R, P_C)^30 = I!
    So M_eff = (i / (30 lam)) log(U_day) or simply extract singular values of the off-diagonal block / eigenvalues of U_day!
    Wait: also compute exact perturbative expansion of U_tick^5 (since P_R^5 = I, P_C^5 = I):
    U_5 = prod_{t=4}^0 (P * (I - i lam H - lam^2/2 H^2)) = P^5 (I - i lam sum_{t=0}^4 H_t - lam^2 (sum_{t1>t2} H_{t1} H_{t2} + 1/2 sum H_t^2) ...)
    where H_t = P^{-t} H P^t!
    Since P^5 = I, U_30 = (U_5)^6!
    Let's check both U_5 = prod (P * exp(-i lam H)) AND non-unitary (1 + lam M) / additive mass transfer!"""
    nR, nC = M.shape
    H = np.zeros((nR + nC, nR + nC), dtype=complex)
    H[:nR, nR:] = M
    H[nR:, :nR] = M.T.conj()
    P = np.block([[P_R, np.zeros((nR, nC))], [np.zeros((nC, nR)), P_C]])
    return H, P

def unitary_day_analysis(nm, link_set, lams=(0.01, 0.05, 0.2, 0.5), signed=True):
    M = flavour_mat(nm, set(link_set), signed=signed)
    P_R = P5
    P_C = P5 if nm == 'up' else P10
    H, P = make_dirac_step(M, 0.0, P_R, P_C)
    # H_t = P^{-t} H P^t for t=0..4
    Hs = [np.linalg.matrix_power(P.T, t) @ H @ np.linalg.matrix_power(P, t) for t in range(5)]
    H_avg = sum(Hs) / 5.0
    # 1st order effective Hamiltonian is H_avg!
    # 2nd order BCH / Magnus for U_5 = prod_{t=4}^0 exp(-i lam H_t) (note U_tick = P exp(-i lam H), so U_5 = P^5 prod = prod_{t=4}^0 exp(-i lam P^{-t} H P^t) Wait: let's check order!)
    # U_tick = P * E, U_tick^5 = (P E)(P E)(P E)(P E)(P E) = P^5 (P^{-4} E P^4)(P^{-3} E P^3)(P^{-2} E P^2)(P^{-1} E P^1) E
    # Wait: let's check: P E P E = P^2 (P^{-1} E P) E. Yes! So U_5 = E_4 E_3 E_2 E_1 E_0 with E_t = P^{-t} exp(-i lam H) P^t = exp(-i lam H_t)!
    # Magnus expansion for U_5 = exp(-i 5 lam (Omega_1 + lam Omega_2 + ...)):
    # 5 Omega_1 = sum_{t=0}^4 H_t -> Omega_1 = H_avg.
    # -i 5 lam^2 Omega_2 = (-i lam)^2 / 2 * sum_{4 >= t1 > t2 >= 0} [H_{t1}, H_{t2}] (with -i H_t: [(-i H_t1), (-i H_t2)] = -[H_t1, H_t2]),
    # so 5 Omega_2 = (i / 2) * sum_{t1 > t2} [H_{t1}, H_{t2}]! Wait: let's verify numerically against exact expm!
    comm_sum = np.zeros_like(H)
    for t1 in range(5):
        for t2 in range(t1):
            comm_sum += (Hs[t1] @ Hs[t2] - Hs[t2] @ Hs[t1])
    Omega2 = (1j / 2.0) * comm_sum / 5.0
    # Wait: check sign of Omega2 by comparing expm(-i*5*lam*(H_avg + lam*Omega2)) vs U_5!
    from scipy.linalg import expm, logm
    lam_test = 1e-4
    U5_test = np.eye(H.shape[0], dtype=complex)
    for t in range(5):
        U5_test = U5_test @ expm(-1j * lam_test * Hs[4 - t])
    # Check both signs of Omega2
    err_minus = np.max(np.abs(U5_test - expm(-1j * 5 * lam_test * (H_avg - lam_test * Omega2))))
    err_plus  = np.max(np.abs(U5_test - expm(-1j * 5 * lam_test * (H_avg + lam_test * Omega2))))
    sgn_O2 = -1.0 if err_minus < err_plus else 1.0
    Omega2 = sgn_O2 * Omega2
    # Check eigenvalues of H_avg and H_avg + lam*Omega2
    evals_1 = np.sort(np.abs(np.linalg.eigvalsh(H_avg)))[::-1]
    # Also note off-diagonal block of H_avg:
    nR = M.shape[0]
    M_avg = H_avg[:nR, nR:]
    sv_1 = sv_list(M_avg)
    res_lams = {}
    for lam in lams:
        U1 = P @ expm(-1j * lam * H)
        U30 = np.linalg.matrix_power(U1, 30)
        # Eigenphases of U30 divided by (30 * lam):
        ev = np.linalg.eigvals(U30)
        angs = np.sort(np.abs(np.angle(ev)))[::-1] / (30.0 * lam)
        # Also 2nd order effective H_2 = H_avg + lam * Omega2
        ev2 = np.sort(np.abs(np.linalg.eigvalsh(H_avg + lam * Omega2)))[::-1]
        res_lams[str(lam)] = dict(
            eff_masses_exact_day=[round(float(x), 7) for x in angs],
            eff_masses_2nd_order=[round(float(x), 7) for x in ev2],
            max_2nd_order_U5_err=float(np.max(np.abs(np.linalg.matrix_power(U1, 5) - expm(-1j * 5 * lam * (H_avg + lam * Omega2)))))
        )
    # Also exposure share per generation over 30 ticks (how many ticks out of 30 a ten at place p sees a nonzero entry in M(t))
    # Under W: place p at t=0 visits (p+t)%5, wait in static frame, M stays at link_set, so place p_0 sits at W^t(p_0) at tick t!
    # Every p_0 visits each of the 5 places 6 times in 30 ticks!
    exposure = [sum(6 for m in range(5) if np.any(M[m] != 0)) for _ in range(5)]
    return dict(sv_1st_order=sv_1, H_avg_abs_evals=[round(float(x), 7) for x in evals_1],
                Omega2_norm=float(np.linalg.norm(Omega2)), err_test=[float(err_minus), float(err_plus)],
                exposure_per_place_in_30=exposure, finite_lam=res_lams)

say("=== (a) Static non-W-invariant link sets over 30-tick day ===")
LINK_SETS = {
    "one_link_34": [(3, 4)],
    "triangle_012": [(0, 1), (1, 2), (0, 2)],
    "triangle_plus_34": [(0, 1), (1, 2), (0, 2), (3, 4)],
}
RES["part_a"] = {}
for gname, lset in LINK_SETS.items():
    RES["part_a"][gname] = {}
    for nm in ("up", "down", "lept"):
        for sgn in (True, False):
            tag = f"{nm}_{'signed' if sgn else 'unsigned'}"
            r = unitary_day_analysis(nm, lset, signed=sgn)
            RES["part_a"][gname][tag] = r
            say(f"  {gname} | {tag}: 1st-ord sv={r['sv_1st_order']}, H_avg |evals|={r['H_avg_abs_evals'][:6]}, ||Omega2||={r['Omega2_norm']:.4f}")
            say(f"     lam=0.2 day |evals|/(30*lam) = {r['finite_lam']['0.2']['eff_masses_exact_day'][:6]}")

# === (b) Co-rotating link sets (Higgs rings under W) ===
say("\n=== (b) Co-rotating Higgs rings under W ===")
Wp = perm(W)
gth = [ip(W @ R[i], TH[8]) for i in range(N)]
seen = set(); rings = []
for i in range(N):
    if i in seen: continue
    o = [i]
    while Wp[o[-1]] != i: o.append(int(Wp[o[-1]]))
    seen |= set(o); rings.append(o)
higgs_rings = []
for ri, o in enumerate(rings):
    if all(KIND[i] in ('L', 'Lbar') for i in o):
        gs = [gth[i] for i in o]
        sets_ = [SET[i] for i in o]
        adj_t = all((s[1] - s[0]) % 5 in (1, 4) for s in sets_)
        higgs_rings.append(dict(ring=ri, length=len(o), kinds=dict(collections.Counter(KIND[i] for i in o)),
                                Q=dict(collections.Counter(str(Qch[i]) for i in o)),
                                adjacent=adj_t, bits=gs, alpha=str(Fr(gs.count(0), len(o))), omega=str(Fr(len(o) - gs.count(0), len(o))),
                                first_5_places=sets_[:5]))
        say(f"  Higgs ring {ri}: L={len(o)}, kinds={dict(collections.Counter(KIND[i] for i in o))}, adj={adj_t}, bits={gs}, alpha={Fr(gs.count(0), len(o))}, omega={Fr(len(o)-gs.count(0), len(o))}, places[:5]={sets_[:5]}")
RES["part_b_higgs_rings"] = higgs_rings
# Co-rotating link set spectrum: in co-moving frame, U_tick(t) = P * exp(-i lam H_t) with H_t = P^t H P^{-t}?
# Wait! If link co-rotates with W: at tick t, link sits at W^t(G_0), so M(t) = P^t M_0 P^{-t} (because tens and 5-bars ALSO shift by P)!
# Let's verify: if U_tick(t) = exp(-i lam P^t H_0 P^{-t}) * P (or P * exp(-i lam P^t H_0 P^{-t})), then:
# P * exp(-i lam P^t H_0 P^{-t}) = exp(-i lam P^{t+1} H_0 P^{-(t+1)}) * P.
# Wait: for t=0..29, prod_{t=29}^0 (P * exp(-i lam P^t H_0 P^{-t})):
# (P E_1)(P E_0) = P (P E_1 P^{-1}) P E_0 ... wait: E_t = P^t E_0 P^{-t}!
# Then (P E_t) = P^{t+1} E_0 P^{-t}, so (P E_{t+1})(P E_t) = P^{t+2} E_0 P^{-1} E_0 P^{-t}! Wait: P^{-t} cancels? No!
# Let's check directly: in the frame co-moving with P (psi_com(t) = P^{-t} psi(t)):
# psi_com(t+1) = P^{-(t+1)} P exp(-i lam P^t H_0 P^{-t}) P^t psi_com(t) = exp(-i lam H_0) psi_com(t)!
# YES! In the co-moving frame, U_day = P^30 exp(-i 30 lam H_0) = exp(-i 30 lam H_0), so the effective mass matrix IS simply M_0!
RES["part_b_comoving"] = {}
for gname, lset in LINK_SETS.items():
    RES["part_b_comoving"][gname] = {}
    for nm in ("up", "down", "lept"):
        M_s = flavour_mat(nm, set(lset), signed=True)
        M_u = flavour_mat(nm, set(lset), signed=False)
        RES["part_b_comoving"][gname][nm] = dict(signed_sv=sv_list(M_s), unsigned_sv=sv_list(M_u))

# === (c) Clock of five stopped (W^5 only) ===
say("\n=== (c) W^5 only (clock of five stopped): spectra for all link sets kept by W_7^4 ===")
# Orbits of W_7^4 = (0 1 2) on pairs: {01,02,12}, {03,13,23}, {04,14,24}, {34}
orbs_74 = [[(0, 1), (0, 2), (1, 2)], [(0, 3), (1, 3), (2, 3)], [(0, 4), (1, 4), (2, 4)], [(3, 4)]]
RES["part_c_W5_stopped"] = []
for k in range(1, 5):
    for comb in itertools.combinations(range(4), k):
        lset = [p for idx in comb for p in orbs_74[idx]]
        row = dict(orbits=list(comb), links=lset)
        for nm in ("up", "down", "lept"):
            row[nm + "_signed"] = sv_list(flavour_mat(nm, set(lset), signed=True))
            row[nm + "_unsigned"] = sv_list(flavour_mat(nm, set(lset), signed=False))
        RES["part_c_W5_stopped"].append(row)
        say(f"  orbits {comb}: up(s)={row['up_signed']} up(u)={row['up_unsigned']} down(s)={row['down_signed']}")

# === (d) Anomaly-free invariant chiral sets under W_7, W_7 W^5, <W^5, W_7^4> ===
say("\n=== (d) Anomaly-free invariant chiral sets under W_7, W_7 W^5, <W^5, W_7^4> ===")
# Setup Reading A anomaly sums (copied cleanly from run 1868)
def clockset(M, n):
    Pm = sum(mpow(M, k) for k in range(n))
    return [i for i in range(N) if not (Pm @ R[i]).any()]
def chain(Sx):
    Sx = sorted(Sx); a = Sx[0]; b = [x for x in Sx if PR[a, x] == -1][0]; return a, b
a_c, b_c = chain(clockset(W, 3))
gam_i = [i for i in range(N) if (W @ R[i] == -R[i]).all()][0]

def root_data_A():
    out = []
    for i in range(N):
        p = int(PR[i, a_c]); q = int(PR[i, b_c])
        x = p + 2 * q; y = fip(R[i], YAv); t = int(PR[i, gam_i])
        out.append(dict(p=p, q=q, x=x, y=y, t=t, rv=tuple(int(v) for v in R[i])))
    return out
ddA = root_data_A()
def colclass(p, q):
    p, q = -p, -q
    if (p, q) == (0, 0): return '1'
    if (p, q) in ((1, 0), (-1, 1), (0, -1)): return '3'
    if (p, q) in ((0, 1), (1, -1), (-1, 0)): return '3b'
    return '8'
SMN = {('3', '2', Fr(1, 6)): 'Q', ('3b', '1', Fr(-2, 3)): 'u^c', ('3b', '1', Fr(1, 3)): 'd^c',
       ('1', '2', Fr(-1, 2)): 'L', ('1', '1', Fr(1)): 'e^c', ('1', '1', Fr(0)): 'nu^c/1',
       ('3', '2', Fr(-5, 6)): 'X', ('8', '1', Fr(0)): 'gluon', ('1', '3', Fr(0)): 'W3'}
CONJC = {'1': '1', '3': '3b', '3b': '3', '8': '8'}
def conj(k): return (CONJC[k[0]], k[1], -k[2])
def key_of(d): return (colclass(d['p'], d['q']), {0: '1', 1: '2', -1: '2', 2: '3', -2: '3'}[d['t']], d['y'])
keysA = [key_of(x) for x in ddA]
contribA = [(Fr(d['x']**3, -6), d['y']*Fr(d['x']**2, 6), d['y']*Fr(d['t']**2, 2), d['y']**3, d['y']) for d in ddA]
def canon_key(k, d):
    kc = conj(k)
    if k in SMN and kc not in SMN: return (k, 1)
    if kc in SMN and k not in SMN: return (kc, -1)
    if kc == k:
        w = d['rv']; return (k, 1 if w > tuple(-v for v in w) else -1)
    return (k, 1) if str(k) <= str(kc) else (kc, -1)
def kname(k):
    if k in SMN: return SMN[k]
    if conj(k) in SMN: return SMN[conj(k)] + 'bar'
    return str(k)

SMREFL_A = [perm(refl(R[x])) for x in (a_c, b_c, gam_i)]

def orbits_of_gens(perms_list):
    par = list(range(N))
    def find(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for pp in perms_list:
        for i in range(N):
            a, b = find(i), find(int(pp[i]))
            if a != b: par[a] = b
    bl = collections.defaultdict(list)
    for i in range(N): bl[find(i)].append(i)
    return list(bl.values())

def enum_chiral_sets(perms_list, tag, sm_close=True):
    gens = list(perms_list) + (SMREFL_A if sm_close else [])
    orbs = orbits_of_gens(gens)
    # Pair opposite orbits
    idx = {i: oi for oi, o in enumerate(orbs) for i in o}
    opo = {oi: idx[int(NEG[o[0]])] for oi, o in enumerate(orbs)}
    prs = sorted(set(tuple(sorted((oi, opo[oi]))) for oi in range(len(orbs)) if opo[oi] != oi))
    so = [oi for oi in range(len(orbs)) if opo[oi] == oi]
    say(f"  [{tag}] (sm_close={sm_close}): {len(orbs)} blocks, {len(prs)} opp pairs, {len(so)} self-opp, sizes={dict(sorted(collections.Counter(len(o) for o in orbs).items()))}")
    if not prs:
        return dict(n_pairs=0, n_free=0, n_chiral=0, rows=[])
    # DP meet in middle / direct if len(prs) <= 13
    cols = []
    for o1, o2 in prs:
        c1 = [sum(contribA[i][j] for i in orbs[o1]) for j in range(5)]
        w1 = sum(ddA[i]['t']**2 for i in orbs[o1])
        net = collections.Counter()
        for i in orbs[o1]:
            ck, s = canon_key(keysA[i], ddA[i])
            if conj(ck) == ck: continue
            net[ck] += s
        cols.append((c1, w1, net, len(orbs[o1])))
    L = 1
    for c in cols:
        for x in c[0]: L = L * Fr(x).denominator // math.gcd(L, Fr(x).denominator)
    all_keys = sorted(set(k for c in cols for k in c[2]), key=str)
    # DP by identical column groups
    grp = collections.Counter()
    for c in cols:
        grp[(tuple(int(x * L) for x in c[0]), c[1], tuple(c[2].get(k, 0) for k in all_keys), c[3])] += 1
    states = {(tuple([0]*5), 0, tuple([0]*len(all_keys))): [1, 0]}
    capped = False
    for (an, w, nt, sz), m in sorted(grp.items(), key=lambda kv: -kv[1]):
        opts = []
        for a_ in range(m + 1):
            for b_ in range(m - a_ + 1):
                e = a_ - b_; nz = a_ + b_
                opts.append((e, nz, math.comb(m, a_) * math.comb(m - a_, b_)))
        new = {}
        for (sa, sw_, sn), (cnt, sup) in states.items():
            for e, nz, ways in opts:
                k2 = (tuple(x + e*y for x, y in zip(sa, an)), (sw_ + nz*w) % 4, tuple(x + e*y for x, y in zip(sn, nt)))
                sp_ = sup + nz * sz
                v = new.get(k2)
                if v is None: new[k2] = [cnt*ways, sp_]
                else:
                    v[0] += cnt*ways
                    if sp_ < v[1]: v[1] = sp_
        states = new
        if len(states) > 4_000_000: capped = True; break
    res = {}; nfree = 0
    for (sa, sw_, sn), (cnt, sup) in states.items():
        if any(sa) or sw_ != 0: continue
        nfree += cnt
        if any(sn): res[sn] = (cnt, sup)
    rows = []
    for nt, (cnt, sup) in sorted(res.items(), key=lambda kv: (sum(abs(x) for x in kv[0]), kv[0])):
        rows.append(dict(net={kname(k): v for k, v in zip(all_keys, nt) if v}, n_assign=cnt, min_roots=sup))
    sm_only = [r for r in rows if set(k.replace('bar', '') for k in r['net']) <= {'Q', 'u^c', 'd^c', 'L', 'e^c', 'nu^c/1'}]
    def full_gen_count(net):
        q = abs(net.get('Q', net.get('Qbar', 0)))
        if q == 0 or q % 6 != 0: return None
        g = q // 6
        if (abs(net.get('u^c', net.get('u^cbar', 0))) == 3*g and
            abs(net.get('d^c', net.get('d^cbar', 0))) == 3*g and
            abs(net.get('L', net.get('Lbar', 0))) == 2*g and
            abs(net.get('e^c', net.get('e^cbar', 0))) == g):
            return g
        return None
    full_gens = collections.Counter()
    for r in sm_only:
        gc = full_gen_count(r['net'])
        if gc is not None: full_gens[gc] += 1
    say(f"     capped={capped}, anomaly-free={nfree}, nonzero net contents={len(rows)}, SM-only={len(sm_only)}, whole-gen counts={dict(sorted(full_gens.items()))}")
    for r in rows[:12]: say("      ", r['net'], "#assign", r['n_assign'], "min_roots", r['min_roots'])
    return dict(n_pairs=len(prs), n_free=nfree, n_contents=len(rows), sm_only=len(sm_only), full_gens=dict(full_gens), rows=rows[:30], capped=capped)

RES["part_d"] = {}
for tag, plist in [
    ("W7", [perm(W7)]),
    ("W7_W5", [perm(W7 @ W5)]),
    ("W5_and_W7^4", [perm(W5), perm(W74)]),
    ("W7_and_W5", [perm(W7), perm(W5)]),
]:
    RES["part_d"][tag] = enum_chiral_sets(plist, tag, sm_close=True)
    # Also check raw (not SM-closed) if small
    RES["part_d"][tag + "_raw"] = enum_chiral_sets(plist, tag + " raw", sm_close=False)

# Also check W_7 and W_7^4 action on the 10 objects (places) and W_7 W^5
say("\n=== Commutation and object action of W_7, W^5, W_7^4 ===")
say("  W7 W5 == W5 W7:", bool((W7 @ W5 == W5 @ W7).all()))
say("  W7 W6p == W6p W7:", bool((W7 @ W6p == W6p @ W7).all()))
say("  W74 W5 == W5 W74:", bool((W74 @ W5 == W5 @ W74).all()))
say("  order of W7 W5:", next(k for k in range(1, 200) if (mpow(W7 @ W5, k) == I8).all()))
say("  W7 on cT:", [[int(fip(W7 @ np.array(cT[a], dtype=np.int64), cT[b])) for b in range(5)] for a in range(5)])
RES["commutation"] = dict(W7_W5=bool((W7 @ W5 == W5 @ W7).all()), W7_W6=bool((W7 @ W6p == W6p @ W7).all()), W74_W5=bool((W74 @ W5 == W5 @ W74).all()))

json.dump(RES, open(D / "results.json", "w"), indent=1, default=str)
(D / "out.txt").write_text("\n".join(OUT) + "\n")
say(f"Done in {time.time()-T0:.1f}s")
