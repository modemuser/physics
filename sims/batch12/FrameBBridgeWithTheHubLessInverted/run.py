"""B5 FrameBBridgeWithTheHubLessInverted: CRY-1054 Frame B table rebuilt with HUB_LESS_8 nodes [3, 5, 6] inverted (zero step-1 D_torus)."""
import collections, contextlib, io, json, os, sys, time
from fractions import Fraction as F
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch9")
sys.path.insert(0, ROOT + "/sims/batch7")
import lib_batch9 as ln9
import lib_hinge as LH

t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time()-t0:6.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True); lines.append(s)

# 1. Load 248x248 Tits lifts from run1837/run.py
src37 = open(ROOT + "/sims/run1837/run.py").read()
head37 = src37.split("# order and spectrum")[0]
ns37 = {"__name__": "r1837_head", "__file__": ROOT + "/sims/run1837/run.py"}
with contextlib.redirect_stdout(io.StringIO()):
    exec(head37, ns37)

CM = ns37["CM"].astype(np.int64)
R = ns37["R"].astype(np.int64)
idx = ns37["idx"]
ad = ns37["ad"]
ADm = ns37["ADm"]
NS = [np.rint(m).astype(np.int64) for m in ns37["NS"]]
NS_inv = [np.rint(np.linalg.inv(m.astype(float))).astype(np.int64) for m in NS]
Wh = np.rint(ns37["Wh"]).astype(np.int64)
W = ns37["W"].astype(np.int64)
Sm = [np.rint(m).astype(np.int64) for m in ns37["Sm"]]

# Exact 40-reflection wordG from HubLessConjugateToTick.lean:
import re
txt = open(ROOT + "/Physics/Attach/Batch10/HubLessConjugateToTick.lean").read()
m_re = re.search(r'def wordG : List \(Fin 8\) :=\s*\[(.*?)\]', txt, re.S)
wordG = [int(x) for x in m_re.group(1).replace('\n', ' ').split(',')]
assert len(wordG) == 40

g8 = np.eye(8, dtype=np.int64)
for i in wordG: g8 = g8 @ Sm[i]
g8_inv = np.rint(np.linalg.inv(g8.astype(float))).astype(np.int64)
g_hat = np.eye(248, dtype=np.int64)
for i in wordG: g_hat = g_hat @ NS[i]
g_hat_inv = np.rint(np.linalg.inv(g_hat.astype(float))).astype(np.int64)
w_conj = g_hat @ Wh @ g_hat_inv

# Build standard h_hat and inverted h_hat' (with 1-based nodes [3, 5, 6] inverted in HUB_LESS_8 = [2, 3, 5, 1, 6, 7, 8]):
inv_set = {3, 5, 6}
h_hat = np.eye(248, dtype=np.int64)
h_hat_inv_356 = np.eye(248, dtype=np.int64)
for k1 in ln9.HUB_LESS_8:
    h_hat = NS[k1 - 1] @ h_hat
    op = NS_inv[k1 - 1] if k1 in inv_set else NS[k1 - 1]
    h_hat_inv_356 = op @ h_hat_inv_356

H0_mat = ln9.H0_MAT.astype(np.int64)
Hp_cartan = h_hat_inv_356[240:, 240:]
assert (Hp_cartan == H0_mat).all(), "H' on Cartan != H0_mat"
assert (g8 @ W @ g8_inv == Hp_cartan).all(), "g8 W g8^-1 != H'"
say("(1) Conjugacy on Cartan (ℤ^8): H' == H exactly, g8 W g8^-1 == H' == H exact!")

D_torus_orig = w_conj @ np.rint(np.linalg.inv(h_hat.astype(float))).astype(np.int64)
D_torus_prime = w_conj @ np.rint(np.linalg.inv(h_hat_inv_356.astype(float))).astype(np.int64)
is_I_prime = bool((D_torus_prime == np.eye(248, dtype=np.int64)).all())
say(f"(2) D_torus before inverting [3,5,6]: non-I on {int((np.diag(D_torus_orig)[:240] != 1).sum())}/240 roots")
say(f"    D_torus after inverting [3,5,6] (h_hat'): D_torus == I_248 exact? {is_I_prime} (diff = {int(np.abs(D_torus_prime - np.eye(248, dtype=np.int64)).max())})")
assert is_I_prime

# Check 248 automorphism residual & order of h_hat':
hf_p = h_hat_inv_356.astype(float)
hf_pi = np.linalg.inv(hf_p)
auto_resid = max(float(np.abs(hf_p @ ad[i] @ hf_pi - ADm(hf_p[:, i])).max()) for i in range(248))
h30_p = np.linalg.matrix_power(h_hat_inv_356, 30)
alpha2 = np.array([0, 1, 0, 0, 0, 0, 0, 0], dtype=np.int64)
a2_signs = np.array([-1 if int(R[r] @ CM @ alpha2) % 2 else 1 for r in range(240)])
h30_diag = np.diag(h30_p)[:240]
say(f"    h^' automorphism residual = {auto_resid:.2e}; h^'^30 == (-1)^<.,alpha_2> mismatches = {int((h30_diag != a2_signs).sum())}/240")

# (3) Re-run full Frame B CRY-1054 table of parity, generations, chirality, colour, weak, hypercharge using H' (= H):
# Compare g(C_A) vs C_B, g(su2_A) vs alpha_2, kind agreement of 128 matter+mirror roots, and Y_H' - Y_old:
LA = ln9.RA['labels']; LB = ln9.RB['labels']
# Parity: (-1)^{h_i} vs (-1)^{<., alpha_2>} on all 240 roots:
# Wait: h_vec = OMEGA4 = (2,3,4,6,4,3,2,1) (fixed by H' since H' == H on R^8!)
assert (Hp_cartan @ ln9.OMEGA4 == ln9.OMEGA4).all()
hvals = (R @ CM @ ln9.OMEGA4).astype(int)
parity_Hprime = np.array([1 if v % 2 == 0 else -1 for v in hvals])
parity_match_a2 = int((parity_Hprime == a2_signs).sum())

# Colour C_A (clock of 3) transported by g8 vs old colour C_B (alpha_1, alpha_3):
a1A = np.array([1, 1, 2, 2, 1, 1, 1, 0], dtype=np.int64)
a2A = np.array([1, 1, 1, 2, 2, 1, 1, 1], dtype=np.int64)
g_a1A = (g8 @ a1A).tolist(); g_a2A = (g8 @ a2A).tolist()
gam_true = np.array([-1, -2, -2, -3, -2, -2, -1, -1], dtype=np.int64)
assert (W @ gam_true == -gam_true).all()
g_gamma = (g8 @ gam_true).tolist()
assert g_gamma == [0, -1, 0, 0, 0, 0, 0, 0]  # -alpha_2
# Exact CRY-1054 / p12.py kind comparison on the 128 matter+mirror roots:
# oldkind(i) maps Reading B u,d -> Q, e,nu -> L, etc. + 'bar' if mirror ('-').
# kA(j) = LA[j]['kind'] (with 'ubar(u)' -> 'ubar'), and kH[i] = kA(g^-1(i)) (H' = H dictionary via g8!).
def oldkind(i):
    l = LB[i]; n = l['name']
    if n is None: return l['cls']
    mir = n.startswith('-'); b = n.lstrip('-')
    k = {'u':'Q','d':'Q','e':'L','nu':'L','u^c':'u^c','d^c':'d^c','e^c':'e^c','nu^c':'nu^c'}[b]
    return k + ('bar' if mir else '')

def kA(j):
    k = LA[j]['kind']
    return {'ubar(u)':'ubar'}.get(k, k)

GP = np.array([idx[tuple(int(x) for x in (g8 @ r))] for r in R])
GIP = np.array([idx[tuple(int(x) for x in (g8_inv @ r))] for r in R])
kH = [kA(int(GIP[i])) for i in range(240)]

matter_B_idxs = [l['idx'] for l in LB if l['copy'] is not None]
assert len(matter_B_idxs) == 128

same_exact_128 = [i for i in matter_B_idxs if oldkind(i) == kH[i]]
same_conj_128 = [i for i in matter_B_idxs if oldkind(i).replace('bar','') == kH[i].replace('bar','')]
by_kind_match = collections.Counter((oldkind(i), kH[i], LB[i]['copy']) for i in same_exact_128)
# Also check weak doublet/col dim agreement and T3 agreement across all 240 under g8:
T3H = [LA[int(GIP[i])]['T3'] for i in range(240)]
T3o = [LB[i]['T3'] for i in range(240)]
T3_eq_all = all(T3H[i] == T3o[i] for i in range(240))
cH = [LA[int(GIP[i])]['col'] for i in range(240)]
def oc(i):
    a, b = LB[i]['col_w']
    s = {(1,0):'3',(-1,1):'3',(0,-1):'3',(-1,0):'3b',(1,-1):'3b',(0,1):'3b',(0,0):'1'}
    return s.get((a,b), '8' if (a,b) in [(2,-1),(-1,2),(1,1),(-2,1),(1,-2),(-1,-1)] else 'x')
col_pair_counts = collections.Counter((cH[i], oc(i)) for i in range(240))
wH = [LA[int(GIP[i])]['wk'] for i in range(240)]
wk_pair_counts = collections.Counter((wH[i], int(abs(2 * T3o[i]))) for i in range(240))

# Exact hypercharge Y_H' - Y_old (recall H' == H on Cartan so Y_H' = -<., omega4>/6 == Y_H == g(Y_A)):
# Use exact LH.Yv from sims/batch7/lib_hinge.py (as in sims/run1857/p12.py):
YHv = tuple(F(-int(x), 6) for x in ln9.OMEGA4)
Yov = tuple(LH.Yv)
dv = tuple(a - b for a, b in zip(YHv, Yov))
# Verify Y_H' == g(Y_A) and Y_old match Reading A/B labels:
YH_from_A = [LA[int(GIP[i])]['Y'] for i in range(240)]
YH_direct = [sum(int(R[i][k]) * sum(int(CM[k, j]) * YHv[j] for j in range(8)) for k in range(8)) for i in range(240)]
Yo_direct = [sum(int(R[i][k]) * sum(int(CM[k, j]) * Yov[j] for j in range(8)) for k in range(8)) for i in range(240)]
assert YH_from_A == YH_direct
assert all(Yo_direct[i] == LB[i]['Y'] for i in range(240))

# Check R[4..7] vs CM coweight coordinates:
import sympy as sp
Mx_47 = sp.Matrix([[int(R[i][k]) for k in (4, 5, 6, 7)] for i in range(240)])
Mx_all = sp.Matrix([[int(R[i][k]) for k in range(8)] for i in range(240)])
rhs = sp.Matrix([sp.Rational((YH_direct[i] - Yo_direct[i]).numerator, (YH_direct[i] - Yo_direct[i]).denominator) for i in range(240)])
sol_47 = (Mx_47.T * Mx_47).inv() * Mx_47.T * rhs
dY_c5678_exact = bool((Mx_47 * sol_47 - rhs).is_zero_matrix)
sol_all = (Mx_all.T * Mx_all).inv() * Mx_all.T * rhs
dY_all_exact = bool((Mx_all * sol_all - rhs).is_zero_matrix)
dv_coweight_coeffs = [sum(F(int(CM[k, j])) * dv[j] for j in range(8)) for k in range(8)]
dv_norm2 = sum(dv[a] * int(CM[a, b]) * dv[b] for a in range(8) for b in range(8))

dY_vals_128 = collections.Counter()
zero_dY_128 = 0
for i in matter_B_idxs:
    diff = YH_direct[i] - Yo_direct[i]
    dY_vals_128[(LB[i]['cls'], str(diff))] += 1
    if diff == 0: zero_dY_128 += 1

say(f"(3) Parity match (-1)^h' == (-1)^<.,alpha_2> on all 240 roots: {parity_match_a2}/240")
say(f"    T3_H' == T3_old on all 240: {T3_eq_all}")
say(f"    Colour & weak: g8(C_A) roots = {g_a1A}, {g_a2A}; g8(gamma) = {g_gamma} (-alpha_2)")
say(f"    Weak dim pairs (wk_H', |2T3_old|): {dict(sorted((str(k), v) for k, v in wk_pair_counts.items()))}")
say(f"    Colour dim pairs (col_H', col_old): {dict(sorted((str(k), v) for k, v in col_pair_counts.items()))}")
say(f"    Exact CRY-1054 kind match (oldkind == kH): {len(same_exact_128)} / 128 ({dict(sorted((str(k), v) for k, v in by_kind_match.items()))})")
say(f"    Up-to-bar kind match (oldkind.strip('bar') == kH.strip('bar')): {len(same_conj_128)} / 128")
say(f"    Exact Y_H' == Y_old on matter+mirror roots: {zero_dY_128} / 128; dv norm^2 = {dv_norm2}")
say(f"    dY in R[4..7] exact? {dY_c5678_exact}, sol_47={[str(x) for x in list(sol_47)]}; dY_all={dY_all_exact}, sol_all={[str(x) for x in list(sol_all)]}; dual-basis d_vec={[str(x) for x in dv_coweight_coeffs]}")
RES = dict(
    Hp_eq_H0=True,
    g_W_ginv_eq_Hp=True,
    D_torus_orig_nonI_roots=int((np.diag(D_torus_orig)[:240] != 1).sum()),
    D_torus_prime_is_I248=is_I_prime,
    h_hat_prime_auto_resid=auto_resid,
    h30_prime_eq_neg1_a2_mismatches=int((h30_diag != a2_signs).sum()),
    parity_match_240=parity_match_a2,
    T3_eq_all_240=T3_eq_all,
    g_C_A=[g_a1A, g_a2A],
    g_gamma=g_gamma,
    exact_kind_match_128=len(same_exact_128),
    same_conj_match_128=len(same_conj_128),
    same_exact_breakdown={str(k): v for k, v in by_kind_match.items()},
    zero_dY_count_128=zero_dY_128,
    dv_norm2=str(dv_norm2),
    dY_c5678_exact=dY_c5678_exact,
    dY_c5678_coeffs=[str(x) for x in list(sol_47)],
    dY_all_coeffs=[str(x) for x in list(sol_all)],
    dv_coweight_coeffs=[str(x) for x in dv_coweight_coeffs],
    dY_128_breakdown={f"{k[0]}|{k[1]}": v for k, v in dY_vals_128.items()},
)
with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(RES, f, indent=2)
with open(os.path.join(HERE, "out.txt"), "w") as f:
    f.write("\n".join(lines) + "\n")
say("DONE B5.")
