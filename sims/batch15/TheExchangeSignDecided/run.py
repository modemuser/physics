#!/usr/bin/env python3
"""B2 TheExchangeSignDecided: decide the exchange sign in two explicit settings:
(a) ONE left-handed Weyl multiplet in the 248 (anticommuting fermions -> symmetric bilinear psi_a psi_b);
(b) The walk (two hands psi_L, psi_R as separate fields, mass swap joins L of one root to R of another).
Exact integer / sympy arithmetic."""
import sys, json, collections, itertools, time
sys.dont_write_bytecode = True
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch9")
sys.path.insert(0, ROOT + "/sims/batch7")
import numpy as np
import sympy as sp
from fractions import Fraction as Fr
from pathlib import Path
import lib_batch9 as ln9
import lib_hinge as lh

D = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
T0 = time.time()

R = np.array(ln9.ROOTS, dtype=np.int64); N = 240
C = ln9.C8.astype(np.int64); I8 = np.eye(8, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
NEG = np.array([IDX[tuple(-int(v) for v in r)] for r in R])
LA = ln9.RA['labels']; KIND = [l['kind'] for l in LA]; Qch = [l['Q'] for l in LA]
Y5 = [[int(5 * v) for v in l['yp']] for l in LA]
def involved(v5):
    a = set(abs(x) for x in v5)
    if all(x == 0 for x in v5): return ()
    if 5 in a: return tuple(i for i in range(5) if abs(v5[i]) == 5)
    if 4 in a: return tuple(i for i in range(5) if abs(v5[i]) == 4)
    if 3 in a: return tuple(i for i in range(5) if abs(v5[i]) == 3)
SET = [involved(y) for y in Y5]

# Exact 248-state E8 Lie algebra from lib_hinge.ad_root_sparse
ad = np.zeros((248, 248, 248), dtype=np.int64)
for ia, r in enumerate(ln9.ROOTS):
    for (row, col_, val) in lh.ad_root_sparse(tuple(int(x) for x in r)):
        ad[ia, row, col_] = int(val)
for i in range(8):
    ei = I8[i]
    for ib, r in enumerate(R):
        ad[240 + i, ib, ib] = int(r @ C @ ei)

assert np.abs(ad + ad.transpose(2, 1, 0)).max() == 0
K = np.einsum('ikm,jmk->ij', ad, ad, dtype=np.int64)
assert np.abs(K[240:, 240:] - 60 * C).max() == 0

def T_trilin(a, b, h):
    return int(ad[a, :, b] @ K[:, h])

# Canonical SU(5)_still index I=0..9 across places p=0..4 using W^6
W = ln9.W_MAT.astype(np.int64)
W6 = np.linalg.matrix_power(W, 6)
W6p = [IDX[tuple(int(v) for v in (W6 @ r))] for r in R]
cS = [np.array([int(Fr(x)*5) for x in v], dtype=np.int64) for v in ln9.RA['c_still']]
still_sig = lambda i: tuple(int(R[i] @ C @ cs) for cs in cS)

tens = [i for i in range(N) if KIND[i] in ('Q', 'u^c', 'e^c')]
fivebars = [i for i in range(N) if KIND[i] in ('d^c', 'L')]
higgs = [i for i in range(N) if KIND[i] in ('L', 'Lbar')]

m0 = [i for i in tens if SET[i] == (0,)]
ten_at = {0: sorted(m0, key=still_sig)}
for step in range(1, 5):
    ten_at[step] = [W6p[i] for i in ten_at[step - 1]]
ten_by_place = {}
for step in range(5):
    p = SET[ten_at[step][0]][0]
    ten_by_place[p] = ten_at[step]

I_labels = [(KIND[i], LA[i]['col'], str(LA[i]['Q']), str(LA[i]['T3']), str(LA[i]['Y'])) for i in ten_by_place[0]]
say("10 SU(5)_still states I=0..9 in a ten:")
for I, lb in enumerate(I_labels):
    say(f"  I={I}: {lb}")

pairs_pq = list(itertools.combinations(range(5), 2))
h_up = {pq: [h for h in higgs if SET[h] == pq and KIND[h] == 'Lbar' and LA[h]['Q'] == 0][0] for pq in pairs_pq}
h_dn = {pq: [h for h in higgs if SET[h] == pq and KIND[h] == 'L' and LA[h]['Q'] == 0][0] for pq in pairs_pq}

# === SETTING (a): ONE left-handed Weyl multiplet psi in the 248 ===
# In Lorentz-invariant 2-component Weyl notation:
#   psi_a psi_b := eps^{alpha beta} psi_{a,alpha} psi_{b,beta} = +psi_b psi_a
# because eps^{alpha beta} is antisymmetric AND Grassmann fields psi_{a,alpha}, psi_{b,beta} anticommute:
#   eps^{alpha beta} psi_{a,alpha} psi_{b,beta} = - eps^{alpha beta} psi_{b,beta} psi_{a,alpha}
#                                              = + eps^{beta alpha} psi_{b,beta} psi_{a,alpha} = psi_b psi_a.
# Therefore, in the Lagrangian sum_{a,b} T(a, b, h) psi_a psi_b:
#   the coefficient of the unordered Grassmann-even Weyl bilinear (psi_a psi_b) for a < b is:
#     S(a, b, h) = T(a, b, h) + T(b, a, h),
#   and for a = b it is T(a, a, h).
# Let's check this EXPLICITLY across:
#   (i) ALL 248 x 248 x 248 triples;
#   (ii) (Q_{c, p}, u^c_{c, q}) + (u^c_{c, q}, Q_{c, p}) AND (Q_{c, p}, u^c_{c, q}) + (u^c_{c, p}, Q_{c, q})!
# Wait: watch BOTH index swaps carefully!
#   Term 1: T(Q_c(2/3) at p, u^c_c at q, h_{pq}) * (Q_{c,p} u^c_{c,q})
#   Term 2: T(u^c_c at q, Q_c(2/3) at p, h_{pq}) * (u^c_{c,q} Q_{c,p})  [SAME pair of fields!]
#   AND ALSO compare:
#   Term 3: T(Q_c(2/3) at q, u^c_c at p, h_{pq}) * (Q_{c,q} u^c_{c,p})  [DIFFERENT fields when p != q!]
#   Notice! Let's compute the EXACT 50 x 50 symmetrised matrix S_50[(I,p), (J,q)] = T(ten[p][I], ten[q][J], h) + T(ten[q][J], ten[p][I], h),
#   AND the 30 x 30 (Q_c, u^c_c) matrix, AND also check down-type / lepton S_248!

say("\n=== SETTING (a): ONE left-handed Weyl multiplet in the 248 ===")
# 1. Exact check over ALL 248 x 248 x 248
# T(a, b, h) + T(b, a, h) = K([e_a, e_b] + [e_b, e_a], e_h)
sym_sum_248 = np.einsum('akb,kh->abh', ad + ad.transpose(2, 1, 0), K, dtype=np.int64)
max_S248 = int(np.abs(sym_sum_248).max())
say("1. Max |T(a,b,h) + T(b,a,h)| over ALL 248 x 248 x 248 states:", max_S248)

# 2. Explicit Q(2/3) u^c H_u index check on (p, q) and (I, J):
# For a fixed colour c (say c1), take Q_{c, p} (p=0..4) and u^c_{c, q} (q=0..4) and h = Lbar^0_{p, q}:
# The sum in L_Yukawa over ALL pairs (a, b) in the 248 is:
#   L = sum_{a, b} T(a, b, h) psi_a psi_b
#     = sum_{p != q} [ T(Q_p, u^c_q, h_{pq}) (Q_p u^c_q) + T(u^c_q, Q_p, h_{pq}) (u^c_q Q_p) ]
# Since Q_p and u^c_q are components of ONE Weyl multiplet psi, (u^c_q Q_p) = +(Q_p u^c_q) (spinor eps antisym * Grassmann antisym = +1),
# so the coefficient of (Q_p u^c_q) is T(Q_p, u^c_q, h_{pq}) + T(u^c_q, Q_p, h_{pq})!
# Wait: what if someone instead wrote T(Q_p, u^c_q, h) + T(u^c_p, Q_q, h) (swapping places ONLY, NOT the fields)?
# Wait: Q_p u^c_q and Q_q u^c_p are DIFFERENT pairs of fields when p != q!
# Let's print ALL FOUR combinations explicitly so there is zero ambiguity!
Q_up_idx = [I for I, lb in enumerate(I_labels) if lb[0] == 'Q' and lb[2] == '2/3']
uc_idx   = [I for I, lb in enumerate(I_labels) if lb[0] == 'u^c']
say("  Q(2/3) indices:", Q_up_idx, "u^c indices:", uc_idx)

# Find matching colour pairs (I_Q, I_uc) that couple via h_up[(0,1)]
col_pairs = []
for iq in Q_up_idx:
    for iu in uc_idx:
        if T_trilin(ten_by_place[0][iq], ten_by_place[1][iu], h_up[(0, 1)]) != 0:
            col_pairs.append((iq, iu, I_labels[iq][1], I_labels[iu][1]))
say("  Coupled colour pairs (Q_I, u^c_J):", col_pairs)

iq0, iu0, cQ, cuc = col_pairs[0]
M_Qu = np.zeros((5, 5), dtype=np.int64)
M_uQ = np.zeros((5, 5), dtype=np.int64)
for p in range(5):
    for q in range(5):
        if p == q: continue
        pq = (min(p, q), max(p, q))
        h = h_up[pq]
        M_Qu[p, q] = T_trilin(ten_by_place[p][iq0], ten_by_place[q][iu0], h)
        M_uQ[p, q] = T_trilin(ten_by_place[q][iu0], ten_by_place[p][iq0], h)

say(f"  Colour block ({cQ}, {cuc}):")
say("    M_Qu[p, q] = T(Q_p, u^c_q, h_pq):\n" + str(M_Qu))
say("    M_uQ[p, q] = T(u^c_q, Q_p, h_pq) [SAME pair of fields, exchanged!]:\n" + str(M_uQ))
say("    M_Qu + M_uQ (Lagrangian coeff of Q_p u^c_q in ONE multiplet 248):\n" + str(M_Qu + M_uQ))
say("    M_Qu[p,q] vs M_Qu[q,p] (swapping p<->q in Q_p u^c_q, i.e. M_Qu + M_Qu.T):\n" + str(M_Qu + M_Qu.T))
say("    Notice: T(u^c_p, Q_q, h_pq) = -M_Qu[q, p] = +M_Qu[p, q], so M_Qu[p,q] == T(u^c_p, Q_q, h_pq)? max diff =",
    int(np.abs(M_Qu - np.array([[T_trilin(ten_by_place[p][iu0], ten_by_place[q][iq0], h_up[(min(p,q), max(p,q))]) if p!=q else 0 for q in range(5)] for p in range(5)])).max()))

# Check full 50x50 matrix for random complex Higgs VEVs v_{pq} in Setting (a) vs Setting (b)
rng = np.random.default_rng(15)
v_rand = {pq: rng.normal() + 1j * rng.normal() for pq in pairs_pq}
M50 = np.zeros((50, 50), dtype=complex)
for p in range(5):
    for q in range(5):
        if p == q: continue
        pq = (min(p, q), max(p, q))
        h = h_up[pq]
        for I in range(10):
            for J in range(10):
                M50[10*p + I, 10*q + J] = v_rand[pq] * T_trilin(ten_by_place[p][I], ten_by_place[q][J], h)

# In Setting (a), the symmetrised Weyl mass matrix is M50 + M50.T (since psi_a psi_b = +psi_b psi_a)!
S50_setting_a = M50 + M50.T
max_S50 = float(np.max(np.abs(S50_setting_a)))
sv_a_50 = np.linalg.svd(S50_setting_a, compute_uv=False)
rank_a_50 = int(np.sum(sv_a_50 > 1e-10))
say(f"  Setting (a) symmetrised 50x50 (M50 + M50^T): max entry = {max_S50:.2e}, rank = {rank_a_50}")

# Also check down-type and lepton sectors in Setting (a) (ONE multiplet in 248: 100-root matter x 100-root matter)!
# Wait: in ONE Weyl multiplet psi in 248, psi_a psi_b for a in tens, b in fivebars ALSO gets T(a, b, h) + T(b, a, h) = 0!
mat_A = [i for i in range(N) if KIND[i] in ('Q', 'u^c', 'd^c', 'L', 'e^c')]
max_down_a = 0
for a in tens:
    for b in fivebars:
        for h in higgs:
            s_val = T_trilin(a, b, h) + T_trilin(b, a, h)
            if abs(s_val) > max_down_a:
                max_down_a = abs(s_val)
say(f"  Setting (a) down/lepton symmetrised T(a,b,h)+T(b,a,h) max = {max_down_a}")

# === Wait: what about SU(5) 10_p x 10_q x 5_H with SEPARATE flavour generations (e.g. Q, u^c in ONE 10 per generation, i.e. 3 copies of (10, 1) + H in 5_H)? ===
# Wait! Let's check what happens if Q_p and u^c_p sit in ONE 10_p of SU(5) (one Weyl field per (I, p)),
# AND H is a SCALAR in Lbar^0_{pq} (NOT part of the fermion multiplet), WITH the E8 bracket T(10_p[I], 10_q[J], h_{pq})!
# Look at what we ALREADY checked above:
#   The Lagrangian term for scalar H_{pq} is:
#     sum_{p != q} v_{pq} sum_{I, J} T(10_p[I], 10_q[J], h_{pq}) psi_{p,I} psi_{q,J}
#   Now combine (p, I) with (q, J) AND (q, J) with (p, I)!
#   Because T(10_p[I], 10_q[J], h_{pq}) = -T(10_q[J], 10_p[I], h_{pq}),
#   for ANY scalar H_{pq} coupled via T(a, b, h), the sum over ALL (p,I) and (q,J) STILL cancels:
#     T(Q_p, u^c_q, h) (Q_p u^c_q) + T(u^c_q, Q_p, h) (u^c_q Q_p) = (T + (-T)) (Q_p u^c_q) = 0 !!
#   WHY does standard SU(5) 10_p 10_q 5_H NOT vanish when p = q or symmetric in (p, q)?
#   BECAUSE in standard SU(5) (10_p)^ij (10_q)^kl (5_H)^m eps_{ijklm}:
#     eps_{ijklm} is ANTISYMMETRIC in (ij) <-> (kl)? Wait: swapping (ij) and (kl) is TWO index swaps (i<->k, j<->l), which has sign (-1)^2 = +1 (SYMMETRIC in SU(5) gauge indices)!
#     Wait: AND here in E8, M_pq[I, J] = T(10_p[I], 10_q[J], h_{pq}) IS symmetric in (I, J) (M_pq[I,J] = +M_pq[J,I]),
#     WHICH FORCES IT TO BE ANTISYMMETRIC IN (p, q) (M_pq = -M_qp) because T is total-antisymmetric in ((p,I), (q,J))!
#   WAIT A SECOND! Compare that carefully:
#     In standard SU(5) with ONE 5_H, (10_p)^{ij} (10_q)^{kl} (5_H)^m eps_{ijklm} is SYMMETRIC in (I, J) AND SYMMETRIC in (p, q) (because the 5_H is flavour-neutral, NOT antisymmetric in (p, q), and eps_{ijklm} is a SYMMETRIC invariant of 10 x 10 x 5, NOT an antisymmetric Lie bracket!).
#     Here in E8, H_{pq} sits in (5_still, 10_turn) (antisymmetric in p <-> q), AND the coupling is the E8 Lie bracket T(a, b, h) which is ANTISYMMETRIC under simultaneous exchange of (I, p) <-> (J, q)!
#     SO:
#       (1) If psi_{(I,p)} are ONE Weyl multiplet (Grassmann-anticommuting, psi_a psi_b = +psi_b psi_a):
#           T(a, b, h) + T(b, a, h) = 0 for EVERY a, b -> ALL masses (up, down, lepton) vanish identically!
#       (2) If the two hands are SEPARATE fields (as on the walk, or if Q_p is psi_L and u^c_q is psi_R^c, OR if Q_p and u^c_q are Dirac/walk hands psi_{L,p} and psi_{R,q} with NO Q_q u^c_p cross-term swapping L<->R):
#           then the mass term is psi_{L, a}^\dagger M_{ab} psi_{R, b} + h.c., NO symmetrisation between a and b,
#           and M_{pq} = T(Q_p, u^c_q, h_{pq}) IS an antisymmetric 5x5 (or 3x3 on the triple) mass matrix!

# === SETTING (b): The walk (two hands as separate fields psi_L, psi_R) ===
say("\n=== SETTING (b): The walk (two hands as separate fields) ===")
# Check exact singular values of M_Qu (5x5 and 3x3 on triple {0,1,2}) for equal VEVs = 1 and for random VEVs!
M_Qu_eq5 = np.zeros((5, 5), dtype=np.int64)
for p in range(5):
    for q in range(5):
        if p == q: continue
        pq = (min(p, q), max(p, q))
        M_Qu_eq5[p, q] = T_trilin(ten_by_place[p][iq0], ten_by_place[q][iu0], h_up[pq])

# Note: check M_Qu_eq5 in sympy for exact singular values!
M_Qu_eq3 = M_Qu_eq5[:3, :3]
M3_sym = sp.Matrix(M_Qu_eq3.tolist())
M5_sym = sp.Matrix(M_Qu_eq5.tolist())
say("  Equal-VEV 3x3 on triple {0,1,2}:\n" + str(M_Qu_eq3))
say("  M3^T = -M3?", (M_Qu_eq3.T == -M_Qu_eq3).all())
eigs_M3T_M3 = sorted(sp.Matrix(M3_sym.T * M3_sym).eigenvals().items(), key=lambda x: float(x[0]))
say("  Exact eigenvalues of M3^T M3 (equal VEVs):", eigs_M3T_M3)
# Singular values = sqrt(eigenvalues of M3^T M3):
sv_3_exact = [sp.sqrt(ev) for ev, mult in eigs_M3T_M3 for _ in range(mult)]
say("  Exact singular values on triple {0,1,2} (1 colour):", sv_3_exact)
# Notice: if T(Q, u^c, h) = +-60 (from Killing form K = 60 C), let's divide by 60 (Chevalley normalization) too!
say("  In Chevalley normalization (divided by 60):", [sp.simplify(v / 60) for v in sv_3_exact])

eigs_M5T_M5 = sorted(sp.Matrix(M5_sym.T * M5_sym).eigenvals().items(), key=lambda x: float(x[0]))
sv_5_exact = [sp.sqrt(ev) for ev, mult in eigs_M5T_M5 for _ in range(mult)]
say("  Exact singular values on all 5 places (1 colour, divided by 60):", [sp.simplify(v / 60) for v in sv_5_exact])

# Random VEVs on all 3 colours in Setting (b):
sv_b_50 = np.sort(np.linalg.svd(M50, compute_uv=False))[::-1]
M30_triple = M50[:30, :30]
sv_b_30 = np.sort(np.linalg.svd(M30_triple, compute_uv=False))[::-1]
say("  Setting (b) 50x50 (random VEVs): nonzero count =", int(np.sum(sv_b_50 > 1e-8)),
    "zero count =", int(np.sum(sv_b_50 <= 1e-8)), "(20 unused + 6 massless up modes = 26)")
say("  Setting (b) 30x30 triple (random VEVs): nonzero count =", int(np.sum(sv_b_30 > 1e-8)),
    "zero count =", int(np.sum(sv_b_30 <= 1e-8)), "(12 unused + 6 massless up modes = 18)")

# Down-type and lepton 3x3 on triple {0,1,2} with link {3,4} in Setting (b):
e_roots = sorted([i for i in range(N) if KIND[i] == 'e^c'], key=lambda i: SET[i])
L_m1 = sorted([i for i in range(N) if KIND[i] == 'L' and LA[i]['Q'] == -1], key=lambda i: SET[i])
M_lept_34 = np.zeros((3, 3), dtype=np.int64)
L_triple_pairs = [(1, 2), (0, 2), (0, 1)] # complementary to p = 0, 1, 2 inside {0,1,2}
for p in range(3):
    ep = [i for i in e_roots if SET[i] == (p,)][0]
    for q_idx, pair_qr in enumerate(L_triple_pairs):
        lq = [i for i in L_m1 if SET[i] == pair_qr][0]
        M_lept_34[p, q_idx] = T_trilin(ep, lq, h_dn[(3, 4)])
say("  Setting (b) lepton 3x3 on triple via L^0_{3,4} (divided by 60):\n" + str(M_lept_34 // 60))
sv_lept_3 = np.linalg.svd(M_lept_34 / 60.0, compute_uv=False)
say("  Lepton 3x3 singular values (divided by 60):", [round(float(x), 6) for x in sv_lept_3])

RES = dict(
    setting_a_max_S248=max_S248,
    setting_a_max_S50=max_S50,
    setting_a_rank_50=rank_a_50,
    setting_a_max_down_lepton=max_down_a,
    setting_b_up_triple_eq_chevalley=[str(sp.simplify(v / 60)) for v in sv_3_exact],
    setting_b_up_5_eq_chevalley=[str(sp.simplify(v / 60)) for v in sv_5_exact],
    setting_b_50_nonzero=int(np.sum(sv_b_50 > 1e-8)),
    setting_b_50_zero=int(np.sum(sv_b_50 <= 1e-8)),
    setting_b_30_nonzero=int(np.sum(sv_b_30 > 1e-8)),
    setting_b_30_zero=int(np.sum(sv_b_30 <= 1e-8)),
    setting_b_lept_triple_34_sv=[round(float(x), 6) for x in sv_lept_3],
    verdict_setting_a="all up-type (and down/lepton) masses vanish at this level (rank 0)",
    verdict_setting_b="one up-type generation massless per colour (singular values (sqrt(3), sqrt(3), 0) on the triple)",
)
json.dump(RES, open(D / "results.json", "w"), indent=1)
(D / "out.txt").write_text("\n".join(OUT) + "\n")
say(f"Done in {time.time()-T0:.1f}s")
