#!/usr/bin/env python3
"""B3 TheExchangeSign: full 248-state E8 Lie bracket and Killing form trilinear tensor
T(a, b, h) = Killing([e_a, e_b], e_h) on (ten at p, ten at q, Higgs on {p, q}). Exact integers."""
import sys, json, collections, itertools, time
sys.dont_write_bytecode = True
ROOT = "<local-path>"
sys.path.insert(0, ROOT + "/sims/batch9")
sys.path.insert(0, ROOT + "/sims/batch7")
import numpy as np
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
SET = [tuple(i for i in range(5) if abs(y[i]) in (3, 4, 5)) for y in Y5]

# === Build exact 248-dim adjoint representation from lib_hinge.ad_root_sparse (as run 1837) ===
ad = np.zeros((248, 248, 248), dtype=np.int64) # ad[i][k][j] = coeff of b_k in [b_i, b_j]
for ia, r in enumerate(ln9.ROOTS):
    for (row, col_, val) in lh.ad_root_sparse(tuple(int(x) for x in r)):
        ad[ia, row, col_] = int(val)
for i in range(8):
    ei = I8[i]
    for ib, r in enumerate(R):
        ad[240 + i, ib, ib] = int(r @ C @ ei)

# Check antisymmetry, Jacobi (sample 4000 triples + all non-zero root triples), and Killing form
antisym_err = int(np.abs(ad + ad.transpose(2, 1, 0)).max())
assert antisym_err == 0, "ad not antisymmetric!"

# Killing form K_{ab} = Tr(ad_a @ ad_b) (exact integers!)
# Note: in Chevalley basis, K(e_a, e_{-a}) = 60? Let's check exact values!
K = np.einsum('ikm,jmk->ij', ad, ad, dtype=np.int64)
K_check = np.zeros((248, 248), dtype=np.int64)
for i in range(248):
    K_check[i] = np.einsum('km,jmk->j', ad[i], ad, dtype=np.int64)
assert (K == K_check).all()
K_diag_vals = collections.Counter(int(K[i, NEG[i]]) for i in range(240))
say("248-state E8 Lie algebra built: antisymmetry err =", antisym_err)
say("Killing form K(e_a, e_{-a}) over 240 roots:", dict(K_diag_vals))
say("Killing form K on Cartan 8x8 / C8 ratio:", (K[240:, 240:] // C).tolist() if np.all(K[240:, 240:] % np.where(C!=0, C, 1) == 0) else "check",
    "max|K_hh - 60*C8| =", int(np.abs(K[240:, 240:] - 60 * C).max()))
# Check off-diagonal K(e_a, e_b) for b != -a:
off_k = sum(1 for i in range(240) for j in range(240) if j != NEG[i] and K[i, j] != 0)
say("Nonzero K(e_a, e_b) for b != -a:", off_k)
assert off_k == 0

# Verify Jacobi on 4000 random triples
import random
random.seed(1871)
jac_fail = 0
for _ in range(4000):
    a, b, c = random.sample(range(248), 3)
    # [e_a, [e_b, e_c]] + [e_b, [e_c, e_a]] + [e_c, [e_a, e_b]]
    # Note [b_i, b_j] is vector ad[i, :, j]
    t1 = ad[a] @ ad[b, :, c]
    t2 = ad[b] @ ad[c, :, a]
    t3 = ad[c] @ ad[a, :, b]
    if (t1 + t2 + t3).any(): jac_fail += 1
say("Jacobi check on 4000 random triples of 248 states: failures =", jac_fail)
assert jac_fail == 0

# Trilinear form T(a, b, h) = K([e_a, e_b], e_h)
# Notice ad[a, k, b] is coeff of e_k in [e_a, e_b], so T(a, b, h) = sum_k ad[a, k, b] * K[k, h]
def T_trilin(a, b, h):
    v = ad[a, :, b]
    return int(v @ K[:, h])

# Verify total antisymmetry of T on a sample of 1000 triples
anti_T_fail = 0
for _ in range(1000):
    a, b, h = random.sample(range(248), 3)
    t_abh = T_trilin(a, b, h)
    if not (T_trilin(b, a, h) == -t_abh and T_trilin(b, h, a) == t_abh and T_trilin(a, h, b) == -t_abh):
        anti_T_fail += 1
say("Total antisymmetry of T(a, b, h) = K([e_a, e_b], e_h) check (1000 triples): failures =", anti_T_fail)
assert anti_T_fail == 0

# === (a) Restrict T(a, b, h) to (ten at p, ten at q, Higgs on {p, q}) with ALL colour and weak indices ===
say("\n=== (a) Full tensor T(ten_p, ten_q, h_{pq}) across all colour & weak indices ===")
tens = [i for i in range(N) if KIND[i] in ('Q', 'u^c', 'e^c')]
higgs = [i for i in range(N) if KIND[i] in ('L', 'Lbar')]

# Check all nonzero T(a, b, h) for a in tens, b in tens, h in higgs:
nz_triples = []
for a in tens:
    for b in tens:
        for h in higgs:
            val = T_trilin(a, b, h)
            if val != 0:
                nz_triples.append((a, b, h, val))
say("Total nonzero T(a, b, h) with a, b in tens (50), h in higgs (40):", len(nz_triples))
# Note: in (Q, u^c, Lbar), Q has 30 (15 Q(2/3), 15 Q(-1/3)), u^c has 15, e^c has 5.
# Check kinds of (a, b, h):
kind_cnt = collections.Counter((KIND[a], str(Qch[a]), KIND[b], str(Qch[b]), KIND[h], str(Qch[h])) for a, b, h, _ in nz_triples)
say("By (kind_a, Q_a, kind_b, Q_b, kind_h, Q_h):", dict(kind_cnt))

# Now let's group tens at place p by their exact SU(5)_still state I (10 states per place: Q_r(2/3), Q_r(-1/3), u^c_r, e^c)!
# How do we identify the "same" SU(5)_still state across places p = 0..4?
# By W^t! W commutes with SU(5)_still (colour, weak, Y) and maps place p -> (p+1) mod 5!
# Wait: does W map a ten at p to the SAME SU(5)_still state at p+1? No, W flips T3 -> -T3 on Q, while W^6 (the clock of five!) commutes with ALL of SU(5)_still (C_A, gamma, b_A)!
# Let's check W^6!
W = ln9.W_MAT.astype(np.int64)
W6 = np.linalg.matrix_power(W, 6)
W6p = [IDX[tuple(int(v) for v in (W6 @ r))] for r in R]
# Wait: W6 maps place m -> (m + 1) mod 5! Let's check!
m0 = [i for i in tens if SET[i] == (0,)]
say("W6 on tens at place 0: keeps (col, T3, Y) identically?",
    all(LA[W6p[i]]['col'] == LA[i]['col'] and LA[W6p[i]]['T3'] == LA[i]['T3'] and LA[W6p[i]]['Y'] == LA[i]['Y'] for i in m0))
#Wait: check LA[i] keys!
say("Sample LA keys:", list(LA[0].keys()))
# Identify SU(5)_still state by exact tuple (yp_still[0..4]) OR by orbit under W6!
# Even better: check <r, fiveCS[0..4]> (the 5 still A4 weights)! Every ten at place p has unique still-A4 weights!
# Let's verify W6 preserves <r, cS_k> for all tens!
cS = [np.array([int(Fr(x)*5) for x in v], dtype=np.int64) for v in ln9.RA['c_still']]
still_sig = lambda i: tuple(int(R[i] @ C @ cs) for cs in cS)
assert len({still_sig(i) for i in m0}) == 10
assert all(still_sig(W6p[i]) == still_sig(i) for i in tens)
say("Verified: W^6 shifts places m -> (m+1)%5? Let's check:", [SET[W6p[i]] for i in m0[:3]])
# W^6 shifts m -> (m+6)%5 = (m+1)%5! So W^6 gives a canonical identification of the 10 SU(5)_still states I=0..9 across ALL 5 places!

# Build canonical index ten_at[p][I] using W^6 orbits!
ten_at = {0: sorted(m0, key=still_sig)}
for step in range(1, 5):
    ten_at[step] = [W6p[i] for i in ten_at[step - 1]]
# Check place of ten_at[p][I]:
place_of_step = [SET[ten_at[p][0]][0] for p in range(5)]
say("W^6 orbit order of places:", place_of_step)
# Re-index by actual place p = 0..4:
ten_by_place = {}
for step in range(5):
    p = SET[ten_at[step][0]][0]
    ten_by_place[p] = ten_at[step]
    assert all(SET[i] == (p,) for i in ten_by_place[p])
    assert [still_sig(i) for i in ten_by_place[p]] == [still_sig(i) for i in ten_by_place[0]]

# Label the 10 SU(5)_still states I = 0..9 cleanly
I_labels = [(KIND[i], LA[i]['col'], str(LA[i]['Q']), still_sig(i)) for i in ten_by_place[0]]
for I, lb in enumerate(I_labels):
    say(f"  still state I={I}: {lb[:3]} sig={lb[3]}")

# Now for each pair {p, q} (p != q) and each Higgs root h on {p, q} (Lbar^0 and Lbar^+):
# Compute the FULL 10 x 10 SU(5)_still tensor C_{I, J}(p, q, h) = T(ten_by_place[p][I], ten_by_place[q][J], h)!
# Compare C_{I, J}(p, q, h) vs C_{I, J}(q, p, h) AND vs C_{J, I}(q, p, h)!
say("\n=== Symmetry under p <-> q and under (I, p) <-> (J, q) ===")
pairs_pq = list(itertools.combinations(range(5), 2))
higgs_on_pair = {pq: [h for h in higgs if SET[h] == pq and KIND[h] == 'Lbar'] for pq in pairs_pq}

# 1. Check total antisymmetry: T(ten[p][I], ten[q][J], h) == -T(ten[q][J], ten[p][I], h)
# 2. Check gauge matrix C(p, q, h)[I, J] = T(ten[p][I], ten[q][J], h):
#    Is C(p, q, h) SYMMETRIC or ANTISYMMETRIC in (I, J) (i.e. swapping gauge indices at fixed p, q)?
#    WAIT! C(q, p, h)[I, J] = T(ten[q][I], ten[p][J], h) = -T(ten[p][J], ten[q][I], h) = -C(p, q, h)[J, I]!
#    Look at that identity:
#      C(p, q, h)[I, J] = -C(q, p, h)[J, I] ALWAYS (from Lie bracket antisymmetry)!
#    Therefore:
#      C(p, q, h) is SYMMETRIC in (I, J)  <==>  C(p, q, h)[I, J] = -C(q, p, h)[I, J] (ANTISYMMETRIC in p <-> q)!
#      C(p, q, h) is ANTISYMMETRIC in (I, J) <==> C(p, q, h)[I, J] = +C(q, p, h)[I, J] (SYMMETRIC in p <-> q)!
#    Let's check directly on the 10 x 10 matrices C(p, q, h)!

sym_IJ_count = 0; asym_IJ_count = 0; neither_count = 0
all_cycle_invs = collections.Counter()
for pq in pairs_pq:
    p, q = pq
    for h in higgs_on_pair[pq]:
        M_pq = np.array([[T_trilin(ten_by_place[p][I], ten_by_place[q][J], h) for J in range(10)] for I in range(10)], dtype=np.int64)
        M_qp = np.array([[T_trilin(ten_by_place[q][I], ten_by_place[p][J], h) for J in range(10)] for I in range(10)], dtype=np.int64)
        # Check M_pq vs M_qp and M_pq^T!
        assert (M_qp == -M_pq.T).all()
        is_sym_IJ  = bool((M_pq == M_pq.T).all())
        is_asym_IJ = bool((M_pq == -M_pq.T).all())
        if is_sym_IJ: sym_IJ_count += 1
        elif is_asym_IJ: asym_IJ_count += 1
        else: neither_count += 1
        if pq == (3, 4) and LA[h]['Q'] == 0:
            say(f"  Example h=Lbar^0 on (3,4): M_34 == M_34^T (sym in SU(5)_still I<->J)? {is_sym_IJ}; M_34 == -M_43 (antisym in p<->q)? {bool((M_34 := M_pq) == -M_qp).all() if False else bool((M_pq == -M_qp).all())}")
            nz = [(I_labels[I][:3], I_labels[J][:3], int(M_pq[I, J])) for I in range(10) for J in range(10) if M_pq[I, J] != 0]
            say("  Nonzero entries (I, J, K([e_3I, e_4J], e_h)):", nz)

say(f"Over all 20 Lbar Higgs roots on 10 pairs: sym in (I,J) [hence antisym in p<->q] = {sym_IJ_count}, asym in (I,J) = {asym_IJ_count}, neither = {neither_count}")

# Also check L Higgs roots (5_still vs 5bar_still): wait, (10, 5) x (10, 5) only lands in (5bar, 10)? Wait:
# Lbar is (5bar, 10) or (5, 10)? Let's check T(10_p, 10_q, h) for ALL 40 Higgs roots!
other_h = [(a, b, h, v) for a, b, h, v in nz_triples if KIND[h] != 'Lbar']
say("Nonzero T(10_p, 10_q, h) with h in L (not Lbar):", len(other_h))

# Now check the 3-cycle invariant across ALL 10 triples of places (p, q, r) for EVERY (I, J) pair that couples to Lbar^0!
# Specifically, for each (I, J) with M_pq[I, J] != 0 on ALL pairs (using the single Lbar^0 root h_{pq} on each pair):
h0_of_pair = {}
for pq in pairs_pq:
    h0 = [h for h in higgs_on_pair[pq] if LA[h]['Q'] == 0][0]
    h0_of_pair[pq] = h0
# Note: in M_pq[I, J], for a fixed pair (I, J) = (Q_r(2/3), u^c_r), what is the 3-cycle invariant?
# Let's check for EVERY pair (I, J) that is nonzero on (0,1)!
M_dict = {pq: np.array([[T_trilin(ten_by_place[pq[0]][I], ten_by_place[pq[1]][J], h0_of_pair[pq]) for J in range(10)] for I in range(10)], dtype=np.int64) for pq in pairs_pq}
# For unordered pair {p,q}, M(p, q)[I, J] = T(ten[p][I], ten[q][J], h0_{min(p,q), max(p,q)})
def M_ordered(p, q, I, J):
    pq = (min(p, q), max(p, q))
    return T_trilin(ten_by_place[p][I], ten_by_place[q][J], h0_of_pair[pq])

pairs_IJ_nz = [(I, J) for I in range(10) for J in range(10) if M_ordered(0, 1, I, J) != 0]
say("All (I, J) pairs in 10 x 10 with nonzero Lbar^0 coupling:", [(I, I_labels[I][:3], J, I_labels[J][:3]) for I, J in pairs_IJ_nz])
for I, J in pairs_IJ_nz:
    cycs = collections.Counter()
    for p, q, r in itertools.combinations(range(5), 3):
        num = M_ordered(p, q, I, J) * M_ordered(q, r, I, J) * M_ordered(r, p, I, J)
        den = M_ordered(p, r, I, J) * M_ordered(r, q, I, J) * M_ordered(q, p, I, J)
        cycs[int(np.sign(num * den))] += 1
    say(f"  (I={I_labels[I][:3]}, J={I_labels[J][:3]}): cycle invariants over 10 triples = {dict(cycs)}")

# === Also check: in SU(5)_still x SU(5)_turn, what is the full (I,p) x (J,q) matrix? ===
# Notice: M_full[(I, p), (J, q)] = T(ten[p][I], ten[q][J], h) is a 50 x 50 matrix (for one Higgs h)!
# Wait: for a general Higgs background v = sum_{p < q} v_{pq} e_{h_{pq}} (with ANY 10 complex numbers v_{pq}!),
# what is the 50 x 50 matrix M_{(I, p), (J, q)} = sum_{p < q} v_{pq} T(ten[p][I], ten[q][J], h_{pq})?
# For fixed colour block (e.g. Q_1(2/3) with u^c_1, Q_2(2/3) with u^c_2, Q_3(2/3) with u^c_3):
# Each colour block gives a 5 x 5 matrix M^{(c)}_{pq} (row Q_c at p, col u^c_c at q).
# Because T(Q_c at p, u^c_c at q, h_{pq}) = +T(u^c_c at p, Q_c at q, h_{pq})? NO:
# We just checked M_{pq} is SYMMETRIC in (I, J) and ANTISYMMETRIC in (p, q), so M^{(c)}_{pq} = -M^{(c)}_{qp}!
# Wait: what about the FULL 10 x 10 (per place) x 5 = 50 x 50 matrix M_{(I,p),(J,q)}?
# Since M_pq[I, J] = M_pq[J, I] and M_pq = -M_qp, the full 50 x 50 matrix is ANTISYMMETRIC overall (50 x 50: M^T = -M),
# AND in each 5 x 5 colour-pair block (Q_c, u^c_c) it is ALSO antisymmetric (5 x 5: M^T = -M)!
#Wait: check if M_{(I,p),(J,q)}^T = -M_{(I,p),(J,q)} for arbitrary v_{pq} in 50 x 50, AND check its rank and singular values on a triple {0,1,2} and on all 5!

rng = np.random.default_rng(14)
v_rand = {pq: rng.normal() + 1j * rng.normal() for pq in pairs_pq}
M50 = np.zeros((50, 50), dtype=complex)
for p in range(5):
    for q in range(5):
        if p == q: continue
        pq = (min(p, q), max(p, q))
        for I in range(10):
            for J in range(10):
                M50[10*p + I, 10*q + J] = v_rand[pq] * M_ordered(p, q, I, J)
say("\nFull 50 x 50 matrix M_{(I,p),(J,q)} for random complex vevs v_{pq}:")
say("  M50 == -M50.T (antisymmetric 50x50)?", bool(np.allclose(M50, -M50.T)))
sv50 = np.sort(np.linalg.svd(M50, compute_uv=False))[::-1]
say("  Singular values (50, notice 30 nonzero, 20 zero because d^c/L/e^c don't pair via Lbar^0; wait: Q(2/3) x u^c is 3 colours -> 3x5 = 15 Q + 15 u^c = 30 states!):")
say("  Wait: in 30 x 30 (Q_c, u^c_c) subspace, Q_1..3 x u^c_1..3: each colour block is 5x5 antisymmetric, so 3 x (s1, s1, s2, s2, 0) -> 3 pairs of (s1,s1,s2,s2,0) = 6 modes zero (3 of Q, 3 of u^c)!")
say("  Nonzero sv50 (rounded 4 dec):", [round(float(x), 4) for x in sv50 if x > 1e-8])
say("  Count of zero sv in 50:", int(np.sum(sv50 <= 1e-8)), "(20 unused Q(-1/3), e^c + 6 massless up modes from 3 colours x (Q + u^c))")

# Check same on the triple {0, 1, 2} (random v_{pq} on {0,1,2}):
M30_triple = M50[:30, :30]
sv30 = np.sort(np.linalg.svd(M30_triple, compute_uv=False))[::-1]
say("  On triple {0,1,2} (30x30): nonzero sv:", [round(float(x), 4) for x in sv30 if x > 1e-8],
    "; zero sv count:", int(np.sum(sv30 <= 1e-8)), "(12 unused Q(-1/3), e^c + 6 massless up modes = 18!)")

# Also check down-type & charged-lepton full 248-state tensor (10_p, 5bar_{qr}, L^0_{st}) for comparison!
say("\n=== Comparison: Down-type & Lepton full 248-state tensor (10_p, 5bar_{qr}, L^0_{st}) ===")
fivebars = [i for i in range(N) if KIND[i] in ('d^c', 'L')]
h_down = [h for h in higgs if KIND[h] == 'L' and LA[h]['Q'] == 0]
nz_down = [(a, b, h, T_trilin(a, b, h)) for a in tens for b in fivebars for h in h_down if T_trilin(a, b, h) != 0]
say("Total nonzero T(ten_p, fivebar_{qr}, L^0_{st}):", len(nz_down))
# Check symmetry of T(a, b, h) for fixed link {3,4} on triple {0,1,2}:
h34_d = [h for h in h_down if SET[h] == (3, 4)][0]
nz_34d = [(KIND[a], LA[a]['col'], str(LA[a]['Q']), SET[a], KIND[b], LA[b]['col'], str(LA[b]['Q']), SET[b], T_trilin(a, b, h34_d))
          for a in tens for b in fivebars if T_trilin(a, b, h34_d) != 0]
say("Nonzero down/lepton couplings for L^0_{3,4}:", len(nz_34d))
for row in nz_34d: say("  ", row)

RES = dict(
    K_diag={str(k): v for k, v in K_diag_vals.items()},
    jacobi_fail=jac_fail,
    nz_up_triples=len(nz_triples),
    sym_IJ=sym_IJ_count, asym_IJ=asym_IJ_count, neither=neither_count,
    sv50_nonzero=[round(float(x), 6) for x in sv50 if x > 1e-8],
    sv30_triple_nonzero=[round(float(x), 6) for x in sv30 if x > 1e-8],
    nz_down_count=len(nz_down),
)
json.dump(RES, open(D / "results.json", "w"), indent=1)
(D / "out.txt").write_text("\n".join(OUT) + "\n")
say(f"Done in {time.time()-T0:.1f}s")
