"""C1 LiftedTickAll256: lifted tick on the full 248 and affine loop roots across all 256 orientations."""
import itertools
import json
import os
import sys
import time
from collections import Counter
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT_DIR = "<local-path>"
sys.path.insert(0, ROOT_DIR + "/sims/batch9")
import lib_batch9 as ln9

t0 = time.time()
lines = []
def log(*a):
    s = f"[{time.time() - t0:6.2f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True)
    lines.append(s)

# 1. Reuse run1837 head (up to "# order and spectrum") for 248x248 e8 and n_simple
src37 = open(ROOT_DIR + "/sims/run1837/run.py").read()
head37 = src37.split("# order and spectrum")[0]
ns37 = {"__name__": "r1837_head", "__file__": ROOT_DIR + "/sims/run1837/run.py"}
exec(head37, ns37)

CM = ns37["CM"]           # 8x8 int64 Cartan matrix
R = ns37["R"]             # 240x8 int64 roots
roots = ns37["roots"]     # list of 240 tuples
idx = ns37["idx"]         # dict tuple -> 0..239
ad = ns37["ad"]           # 248x248x248 float
expm_nil = ns37["expm_nil"]
NS = [np.rint(m).astype(np.int64) for m in ns37["NS"]]  # n_1..n_8 as 248x248 int64
Sm = ns37["Sm"]           # s_1..s_8 as 8x8 int64

# Highest root theta and affine node 9 (= node 0) lift n_0
hts = [int(R[i].sum()) for i in range(240)]
th_i = int(np.argmax(hts))
thv = R[th_i]
mth_i = idx[tuple(int(-x) for x in roots[th_i])]
S_THETA8 = np.eye(8, dtype=np.int64) - np.outer(thv, CM @ thv)

# Finite restriction of n_0 (e_0 = E_{-theta} t, f_0 = E_theta t^{-1} at t=1)
Em = ad[mth_i]
Ep = ad[th_i]
n0_fin = np.rint(expm_nil(Em) @ expm_nil(-Ep) @ expm_nil(Em)).astype(np.int64)
assert (n0_fin[240:, 240:] == S_THETA8).all()

NS9 = NS + [n0_fin]       # indices 0..7 = E8 nodes 1..8, index 8 = affine node 9
S9_8 = Sm + [S_THETA8]    # 8x8 linear parts

# 2. Reuse run1838 affine signed-permutation tables on 240 roots
def series(A, m=6):
    out = [np.eye(248)]
    term = np.eye(248)
    for k in range(1, m + 1):
        term = term @ A / k
        out.append(term.copy())
    return out

EE = series(Em)
FF = series(-Ep)
def apply_series(vecs, ser, step):
    out = {}
    for n_, v_ in vecs.items():
        for k, Mk_ in enumerate(ser):
            w_ = Mk_ @ v_
            if np.abs(w_).max() > 1e-12:
                out[n_ + step * k] = out.get(n_ + step * k, 0) + w_
    return out

pm0 = np.zeros(240, dtype=np.int64)
sg0 = np.zeros(240, dtype=np.int64)
sh0 = np.zeros(240, dtype=np.int64)
for b_ in range(240):
    e_ = np.zeros(248)
    e_[b_] = 1.0
    st = {0: e_}
    st = apply_series(st, EE, +1)
    st = apply_series(st, FF, -1)
    st = apply_series(st, EE, +1)
    st = {n_: v_ for n_, v_ in st.items() if np.abs(v_).max() > 1e-9}
    assert len(st) == 1
    n_, v_ = next(iter(st.items()))
    nz = np.where(np.abs(v_) > 1e-9)[0]
    assert len(nz) == 1 and nz[0] < 240 and abs(abs(v_[nz[0]]) - 1) < 1e-9
    pm0[b_] = int(nz[0])
    sg0[b_] = int(np.sign(v_[nz[0]]))
    sh0[b_] = int(n_)

def tab_of_finite(M248):
    M = M248[:240, :240]
    pm = np.zeros(240, dtype=np.int64)
    sg = np.zeros(240, dtype=np.int64)
    for b_ in range(240):
        nz = np.where(M[:, b_] != 0)[0]
        assert len(nz) == 1
        pm[b_] = int(nz[0])
        sg[b_] = int(M[nz[0], b_])
    return pm, sg, np.zeros(240, dtype=np.int64)

GT = [tab_of_finite(NS[i]) for i in range(8)] + [(pm0, sg0, sh0)]
def inv_tab(t_):
    pm, sg, sh = t_
    ipm = np.zeros(240, dtype=np.int64)
    isg = np.zeros(240, dtype=np.int64)
    ish = np.zeros(240, dtype=np.int64)
    ipm[pm] = np.arange(240)
    isg[pm] = sg
    ish[pm] = -sh
    return ipm, isg, ish

GTi = [inv_tab(t_) for t_ in GT]

def compose_tab(t2, t1):
    """Apply t1 first, then t2."""
    p1, s1, h1 = t1
    p2, s2, h2 = t2
    return p2[p1], s1 * s2[p1], h1 + h2[p1]

def pow_tab(t, k):
    res = (np.arange(240, dtype=np.int64), np.ones(240, dtype=np.int64), np.zeros(240, dtype=np.int64))
    base = t
    while k > 0:
        if k & 1:
            res = compose_tab(base, res)
        k >>= 1
        if k:
            base = compose_tab(base, base)
    return res

# 3. 256 orientations from run1816 conventions
EDG = [(4, 3), (3, 1), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)]  # 1-based; bit 1 = first node applied first
def order_of(bits):
    before = {k: set() for k in range(1, 10)}
    for (a, b), s in zip(EDG, bits):
        if s:
            before[b].add(a)
        else:
            before[a].add(b)
    order = []
    left = set(range(1, 10))
    while left:
        nxt = sorted(k for k in left if before[k] <= set(order))
        order.append(nxt[0])
        left.remove(nxt[0])
    return order

BITS = list(itertools.product((1, 0), repeat=8))
I248 = np.eye(248, dtype=np.int64)
I8 = np.eye(8, dtype=np.int64)

# Reading A & B reference data
RA = ln9.RA
RB = ln9.RB
al2 = I8[1]
gp2 = R @ CM @ al2
old_weak_doublets = {i for i in range(240) if abs(int(gp2[i])) == 1}

# Precompute 256 finite torus 2-torsion vectors x in {0,1}^8 -> (-1)^{<alpha, x>}
# Since CM is unimodular, <alpha, x> mod 2 runs over all 256 characters of Q(E8)/2Q(E8).
# Let's parameterize by x in (Z/2)^8 directly in simple-root coords, or dual coords c = CM @ x in (Z/2)^8!
# Using x in {0,1}^8 simple-root coords, t_x(E_alpha) = (-1)^(<alpha, x>).
TORUS_X = np.array(list(itertools.product((0, 1), repeat=8)), dtype=np.int64)  # 256 x 8
TORUS_SG = np.where(((R @ CM @ TORUS_X.T) % 2) == 0, 1, -1).T  # 256 x 240

# Also construct reduced-word lift for a given W (to compare w^_aff_fin vs w^_word)
rho8 = np.rint(np.linalg.solve(CM.astype(float), np.ones(8))).astype(np.int64)
def reduced_word_8(Wmat):
    x = Wmat @ rho8
    wd = []
    while True:
        c = CM @ x
        neg = [i for i in range(8) if c[i] < 0]
        if not neg:
            break
        i = neg[0]
        wd.append(i)
        x = x - c[i] * I8[i]
    Pw = I8.copy()
    for i in wd:
        Pw = Pw @ Sm[i]
    assert (Pw == Wmat).all()
    return wd

log("Setup complete; scanning all 256 orientations...")

W_classes = {}  # W.tobytes() -> info
all_records = []
order_counts = Counter()
word_order_counts = Counter()
w30_matches_neg1_f = 0
fixed_e7a1_ok = 0
affine_256_256_ok = 0
affine_linear_ok = 0
torus_128_ok = 0
torus_coset_ok = 0
wt_patterns = {}
gamma_classes_A = Counter()
gamma_overlap_B = Counter()

EPS_ALL = list(itertools.product((1, -1), repeat=9))

for bi, bt in enumerate(BITS):
    ord1 = order_of(bt)              # 1-based application order
    ord0 = [k - 1 for k in ord1]     # 0-based (8 = affine node 9)

    # 8x8 linear part W_ord
    W_ord = I8.copy()
    for k in ord0:
        W_ord = S9_8[k] @ W_ord

    # 248x248 lift w^_aff_fin(ord): product of NS9[k] applied first->last
    Wh_aff = I248.copy()
    for k in ord0:
        Wh_aff = NS9[k] @ Wh_aff

    # Check order of Wh_aff via powers (W^30 = I8 on Cartan, so check 30 and 60 and divisors)
    P30 = np.linalg.matrix_power(Wh_aff, 30)
    P60 = P30 @ P30
    assert (P60 == I248).all()
    ord_aff = 30 if (P30 == I248).all() else 60
    if ord_aff == 60:
        for d in (1, 2, 3, 4, 5, 6, 10, 12, 15, 20):
            assert not (np.linalg.matrix_power(Wh_aff, d) == I248).all()
    order_counts[ord_aff] += 1

    # Reduced-word lift on distinct W_ord
    wkey = W_ord.tobytes()
    if wkey not in W_classes:
        wd8 = reduced_word_8(W_ord)
        Wh_wd = I248.copy()
        for i in wd8:
            Wh_wd = Wh_wd @ NS[i]
        P30w = np.linalg.matrix_power(Wh_wd, 30)
        P60w = P30w @ P30w
        assert (P60w == I248).all()
        ord_wd = 30 if (P30w == I248).all() else 60
        W_classes[wkey] = {
            "ord_wd": ord_wd, "count": 0, "wd_len": len(wd8),
            "Wh_wd_diag30": np.diag(P30w)[:240].copy(),
            "Wh_wd_is_diag30": bool((P30w == np.diag(np.diag(P30w))).all()),
            "Wh_wd_tr30": int(np.trace(P30w)),
        }
    W_classes[wkey]["count"] += 1
    word_order_counts[W_classes[wkey]["ord_wd"]] += 1

    # Standard affine lift (all +1) -> shift k(alpha) and sign s(alpha)
    tl_std = (np.arange(240, dtype=np.int64), np.ones(240, dtype=np.int64), np.zeros(240, dtype=np.int64))
    for k in ord0:
        tl_std = compose_tab(GT[k], tl_std)
    t30_std = pow_tab(tl_std, 30)
    assert (t30_std[0] == np.arange(240)).all()
    k_vec = t30_std[2]  # integer shifts f_ord(alpha)

    # Find b_ord uniquely from k_vec = R @ CM @ b_ord (since R spans Z^8, CM unimodular)
    # Use first 8 roots that form identity or solve via least squares + exact check
    b_ord = np.rint(np.linalg.lstsq((R @ CM).astype(float), k_vec.astype(float), rcond=None)[0]).astype(np.int64)
    assert (R @ CM @ b_ord == k_vec).all()
    assert (W_ord @ b_ord == b_ord).all()
    assert int(b_ord @ CM @ b_ord) == 30

    # Find gamma_ord: W_ord^15 reverses +-gamma_ord
    W15 = np.linalg.matrix_power(W_ord, 15)
    rev_idx = [i for i in range(240) if (W15 @ R[i] == -R[i]).all()]
    assert len(rev_idx) == 2
    g_ord = R[rev_idx[0]]
    gp_ord = R @ CM @ g_ord
    assert ((k_vec - gp_ord) % 2 == 0).all()

    # Check P30 vs (-1)^f_ord and fixed algebra E7+A1 (trace 24, 112 at -1, 136 at +1)
    is_diag30 = (P30 == np.diag(np.diag(P30))).all()
    diag30 = np.diag(P30)
    expected_diag = np.concatenate([(-1) ** (k_vec % 2), np.ones(8, dtype=np.int64)])
    if is_diag30 and (diag30 == expected_diag).all():
        w30_matches_neg1_f += 1
    tr30 = int(np.trace(P30))
    n_minus1 = int((diag30[:240] == -1).sum())
    n_plus1 = int((diag30 == 1).sum())
    if tr30 == 24 and n_minus1 == 112 and n_plus1 == 136:
        fixed_e7a1_ok += 1

    wd_matches_neg1_f = bool((W_classes[wkey]["Wh_wd_diag30"] == (-1) ** (k_vec % 2)).all())

    # (3) All 512 choices of n_i or n_i^-1 in affine lift
    # Since k_vec is independent of n_i vs n_i^-1? Let's verify all 512!
    # Wait: tl_one for each step can be GT[k] or GTi[k].
    # Build prefix/suffix? Or fast binary exponentiation per eps (512 * 8 compositions):
    # Wait: even faster! Let's compute directly for all 512 using pow_tab:
    n_plus_aff = 0
    n_neg1k_aff = 0
    # First get single-node flip weights (9 checks)
    wts = []
    for flip_node in range(9):
        tl = (np.arange(240, dtype=np.int64), np.ones(240, dtype=np.int64), np.zeros(240, dtype=np.int64))
        for k in ord0:
            tl = compose_tab(GTi[k] if k == flip_node else GT[k], tl)
        t30 = pow_tab(tl, 30)
        assert (t30[0] == np.arange(240)).all() and (t30[2] == k_vec).all()
        if (t30[1] == 1).all():
            wts.append(1)
        elif (t30[1] == (-1) ** (k_vec % 2)).all():
            wts.append(0)
        else:
            raise RuntimeError(f"Unexpected sign pattern for {bt}, flip {flip_node}")

    # Now verify ALL 512 choices match the linear mod-2 rule!
    lin_ok = True
    for eps in EPS_ALL:
        tl = (np.arange(240, dtype=np.int64), np.ones(240, dtype=np.int64), np.zeros(240, dtype=np.int64))
        for k in ord0:
            tl = compose_tab(GT[k] if eps[k] > 0 else GTi[k], tl)
        t30 = pow_tab(tl, 30)
        assert (t30[0] == np.arange(240)).all() and (t30[2] == k_vec).all()
        pred_plus = (sum(wts[k] for k in range(9) if eps[k] < 0) % 2 == 1)
        if (t30[1] == 1).all():
            n_plus_aff += 1
            lin_ok &= pred_plus
        elif (t30[1] == (-1) ** (k_vec % 2)).all():
            n_neg1k_aff += 1
            lin_ok &= (not pred_plus)
        else:
            lin_ok = False
    if n_plus_aff == 256 and n_neg1k_aff == 256:
        affine_256_256_ok += 1
    if lin_ok:
        affine_linear_ok += 1

    # Check graph / pairing rules for wts!
    # In 0-based nodes 0..7 = E8, 8 = affine node 9 (-theta)
    # Pairings <alpha_i, gamma_ord> mod 2 and <alpha_i, b_ord> mod 2:
    pair_g_mod2 = [int((CM @ g_ord)[i]) % 2 for i in range(8)] + [int(-(thv @ CM @ g_ord)) % 2]
    pair_b_mod2 = [int((CM @ b_ord)[i]) % 2 for i in range(8)] + [int(-(thv @ CM @ b_ord)) % 2]
    # Also check: is wts == pair_g_mod2 or pair_b_mod2? Wait: in outward order,
    # g_ord = (-1,-2,-2,-3,-2,-2,-1,-1); CM @ g_ord = (0, -1, 0, 0, -1, 0, -1, 0)? Wait let's check!
    matches_g = (wts == pair_g_mod2)
    matches_b = (wts == pair_b_mod2)

    # (4) 256 finite torus 2-torsion lifts t_x w^
    # On roots: compose t_x (perm=id, sg=TORUS_SG[ix]) with tl_fin_w (perm=pm_w, sg=sg_w)
    pm_w, sg_w, _ = tab_of_finite(Wh_aff)
    # Vectorized over all 256 x:
    # Step 1: apply Wh_aff then t_x: new_sg[x, b] = sg_w[b] * TORUS_SG[x, pm_w[b]]?
    # Wait: (t_x @ Wh_aff)[:, b] = sg_w[b] * TORUS_SG[x, pm_w[b]] * e_{pm_w[b]}!
    sg_step = sg_w[None, :] * TORUS_SG[:, pm_w]  # 256 x 240
    # Power 30 by binary exponentiation on (perm, sg_mat):
    p_cur = pm_w.copy()
    s_cur = sg_step.copy()
    p_res = np.arange(240, dtype=np.int64)
    s_res = np.ones((256, 240), dtype=np.int64)
    kpow = 30
    while kpow > 0:
        if kpow & 1:
            s_res = s_res * s_cur[:, p_res]
            p_res = p_cur[p_res]
        kpow >>= 1
        if kpow:
            s_cur = s_cur * s_cur[:, p_cur]
            p_cur = p_cur[p_cur]
    assert (p_res == np.arange(240)).all()
    is_ord30_t = (s_res == 1).all(axis=1)
    n_ord30_t = int(is_ord30_t.sum())
    if n_ord30_t == 128:
        torus_128_ok += 1
    # Check coset: <x, b_ord> mod 2 == 1
    xb_mod2 = ((TORUS_X @ CM @ b_ord) % 2) == 1
    if (is_ord30_t == xb_mod2).all():
        torus_coset_ok += 1

    # (5) Reading A and Reading B odd-root counts
    odd_ord = {i for i in range(240) if int(gp_ord[i]) % 2 != 0}
    assert len(odd_ord) == 112
    # Reading A: in orientation's own frame, |f_ord| distribution on odd roots:
    abs_f_hist = tuple(sorted(Counter(abs(int(k_vec[i])) for i in odd_ord).items()))
    gamma_classes_A[abs_f_hist] += 1
    # Reading B: overlap with old weak doublets (alpha_2) and old matter (128)
    ov_weak = len(odd_ord & old_weak_doublets)
    ov_matter = sum(1 for i in odd_ord if RB["labels"][i]["cls"].startswith("matter("))
    gamma_overlap_B[(ov_weak, ov_matter)] += 1

    wt_key = tuple(wts)
    if wt_key not in wt_patterns:
        wt_patterns[wt_key] = {
            "count": 0,
            "example_bits": "".join(map(str, bt)),
            "example_ord1": ord1,
            "wts": wts,
            "pair_g_mod2": pair_g_mod2,
            "pair_b_mod2": pair_b_mod2,
            "matches_g": matches_g,
            "matches_b": matches_b,
        }
    wt_patterns[wt_key]["count"] += 1

    all_records.append({
        "bits": "".join(map(str, bt)),
        "ord1": ord1,
        "ord_aff": ord_aff,
        "ord_wd": W_classes[wkey]["ord_wd"],
        "wd_matches_neg1_f": wd_matches_neg1_f,
        "wd_tr30": W_classes[wkey]["Wh_wd_tr30"],
        "b_ord": b_ord.tolist(),
        "g_ord": g_ord.tolist(),
        "wts": wts,
        "matches_g_mod2": matches_g,
        "matches_b_mod2": matches_b,
        "torus_ord30": n_ord30_t,
        "ov_weak_B": ov_weak,
        "ov_matter_B": ov_matter,
    })

    if (bi + 1) % 64 == 0:
        log(f"Processed {bi + 1}/256 orientations...")

n_match_g = sum(1 for r in all_records if r["matches_g_mod2"])
n_match_b = sum(1 for r in all_records if r["matches_b_mod2"])

# Check Reading A outward breakdown & Reading B H breakdown explicitly
out_odd = {i for i in range(240) if int((R @ CM @ np.array([-1,-2,-2,-3,-2,-2,-1,-1]))[i]) % 2 != 0}
ra_kinds = Counter((RA["labels"][i]["kind"], RA["labels"][i]["f"]) for i in out_odd)
rb_kinds_H = Counter(RB["labels"][i]["cls"].split("[")[0].lstrip("-") for i in old_weak_doublets)

res = {
    "n_orientations": len(BITS),
    "n_distinct_W": len(W_classes),
    "order_of_aff_finite_lift_counts": dict(order_counts),
    "order_of_reduced_word_lift_counts": dict(word_order_counts),
    "w30_matches_(-1)^f_all_240_count": w30_matches_neg1_f,
    "wd30_matches_(-1)^f_all_240_count": sum(1 for r in all_records if r["wd_matches_neg1_f"]),
    "wd_tr30_hist": dict(Counter(r["wd_tr30"] for r in all_records)),
    "w30_fixed_E7_plus_A1_dim136_count": fixed_e7a1_ok,
    "affine_512_splits_256_256_count": affine_256_256_ok,
    "affine_linear_mod2_rule_holds_count": affine_linear_ok,
    "n_distinct_weight_vectors": len(wt_patterns),
    "weight_vector_matches_pair_gamma_mod2_count": n_match_g,
    "weight_vector_matches_pair_b_mod2_count": n_match_b,
    "weight_patterns_summary": list(wt_patterns.values()),
    "torus_T2_128_order30_count": torus_128_ok,
    "torus_T2_coset_<x,b>_eq_1_mod2_count": torus_coset_ok,
    "reading_A_abs_f_on_112_odd_all256": {str(k): v for k, v in gamma_classes_A.items()},
    "reading_A_outward_kinds_112": {str(k): v for k, v in sorted(ra_kinds.items())},
    "reading_B_H_old_weak_doublets_count": len(old_weak_doublets),
    "reading_B_H_old_weak_doublets_cls": dict(rb_kinds_H),
    "reading_B_gamma_ord_overlap_(old_weak_doublets, old_matter)_over_256": {str(k): v for k, v in sorted(gamma_overlap_B.items())},
    "sample_outward_record": all_records[-1] if all_records[-1]["bits"] == "11111111" else next(r for r in all_records if r["bits"] == "11111111"),
    "records": all_records,
}

with open(os.path.join(HERE, "results.json"), "w") as f:
    json.dump(res, f, indent=1)

log("=== SUMMARY ===")
log("Distinct W:", len(W_classes), "aff orders:", dict(order_counts), "word orders:", dict(word_order_counts))
log("w30=(-1)^f:", w30_matches_neg1_f, "/ 256; E7+A1 dim 136:", fixed_e7a1_ok, "/ 256")
log("Affine 256/256:", affine_256_256_ok, "/ 256; linear mod 2:", affine_linear_ok, "/ 256")
log("Weight matches <alpha_i, gamma_ord> mod 2:", n_match_g, "/ 256; <alpha_i, b_ord> mod 2:", n_match_b, "/ 256")
log("Torus 128/256:", torus_128_ok, "/ 256; coset <x,b>=1 mod 2:", torus_coset_ok, "/ 256")
log("Reading A |f| dist:", dict(gamma_classes_A))
log("Reading B (ov_weak, ov_matter):", dict(gamma_overlap_B))

with open(os.path.join(HERE, "output.txt"), "w") as f:
    f.write("\n".join(lines) + "\n")
