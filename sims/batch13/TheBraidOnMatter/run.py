#!/usr/bin/env python3
"""B4 TheBraidOnMatter: orbits of <a_p, b_p> on the 240 roots with Reading A & B labels,
Delta_p = a_p b_p a_p on moved vs fixed roots, Delta_p^2, Delta_p commutativity and bridges,
and exhaustive involution test in g C(W) and W <-> H^-1."""
import collections, json, sys
from pathlib import Path
import numpy as np

sys.dont_write_bytecode = True
ROOT = Path("<local-path>")
sys.path.insert(0, str(ROOT / "sims/run1857"))
from common import R, C8, PR, IDX, NEG, Wm, Hm, G as Gm, GI as Gim, perm_of, LA, LB

D = Path(__file__).resolve().parent
lines = []
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s, flush=True)
    lines.append(s)

def inv_mat(M):
    return np.linalg.inv(M.astype(float)).round().astype(np.int64)

def inv_p(p):
    q = np.empty_like(p); q[p] = np.arange(len(p)); return q

Wp = perm_of(Wm).astype(np.int64)
Hp = perm_of(Hm).astype(np.int64)
Gp = perm_of(Gm).astype(np.int64)

def mat_pow(M, k):
    out = np.eye(8, dtype=np.int64)
    for _ in range(k): out = out @ M
    return out

def label_A(idx):
    r = LA[idx]
    return f"{r['kind']}|col={r['col']}|T3={r['T3']}|Y={r['Y']}|f={r['f']}"

def label_B(idx):
    r = LB[idx]
    nm = f"({r['name']},c{r['copy']})" if r["name"] else ""
    return f"{r['cls']}{nm}|T3={r['T3']}|Y={r['Y']}"

def kind_A(idx): return LA[idx]["kind"]
def cls_B(idx): return LB[idx]["cls"]

def enum_perms(gens):
    id_p = np.arange(240, dtype=np.int64)
    seen = {id_p.tobytes(): id_p}; q = collections.deque([id_p])
    while q:
        c = q.popleft()
        for g in gens:
            nx = g[c]; kb = nx.tobytes()
            if kb not in seen: seen[kb] = nx; q.append(nx)
    return list(seen.values())

# 1. Orbits of G_p = <a_p, b_p> on 240 roots + labels in A and B, plus Delta_p action!
orbit_report = {}
deltas = {}
delta_mats = {}
for p_prime, exp in ((2, 15), (3, 10), (5, 6)):
    Am = mat_pow(Wm, exp); Bm = mat_pow(Hm, exp)
    Ap = perm_of(Am); Bp = perm_of(Bm)
    assert np.array_equal(Ap[Bp[Ap]], Bp[Ap[Bp]])
    Dp_m = Am @ Bm @ Am
    Dp_p = perm_of(Dp_m)
    deltas[p_prime] = Dp_p
    delta_mats[p_prime] = Dp_m
    Gp_els = enum_perms([Ap, Bp])
    seen = set(); orbs = []
    for i in range(240):
        if i in seen: continue
        orb = sorted({int(g[i]) for g in Gp_els})
        seen.update(orb); orbs.append(orb)
    size_hist = collections.Counter(len(o) for o in orbs)
    # Summarize non-trivial orbits (all of them if <= 10, else summarize by A-kind and B-cls)
    orb_summaries = []
    for oi, orb in enumerate(orbs):
        ka = collections.Counter(kind_A(i) for i in orb)
        kb = collections.Counter(cls_B(i) for i in orb)
        if len(orb) > 1 or p_prime == 3 or (p_prime == 2 and oi < 5):
            orb_summaries.append({"size": len(orb), "A_kinds": dict(ka), "B_classes": dict(kb)})
    fixed_roots = [i for i in range(240) if int(Dp_p[i]) == i]
    moved_roots = [i for i in range(240) if int(Dp_p[i]) != i]

    def purity(idx_list, map_fn, src_fn, dst_fn):
        # For each value of src_fn(i), count distinct values of dst_fn(map_fn(i)); find total consistent roots
        buckets = collections.defaultdict(collections.Counter)
        for i in idx_list:
            buckets[src_fn(i)][dst_fn(map_fn(i))] += 1
        max_match = sum(max(cnt.values()) for cnt in buckets.values())
        pure_src = [k for k, cnt in buckets.items() if len(cnt) == 1]
        return max_match, len(idx_list), pure_src, {str(k): dict(v) for k, v in buckets.items()}

    m_AB_all = purity(range(240), Dp_p.__getitem__, kind_A, cls_B)
    m_AB_mov = purity(moved_roots, Dp_p.__getitem__, kind_A, cls_B)
    m_BA_mov = purity(moved_roots, Dp_p.__getitem__, cls_B, kind_A)
    m_T3_all = purity(range(240), Dp_p.__getitem__, lambda i: LA[i]["T3"], lambda j: LB[j]["T3"])
    m_T3_mov = purity(moved_roots, Dp_p.__getitem__, lambda i: LA[i]["T3"], lambda j: LB[j]["T3"])

    # Delta_p^2 characterization
    Dp2_m = Dp_m @ Dp_m
    Dp2_p = perm_of(Dp2_m)
    dp2_ord = 1
    cur = Dp_m.copy()
    while not np.array_equal(cur, np.eye(8, dtype=np.int64)):
        cur = Dp_m @ cur; dp2_ord += 1
    # Check eigenspaces of Dp2_m:
    eig_p1 = sum(1 for v in np.linalg.eigvals(Dp2_m) if abs(v - 1) < 1e-6)
    eig_m1 = sum(1 for v in np.linalg.eigvals(Dp2_m) if abs(v + 1) < 1e-6)
    # Also check if Dp2 is central in G_p:
    is_cent = np.array_equal(Dp2_m @ Am, Am @ Dp2_m) and np.array_equal(Dp2_m @ Bm, Bm @ Dp2_m)
    dp2_eq_mI = bool(np.array_equal(Dp2_m, -np.eye(8, dtype=np.int64)))
    dp2_eq_I = bool(np.array_equal(Dp2_m, np.eye(8, dtype=np.int64)))
    # If p=5, find order of Delta_5^2 and Delta_5^10:
    dp10_eq_mI = bool(np.array_equal(mat_pow(Dp_m, 10), -np.eye(8, dtype=np.int64))) if p_prime == 5 else False

    say(f"\n--- p = {p_prime} (a=W^{exp}, b=H^{exp}) ---")
    say(f"Orbits of <a_{p_prime}, b_{p_prime}> on 240 roots: count={len(orbs)}, size hist={dict(size_hist)}")
    say(f"  non-fixed orbits count={sum(1 for o in orbs if len(o)>1)}, sizes={[len(o) for o in orbs if len(o)>1]}")
    for s in orb_summaries[:8]:
        if s["size"] > 1:
            say(f"  orbit size={s['size']}: A={s['A_kinds']} | B={s['B_classes']}")
    say(f"Delta_{p_prime}: order={dp2_ord}, fixed={len(fixed_roots)}, moved={len(moved_roots)}; Delta^2: central={is_cent}, =I?{dp2_eq_I}, =-I?{dp2_eq_mI}, eigs(+1:{eig_p1},-1:{eig_m1}), (p=5: Delta^10=-I?{dp10_eq_mI})")
    say(f"Delta_{p_prime} on labels: A-kind->B-cls all={m_AB_all[0]}/240, moved={m_AB_mov[0]}/{len(moved_roots)} (pure A kinds on moved: {m_AB_mov[2]}); B-cls->A-kind moved={m_BA_mov[0]}/{len(moved_roots)}; T3_A->T3_B all={m_T3_all[0]}/240, moved={m_T3_mov[0]}/{len(moved_roots)}")
    orbit_report[p_prime] = {
        "n_orbits": len(orbs), "size_hist": dict(size_hist),
        "non_fixed_orbits": [o for o in orb_summaries if o["size"] > 1],
        "delta_order": dp2_ord, "delta_fixed": len(fixed_roots), "delta_moved": len(moved_roots),
        "delta2": {"central": bool(is_cent), "eq_I": dp2_eq_I, "eq_minus_I": dp2_eq_mI, "dim_p1": int(eig_p1), "dim_m1": int(eig_m1), "delta10_eq_minus_I": dp10_eq_mI},
        "label_transport": {
            "A_kind_to_B_cls_all": [m_AB_all[0], 240],
            "A_kind_to_B_cls_moved": [m_AB_mov[0], len(moved_roots), m_AB_mov[2]],
            "B_cls_to_A_kind_moved": [m_BA_mov[0], len(moved_roots), m_BA_mov[2]],
            "T3_A_to_T3_B_all": [m_T3_all[0], 240],
            "T3_A_to_T3_B_moved": [m_T3_mov[0], len(moved_roots)],
        },
        "A_to_B_moved_detail": m_AB_mov[3],
    }

# 2. Commutativity of Delta_2, Delta_3, Delta_5 and bridges in <Delta_2, Delta_3, Delta_5>
D2, D3, D5 = delta_mats[2], delta_mats[3], delta_mats[5]
comm_23 = bool(np.array_equal(D2 @ D3, D3 @ D2))
comm_25 = bool(np.array_equal(D2 @ D5, D5 @ D2))
comm_35 = bool(np.array_equal(D3 @ D5, D5 @ D3))
say(f"\n=== Commutativity & bridges ===")
say(f"[D2,D3]=1: {comm_23}, [D2,D5]=1: {comm_25}, [D3,D5]=1: {comm_35}")

# Ordered products of the 3 Deltas
import itertools
Wm_inv = inv_mat(Wm); Hm_inv = inv_mat(Hm)
prod3_results = []
for perm in itertools.permutations((2, 3, 5)):
    M = delta_mats[perm[0]] @ delta_mats[perm[1]] @ delta_mats[perm[2]]
    Mi = inv_mat(M)
    conj_W_to_H = bool(np.array_equal(M @ Wm @ Mi, Hm))
    conj_W_to_Hinv = bool(np.array_equal(M @ Wm @ Mi, Hm_inv))
    # Find order
    ord_m = 1; c = M.copy()
    while not np.array_equal(c, np.eye(8, dtype=np.int64)): c = M @ c; ord_m += 1
    prod3_results.append({"order_perm": list(perm), "elem_order": ord_m, "W_to_H": conj_W_to_H, "W_to_Hinv": conj_W_to_Hinv})
say("6 ordered products of (D2, D3, D5):", prod3_results)

# Verify Delta_5^3 = g W^24 and check all Delta_5^m (m=0..19) and words <= 8 in <D2, D3, D5^{+-1}>
D5_bridges = []
for m in range(20):
    M = mat_pow(D5, m); Mi = inv_mat(M)
    if np.array_equal(M @ Wm @ Mi, Hm):
        # Identify coset g W^k * sgn in g C(W)
        rel = Gim @ M # since M = g c => g^-1 M = c in C(W)
        hit_c = None
        for k in range(30):
            for sgn in (1, -1):
                if np.array_equal(rel, sgn * mat_pow(Wm, k)):
                    hit_c = (sgn, k); break
        D5_bridges.append({"m": m, "coset_c": list(hit_c)})
say("Delta_5^m bridges (Delta_5^m W Delta_5^-m == H):", D5_bridges)

# Check what Delta_5^3 does to labels vs Delta_5!
D53_p = perm_of(mat_pow(D5, 3))
d53_t3_match = sum(1 for i in range(240) if LA[i]["T3"] == LB[int(D53_p[i])]["T3"])
d53_t3_neg = sum(1 for i in range(240) if LA[i]["T3"] == -LB[int(D53_p[i])]["T3"])
say(f"Delta_5^3 transport of T3_A -> T3_B: exact match={d53_t3_match}/240, negated={d53_t3_neg}/240")

# 3. Exhaustive check of ALL 60 elements in {tau in W(E8): tau W tau^-1 = H} = g C(W) and W <-> H^-1
# Since C_W(E8)(W) = <W> x <-1> (order 60, proven in A5), every conjugator in W(E8) sending W -> H is g * sgn * W^k!
gcw_involutions = []
gcw_orders = collections.Counter()
for k in range(30):
    for sgn in (1, -1):
        tau = sgn * Gm @ mat_pow(Wm, k)
        assert np.array_equal(tau @ Wm @ inv_mat(tau), Hm)
        I8 = np.eye(8, dtype=np.int64)
        o = 1; c = tau.copy()
        while not np.array_equal(c, I8): c = tau @ c; o += 1
        gcw_orders[o] += 1
        if o == 2: gcw_involutions.append((sgn, k))
say(f"All 60 conjugators tau in W(E8) with tau W tau^-1 = H: element orders = {dict(gcw_orders)}, involutions = {gcw_involutions}")

# Find involutions exchanging W and H^-1 using BFS over simple reflections for W -> W^-1 conjugator u, then g*u*C(W)
# We already know from run 1861 there exist +-s with s W s = H^-1 and s^2 = I (4 mutually orthogonal reflections)!
# Find u with u W u^-1 = W^-1 directly by searching <W(E8)>? Fast: find a reflection/word mapping gamma -> ±gamma and b_W -> -b_W:
# Actually run1861 had u0 W u0^-1 = W^-1! Even faster: find ALL involutions in {tau : tau W tau^-1 = H^-1} using the cyclic shifts of the 9-reflection product for W!
from lib_batch9 import OUT_ORDER_8, refl8_simple, refl8_root, THETA8
S_E8 = [refl8_simple(k) for k in range(1, 9)] + [refl8_root(np.array(THETA8, dtype=np.int64))]
# Note: W = s_theta c_8 (9-reflection product? Check OUT_ORDER_8 + THETA!)
# Verify which 9-reflection order gives Wm:
I8 = np.eye(8, dtype=np.int64)
# Wait: W is reversed? Test in common: W_MAT = prod_rev(S_i)! Simply find u in BFS from g or run1863/run.py?
# Better: load exact Y0 / involutions or find u with u W u^-1 = W^-1 via random simple products or run1861 part1!
# Wait: let's check if W_revs = prod in reverse order! Try cyclic shifts of OUT_ORDER_8 + s_theta!
c_base = [refl8_simple(k) for k in OUT_ORDER_8] # wait check which reflection list makes W!
# Let's just use run1861/part1.py's found s directly or BFS W_m^-1 conjugate! Actually W^-1 = (s_9 .. s_1)^-1 = s_1 .. s_9, which IS conjugate to W by cyclic/reversed conjugation (all Coxeter/reflection products on a tree are conjugate to inverse!):
# Because E8 + theta? No, E8 affine is a tree EXCEPT wait: OUT_ORDER_8 is on nodes 1..8 (a TREE!) + s_gamma (W^15 = s_gamma)!Wait: in A5, W^15 = s_gamma, so W = s_gamma * ... Wait check c_8 * W:
c8m = I8.copy()
for k in OUT_ORDER_8: c8m = refl8_simple(k) @ c8m
# Try conjugating by subsets / words of length <= 4 in S_1..S_8 + s_theta? No, s in g*u*C(W) swaps W <-> H^-1 ONLY IF s W s = H^-1!
# Since s^2 = 1 and s W s = H^-1, let's solve s W = H^-1 s as an integer linear system M8 in M_8(Q) FIRST (in 0.05s!!)!
import sympy as sp
Wm_sp = sp.Matrix(Wm.tolist()); Hmi_sp = sp.Matrix(Hm_inv.tolist())
C8_sp = sp.Matrix(C8.tolist())
X = sp.Matrix(8, 8, lambda i, j: sp.Symbol(f"x_{i}_{j}"))
# Wait: s W = H^-1 s -> nullspace has dim = |Z| = ? Since W has distinct eigenvalues (all 8! Phi_30! Look: deg(Phi_30)=8 -> W is cyclic, ANY solution is s_0 * P(W)!!).
# WAIT! Check nullspace of (X W - H^-1 X = 0): it has dimension 8 (or 8 over Q), and s^T C8 s = C8 with s in W(E8) + s^2 = I!
eq_mat = []
vars_64 = [X[i, j] for i in range(8) for j in range(8)]
eqs = (X * Wm_sp - Hmi_sp * X)
A64 = sp.Matrix([[sp.diff(eqs[r, c], v) for v in vars_64] for r in range(8) for c in range(8)])
ns_whinv = A64.nullspace()
say(f"Linear space {{X in M_8(Q) : X W = H^-1 X}} has dim = {len(ns_whinv)}")
# Enumerate ALL elements of the 60-element coset if we find ONE u0 in W(E8) with X in W(E8):
# How to find ONE matrix s in {X} preserving the 240 roots? Just test vectors r_cand = u(e_0) in the 240 roots, since once X(e_0) = r_0 (240 choices!),Wait: e_0 is cyclic for Q[W]?!
# Even better: X in span(ns_whinv) mapping root R[0] -> R[k] gives 8 equations for 8 unknowns! Test ALL 240 choices of k in 0.2s!
B_ns = [sp.Matrix(v).reshape(8, 8) for v in ns_whinv]
M_map = None
for k_r in range(240):
    v_test = sp.Matrix(R[k_r].tolist())
    M_try = sp.Matrix.hstack(*[m * v_test for m in B_ns])
    if M_try.det() != 0:
        M_map = M_try
        break
assert M_map is not None
M_map_inv = M_map.inv()
whinv_coset = []
for ri in range(240):
    c_vec = M_map_inv * sp.Matrix(R[ri].tolist())
    if all(x.q == 1 for x in c_vec):
        cand = sum((int(c_vec[m]) * B_ns[m] for m in range(8)), sp.zeros(8, 8))
        cand_np = np.array(cand.tolist(), dtype=np.int64)
        if np.array_equal(cand_np.T @ C8 @ cand_np, C8):
            whinv_coset.append(cand_np)
say(f"Exact |{{tau in W(E8) : tau W tau^-1 = H^-1}}| = {len(whinv_coset)}")
whinv_invols = [M for M in whinv_coset if np.array_equal(M @ M, I8)]
say(f"Involutions among all {len(whinv_coset)} W <-> H^-1 conjugators: {len(whinv_invols)}")
for idx_inv, M_inv in enumerate(whinv_invols):
    neg_roots = [i for i in range(240) if np.array_equal(M_inv @ R[i], -R[i])]
    # Find 4 mutually orthogonal roots spanning the -1 eigenspace:
    eigs_m1 = round(sum(1 for v in np.linalg.eigvals(M_inv) if abs(v + 1) < 1e-6))
    say(f"  involution #{idx_inv}: dim(-1)={eigs_m1}, trace={int(np.trace(M_inv))}, roots negated={len(neg_roots)}")

RES = {
    "orbits_and_deltas": {str(k): v for k, v in orbit_report.items()},
    "commutativity": {"D2_D3": comm_23, "D2_D5": comm_25, "D3_D5": comm_35},
    "prod3": prod3_results,
    "Delta_5_bridges": D5_bridges,
    "Delta_5_3_T3_match": [d53_t3_match, d53_t3_neg],
    "W_to_H_all_60_orders": {str(k): v for k, v in gcw_orders.items()},
    "W_to_H_involutions": gcw_involutions,
    "W_to_Hinv_count": len(whinv_coset),
    "W_to_Hinv_involutions_count": len(whinv_invols),
}
(D / "results.json").write_text(json.dumps(RES, indent=2))
(D / "out.txt").write_text("\n".join(lines) + "\n")
say("Done.")
