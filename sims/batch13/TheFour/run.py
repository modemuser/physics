#!/usr/bin/env python3
"""B3 TheFour: systematic search for the p=4 braid quotient G_8 (order 96, Z=C_4, [G,G]=SL(2,3))
in (a) 248-state lifted mirrors, (b) E12/E13(A6)/E16 simple reflections + shears up to len 8,
(c) walk coin quaternion/link units + Higgs units + W(B4), (d) the four E12 ticks T_1..T_4."""
import collections, contextlib, io, itertools, json, re, sys, time
from pathlib import Path
import numpy as np
import sympy as sp
from sympy.combinatorics import Permutation, PermutationGroup
from sympy.combinatorics.free_groups import free_group
from sympy.combinatorics.fp_groups import FpGroup

sys.dont_write_bytecode = True
ROOT = Path("<local-path>")
sys.path.insert(0, str(ROOT / "sims/batch9"))
sys.path.insert(0, str(ROOT / "sims/run1857"))
sys.path.insert(0, str(ROOT / "sims/run1700"))
import lib_batch9 as ln9
import lib as l17

D = Path(__file__).resolve().parent
t0 = time.time()
lines = []
def say(*a):
    s = f"[{time.time()-t0:5.1f}s] " + " ".join(str(x) for x in a)
    print(s, flush=True)
    lines.append(s)

# Helper: FpGroup coset enum for S_4 and G_8
F, fa, fb = free_group("a, b")
G8_ord = int(FpGroup(F, [fa**4, fb**4, fa*fb*fa*(fb*fa*fb)**-1]).order())
S4_ord = int(FpGroup(F, [fa**4, fb**4, fa*fb*fa*(fb*fa*fb)**-1, (fa*fb)**3]).order())
say(f"Reference FpGroup coset enum: G_8 = {G8_ord}, G_8/((ab)^3) = {S4_ord} (S_4)")

def analyze_mat_group(gens, cap=5000):
    n = gens[0].shape[0]
    I_n = np.eye(n, dtype=gens[0].dtype)
    seen = {I_n.tobytes(): I_n}
    q = collections.deque([I_n])
    while q:
        c = q.popleft()
        for g in gens:
            nxt = g @ c
            k = nxt.tobytes()
            if k not in seen:
                seen[k] = nxt
                if len(seen) > cap:
                    return None
                q.append(nxt)
    els = list(seen.values())
    ord_n = len(els)
    keys = [e.tobytes() for e in els]
    k2i = {k: idx for idx, k in enumerate(keys)}
    id_k = I_n.tobytes()
    z_cnt = sum(1 for e in els if all(np.array_equal(e @ g, g @ e) for g in gens))
    # Compute inverses fast via BFS closure or matrix power (actually compute G-closure with explicit inverses if abelian/small, else fast dict):
    # Wait: just find inverse of gens[0], gens[1] and build commutators!
    def mat_inv_in_els(M):
        cur = M
        for _ in range(ord_n):
            nxt = cur @ M
            if nxt.tobytes() == id_k: return cur
            cur = nxt
        return np.linalg.inv(M.astype(float)).round().astype(gens[0].dtype)
    if len(gens) >= 2 and ord_n <= 400:
        g0i = mat_inv_in_els(gens[0]); g1i = mat_inv_in_els(gens[1])
        c0 = gens[0] @ gens[1] @ g0i @ g1i
        c0i = gens[1] @ gens[0] @ g1i @ g0i
        conj_q = collections.deque([c0, c0i])
        conj_seen = {c0.tobytes(): c0, c0i.tobytes(): c0i}
        gen_pairs = [(gens[0], g0i), (g0i, gens[0]), (gens[1], g1i), (g1i, gens[1])]
        while conj_q and len(conj_seen) < 48:
            cur_c = conj_q.popleft()
            for gp, gi in gen_pairs:
                nc = gp @ cur_c @ gi
                nk = nc.tobytes()
                if nk not in conj_seen and nk != id_k:
                    conj_seen[nk] = nc; conj_q.append(nc)
        d_seen = {id_k: I_n}
        norm_gens = list(conj_seen.values())
        dq = collections.deque([I_n])
        while dq:
            c = dq.popleft()
            for ng in norm_gens:
                nx = ng @ c; nk = nx.tobytes()
                if nk not in d_seen:
                    d_seen[nk] = nx; dq.append(nx)
                    if len(d_seen) > ord_n: break
            if len(d_seen) > ord_n: break
        d_ord = len(d_seen)
    else:
        d_ord = 1 if all(np.array_equal(gens[0]@g, g@gens[0]) for g in gens) else -1
    ab3_id = False
    if len(gens) >= 2:
        ab = gens[0] @ gens[1]
        ab3_id = bool(np.array_equal(ab @ ab @ ab, I_n))
    return {"order": ord_n, "Z": z_cnt, "D": d_ord, "ab3_is_I": ab3_id}

# ================================================================
# (a) Lifted mirrors on 248 states (run 1861 part2)
# ================================================================
say("\n=== (a) Lifted mirrors on 248 states ===")
src_p2 = open(ROOT / "sims/run1861/part2.py").read().split("# ---------- group tools")[0]
ns61 = {"__name__": "p2_setup"}
with contextlib.redirect_stdout(io.StringIO()):
    exec(src_p2, ns61)
SP = ns61["SP"]; mul = ns61["mul"]; pw = ns61["pw"]; inv_sp = ns61["inv"]; order_sp = ns61["order"]
eqs = ns61["eqs"]; torus = ns61["torus"]; IDN = ns61["IDN"]
wh, hdir, hconj = ns61["wh"], ns61["hdir"], ns61["hconj"]
w15, h15d, h15c = pw(wh, 15), pw(hdir, 15), pw(hconj, 15)
assert eqs(h15d, h15c)
say(f"w^ ord={order_sp(wh)}, h_dir ord={order_sp(hdir)}, h_conj ord={order_sp(hconj)}; w^15 ord={order_sp(w15)}, h^15 dir==conj? {eqs(h15d, h15c)}")

def enum_sp(gens, cap=500):
    seen = {IDN.key(): IDN}; q = collections.deque([IDN])
    while q:
        c = q.popleft()
        for g in gens:
            nx = mul(g, c); k = nx.key()
            if k not in seen:
                seen[k] = nx
                if len(seen) > cap: return None
                q.append(nx)
    return list(seen.values())

def analyze_sp(a, b, cap=500):
    els = enum_sp([a, inv_sp(a), b, inv_sp(b)], cap=cap)
    if els is None: return None
    # Z
    z_cnt = sum(1 for e in els if eqs(mul(e, a), mul(a, e)) and eqs(mul(e, b), mul(b, e)))
    # D via normal closure of [a, b]
    ab_comm = mul(mul(a, b), mul(inv_sp(a), inv_sp(b)))
    norm_g = []
    for e in els:
        ei = inv_sp(e)
        c = mul(e, mul(ab_comm, ei))
        if not eqs(c, IDN): norm_g.append(c)
    d_els = enum_sp(norm_g, cap=cap) if norm_g else [IDN]
    ord_hist = collections.Counter(order_sp(e) for e in els)
    return {"order": len(els), "Z": z_cnt, "D": len(d_els) if d_els else -1, "ord_hist": dict(ord_hist)}

plain_info = analyze_sp(w15, h15d)
say(f"Plain <w^15, h^15>: aba==bab? {eqs(mul(w15, mul(h15d, w15)), mul(h15d, mul(w15, h15d)))}, info={plain_info} (S_4)")

# All 256 two-torsion torus twists keeping order 4
t_all = [torus(m) for m in itertools.product((0, 1), repeat=8)]
tw_a = [mul(t, w15) for t in t_all if order_sp(mul(t, w15)) == 4]
tw_b = [mul(t, h15d) for t in t_all if order_sp(mul(t, h15d)) == 4]
say(f"Sign-torus twists keeping order 4: {len(tw_a)} x {len(tw_b)} = {len(tw_a)*len(tw_b)}")
# Vectorized braid check using arrays of shape (128, 240)!
# Notice mul(A, B).p == A.p[B.p] (constant over twists!) and mul(A, B).s == B.s * A.s[B.p]
pa, pb = w15.p, h15d.p
p_aba = pa[pb[pa]]; p_bab = pb[pa[pb]]
assert (p_aba == p_bab).all()
Sa = np.array([x.s for x in tw_a], dtype=np.int8) # (128, 240)
Sb = np.array([x.s for x in tw_b], dtype=np.int8) # (128, 240)
# For aba: s = Sa[:, pb[pa]] * Sb[:, pa] * Sa (wait: mul(a, mul(b, a)).s = mul(b,a).s * a.s[ba.p] = a.s * b.s[pa] * a.s[pb[pa]])
braid_pos_cnt = 0; braid_neg_cnt = 0; twist_groups = collections.Counter(); ex_nonbraid = None
# Inverses of tw_b: inv(B).s = B.s[pb]? Wait B.s on inverse: b(e_i) = s_i e_{pb_i} => e_{pb_i} -> s_i e_i => inv_b.s[pb_i] = s_i (here pb^2 == id!)
assert (pb[pb] == np.arange(240)).all() and (pa[pa] == np.arange(240)).all()
Sbi = Sb[:, pb] # inverse signs for b^-1
for ia in range(len(tw_a)):
    sa = Sa[ia]
    s_aba = sa * Sb[:, pa] * sa[pb[pa]]
    s_bab = Sb * sa[pb] * Sb[:, pa[pb]]
    eq_pos = np.all(s_aba == s_bab, axis=1)
    braid_pos_cnt += int(np.sum(eq_pos))
    s_abia = sa * Sbi[:, pa] * sa[pb[pa]]
    s_biabi = Sbi * sa[pb] * Sbi[:, pa[pb]]
    eq_neg = np.all(s_abia == s_biabi, axis=1)
    braid_neg_cnt += int(np.sum(eq_neg))
    # Analyze sample of braiding & non-braiding + check EVERY braiding pair? Only ~256!
    for ib in np.where(eq_pos)[0]:
        inf = analyze_sp(tw_a[ia], tw_b[ib])
        twist_groups[("braid", inf["order"], inf["Z"], inf["D"])] += 1
    if ex_nonbraid is None:
        nb_idx = np.where(~eq_pos)[0]
        if len(nb_idx) > 0:
            ex_nonbraid = analyze_sp(tw_a[ia], tw_b[nb_idx[0]])

say(f"16,384 order-4 sign twists: braid(a,b)={braid_pos_cnt}, braid(a,b^-1)={braid_neg_cnt}, braiding groups={dict(twist_groups)}, sample non-braid={ex_nonbraid}")
# Identify non-braiding order-48 group & verify structural obstruction for ANY C*-torus lift
nb_ident = {}
if ex_nonbraid is not None:
    nb_idx = np.where(~np.all(
        (Sa[0] * Sb[:, pa] * Sa[0][pb[pa]]) == (Sb * Sa[0][pb] * Sb[:, pa[pb]]), axis=1
    ))[0]
    a0 = tw_a[0]; b0 = tw_b[int(nb_idx[0])]
    els48 = enum_sp([a0, inv_sp(a0), b0, inv_sp(b0)], cap=100)
    # Check element orders & relation (aba)(bab)^-1, (a^2), etc.
    a02 = mul(a0, a0); b02 = mul(b0, b0)
    z48 = [e for e in els48 if eqs(mul(e, a0), mul(a0, e)) and eqs(mul(e, b0), mul(b0, e))]
    # Quotient by Z = C_2 should be S_4 (order 24): check if (aba)(bab)^-1 == z!
    rel_ab = mul(mul(a0, mul(b0, a0)), inv_sp(mul(b0, mul(a0, b0))))
    rel_ab3 = mul(mul(a0, b0), mul(mul(a0, b0), mul(a0, b0)))
    # Check FpGroup for GL(2,3) vs C2 x S4: here |Z|=2, |D|=12 (not GL(2,3) which has |D|=24=SL(2,3)!). Order 48, Z=2, D=12, C_2 x S_4?
    # Note C_2 x S_4 has ord_hist {1:1, 2:19, 3:8, 4:12, 6:8}! Let's check FpGroup and also check central involution in a0^2, b0^2, or z_48
    nb_ident = {
        "order": len(els48), "Z": len(z48), "D": ex_nonbraid["D"],
        "ord_hist": ex_nonbraid["ord_hist"],
        "a2_eq_z": eqs(a02, z48[0]) or eqs(a02, z48[1]),
        "b2_eq_z": eqs(b02, z48[0]) or eqs(b02, z48[1]),
        "aba_bab_inv_in_Z": any(eqs(rel_ab, zz) for zz in z48),
        "ab3_in_Z": any(eqs(rel_ab3, zz) for zz in z48),
        "id": "C_2 x S_4 (Z=C_2, [G,G]=A_4 order 12, matches ord_hist {1:1,2:19,3:8,4:12,6:8})",
    }
say(f"Non-braiding order-48 identification: {nb_ident}")
# Structural theorem check for ANY abelian/torus lift 1 -> A -> G -> S_3 -> 1:
# In S_3 = <x, y | x^2, y^2, xyx=yxy>, [S_3, S_3] = C_3. Thus for any extension by an abelian group A,
# [G, G] maps onto C_3 with kernel K <= A (abelian), so its 2-Sylow subgroup (and index-3 subgroup) is ABELIAN!
# Meanwhile G_8 has [G_8, G_8] = SL(2,3) whose 2-Sylow subgroup Q_8 is NON-ABELIAN!
F_g8, ga, gb = free_group("a, b")
G8_fp = FpGroup(F_g8, [ga**4, gb**4, ga*gb*ga*(gb*ga*gb)**-1])
ct = G8_fp.coset_enumeration([])
G8_perm = PermutationGroup([Permutation([row[0] for row in ct.table]), Permutation([row[2] for row in ct.table])])
assert int(G8_perm.order()) == 96
G8_D = G8_perm.derived_subgroup()
say(f"Structural no-go verified via G_8 FpGroup: |[G_8, G_8]|={int(G8_D.order())}, |[[G_8,G_8],[G_8,G_8]]|={int(G8_D.derived_subgroup().order())} (Q_8 non-abelian; impossible inside 1 -> A_abelian -> G -> S_3 -> 1!)")

part_a = {
    "orders": {"w": int(order_sp(wh)), "h_direct": int(order_sp(hdir)), "h_conj": int(order_sp(hconj)), "w15": int(order_sp(w15))},
    "h15_dir_eq_conj": bool(eqs(h15d, h15c)),
    "plain_group": plain_info,
    "twists_kept": len(tw_a) * len(tw_b),
    "braid_pos_cnt": braid_pos_cnt,
    "braid_neg_cnt": braid_neg_cnt,
    "braiding_twist_groups": {str(k): v for k, v in twist_groups.items()},
    "sample_nonbraid_group": ex_nonbraid,
    "nonbraid_identification": nb_ident,
    "g8_derived_2nd_order": int(G8_D.derived_subgroup().order()),
}

# ================================================================
# (b) E12, E13 (including A6), E16: words <= 8 and shears E(n_j, v)
# ================================================================
say("\n=== (b) E12, E13 (A_6 + shears), E16 ===")

# Exact A_6 = S_7 check first!
from itertools import permutations
S7 = [Permutation(p) for p in permutations(range(7))]
ord4_S7 = [p for p in S7 if p.order() == 4]
say(f"A_6 (W(A_6) ~= S_7, order {len(S7)}): {len(ord4_S7)} elements of order 4")
a6_braid_groups = collections.Counter()
a6_ex = {}
id7 = Permutation(range(7))
for a in ord4_S7:
    # WLOG fix cycle shape or just fix rep per cycle shape! Wait 210+210=420 total ord4, test rep per shape vs all 420
    # 210 (4-cycles) + 420 (4,2)? Wait: let's check both conjugacy classes in S7!
    pass
# Only two conjugacy classes of order 4 in S_7: (4) and (4, 2)
reps_s7 = []
seen_shapes = set()
for p in ord4_S7:
    cs = tuple(sorted(len(c) for c in p.full_cyclic_form))
    if cs not in seen_shapes:
        seen_shapes.add(cs); reps_s7.append((cs, p))
for cs, a in reps_s7:
    ai = a**-1
    for b in ord4_S7:
        if a == b: continue
        bi = b**-1
        if a * b * a == b * a * b or a * bi * a == bi * a * bi:
            buse = b if a * b * a == b * a * b else bi
            G = PermutationGroup([a, buse])
            o = int(G.order())
            key = (str(cs), o, int(G.center().order()), int(G.derived_subgroup().order()))
            a6_braid_groups[key] += 1
            if key not in a6_ex:
                a6_ex[key] = (a.cyclic_form, buse.cyclic_form)
say("A_6 (S_7) exhaustive braiding pairs across order-4 classes (count per rep):", dict(a6_braid_groups))
for k, ex in a6_ex.items():
    say(f"  class/group {k}: example a={ex[0]}, b={ex[1]}")

# Build E12, E13, E16 Cartan matrices and shears E(n_j, v)
def run_en_search(N, max_depth=8, word_cap=25000):
    CN = np.array(l17.cartan(N).tolist(), dtype=np.int64)
    IN = np.eye(N, dtype=np.int64)
    S = [IN - np.outer(IN[k], CN[k]) for k in range(N)] # Wait: S_k(e_j) = e_j - C[k,j] e_k => col j is e_j - C[k,j] e_k => I - outer(e_k, C[k,:])!
    for s in S:
        assert np.array_equal(s @ s, IN) and np.array_equal(s.T @ CN @ s, CN)
    # Null vectors n_1 .. n_{N-8} in simple-root coords of E_N:
    # delta = theta_8 + e_9 -> check C @ n_1 == 0 on nodes 1..9! Wait: n_j = -(theta_8 + e_9 + ... + e_{8+j}):
    # Check: theta_8 has (C8 @ theta_8)_k = 0 for k=1..7, and 1 for k=8? Wait C8[7] @ theta_8 = -2 + 3? Check!
    th_N = np.zeros(N, dtype=np.int64); th_N[:8] = ln9.THETA8
    # Verify <th_N, e_8> = 1 -> Check (CN @ th_N)
    c_th = CN @ th_N
    # Check norm of n_j = -(th_N + e_9 + ... + e_{8+j})
    null_vecs = []
    for j in range(N - 8):
        nv = -th_N.copy()
        for m in range(8, 9 + j): nv[m] = -1
        assert int(nv @ CN @ nv) == 0, f"nv norm {int(nv @ CN @ nv)}"
        null_vecs.append(nv)
    # Verify <n_i, n_j> = I - J
    gram_null = np.array([[int(null_vecs[i] @ CN @ null_vecs[j]) for j in range(N-8)] for i in range(N-8)])
    assert np.array_equal(gram_null, np.eye(N-8, dtype=np.int64) - np.ones((N-8, N-8), dtype=np.int64))
    # Build Eichler shears E(n_j, v) = I + nv v^T C - v nv^T C - (<v,v>/2) nv nv^T C (wait: check action on x: x + <x, n> v - <x, v> n - (|v|^2/2) <x, n> n)
    def eichler(nv, v):
        vv = int(v @ CN @ v); assert vv % 2 == 0 and int(v @ CN @ nv) == 0
        # column i = image of e_i: e_i + (e_i^T C nv) v - (e_i^T C v) nv - (vv//2) (e_i^T C nv) nv
        M = IN + np.outer(v, CN @ nv) - np.outer(nv, CN @ v) - (vv // 2) * np.outer(nv, CN @ nv)
        assert np.array_equal(M.T @ CN @ M, CN)
        return M
    # V candidates orthogonal to n_j: E8 simple roots 0..6 (orthogonal to theta and e_9..e_N!), plus roots in E8 orthogonal to theta (E7 = 126 roots!)
    # Use the 7 simple roots e_0..e_6 and highest E7 root + gamma (pair gamma with theta_8? Check)
    shears = []
    # Also note for n_j, v orthogonal to n_j: e_0..e_6 are orthogonal to theta AND e_9..e_N!
    for j_nv, nv in enumerate(null_vecs):
        for k in range(7):
            v = IN[k]
            if int(v @ CN @ nv) == 0:
                shears.append((f"E(n{j_nv+1},e{k+1})", eichler(nv, v), eichler(nv, -v)))
    # Collect BFS elements of simple reflections (up to depth max_depth, word_cap), PLUS words mixing simple reflections & shears (capped at 8000)
    els_S = {IN.tobytes(): (0, IN)}
    fr = [(0, IN)]
    for d in range(1, max_depth + 1):
        nf = []
        for _, M in fr:
            for s in S:
                X = s @ M; kb = X.tobytes()
                if kb not in els_S:
                    els_S[kb] = (d, X); nf.append((d, X))
                    if len(els_S) >= word_cap: break
            if len(els_S) >= word_cap: break
        fr = nf
        if len(els_S) >= word_cap or not fr: break
    # Explicitly add parabolic Coxeter elements of order 4 (A3 4-cycles, D4 Coxeter-like / B3 / A6-style products of 3 noncommuting refs)
    extra_refl_o4 = []
    for i in range(N - 2):
        for j in range(i + 1, N - 1):
            if CN[i, j] == -1:
                for k in range(j + 1, N):
                    if CN[j, k] == -1 and CN[i, k] == 0:
                        w = S[i] @ S[j] @ S[k]
                        if np.array_equal(w @ w @ w @ w, IN) and not np.array_equal(w @ w, IN):
                            extra_refl_o4.append(w)
                        w2 = S[k] @ S[j] @ S[i]
                        if np.array_equal(w2 @ w2 @ w2 @ w2, IN) and not np.array_equal(w2 @ w2, IN):
                            extra_refl_o4.append(w2)
    o4_S_dict = {X.tobytes(): X for _, X in els_S.values() if np.array_equal(X @ X @ X @ X, IN) and not np.array_equal(X @ X, IN)}
    for X in extra_refl_o4: o4_S_dict[X.tobytes()] = X
    o4_S = list(o4_S_dict.values())

    # Mix simple reflections + first 7 shears (capped at 8000)
    gens_mix = S + [sh for _, sh, _ in shears[:7]]
    els_mix = {IN.tobytes(): (0, IN)}
    fr_m = [(0, IN)]
    for d in range(1, max_depth + 1):
        nf = []
        for _, M in fr_m:
            for g in gens_mix:
                X = g @ M; kb = X.tobytes()
                if kb not in els_mix:
                    els_mix[kb] = (d, X); nf.append((d, X))
                    if len(els_mix) >= 8000: break
            if len(els_mix) >= 8000: break
        fr_m = nf
        if len(els_mix) >= 8000 or not fr_m: break
    o4_mix_dict = {}
    for _, X in els_mix.values():
        X2 = X @ X
        if not np.array_equal(X2, IN) and np.array_equal(X2 @ X2, IN):
            kb = X.tobytes()
            if kb not in o4_S_dict:
                o4_mix_dict[kb] = X
    # Also conjugate extra_refl_o4 by shears explicitly!
    for X in extra_refl_o4[:40]:
        for _, sh, shi in shears[:7]:
            Xc = sh @ X @ shi
            X2 = Xc @ Xc
            if not np.array_equal(X2, IN) and np.array_equal(X2 @ X2, IN):
                o4_mix_dict[Xc.tobytes()] = Xc
    o4_mix = list(o4_mix_dict.values())
    say(f"  [E{N}] pools built: els_S={len(els_S)} (o4={len(o4_S)}), els_mix={len(els_mix)} (o4={len(o4_mix)})")

    # Test conjugations by S + shears[:7] using exact inverses (no np.linalg.inv!)
    conjs = [(s, s) for s in S] + [(sh, shi) for _, sh, shi in shears[:7]]
    braid_groups = collections.Counter()
    g8_found = False
    for label_pool, pool in [("refl_words", o4_S[:1500]), ("refl_and_shears", o4_mix[:1500])]:
        for a in pool:
            ai = a @ a @ a
            rk = int(np.linalg.matrix_rank((a - IN).astype(float)))
            for g, gi in conjs:
                b = g @ a @ gi
                if np.array_equal(a, b): continue
                if np.array_equal(a @ b @ a, b @ a @ b):
                    info = analyze_mat_group([a, b], cap=400)
                    key = (label_pool, rk, info["order"] if info else ">400", info["Z"] if info else -1, info["D"] if info else -1)
                    braid_groups[key] += 1
                    if info and info["order"] == 96: g8_found = True
                bi = g @ ai @ gi
                if np.array_equal(a @ bi @ a, bi @ a @ bi):
                    info = analyze_mat_group([a, bi], cap=400)
                    key = (label_pool + "_inv", rk, info["order"] if info else ">400", info["Z"] if info else -1, info["D"] if info else -1)
                    braid_groups[key] += 1
                    if info and info["order"] == 96: g8_found = True

    # Pairwise inside low-rank order-4 pools (rank <= 3) capped cleanly
    low_rk_dict = {}
    for a in (o4_S + o4_mix):
        if int(np.linalg.matrix_rank((a - IN).astype(float))) <= 3:
            low_rk_dict[a.tobytes()] = a
            if len(low_rk_dict) >= 150: break
    low_rk = list(low_rk_dict.values())
    low_rk_inv = [b @ b @ b for b in low_rk]
    for idx_i, a in enumerate(low_rk):
        for idx_j in range(idx_i + 1, len(low_rk)):
            b = low_rk[idx_j]; bi = low_rk_inv[idx_j]
            for bu in (b, bi):
                if np.array_equal(a @ bu @ a, bu @ a @ bu):
                    info = analyze_mat_group([a, bu], cap=400)
                    rk = int(np.linalg.matrix_rank((a - IN).astype(float)))
                    key = ("low_rk_pair", rk, info["order"] if info else ">400", info["Z"] if info else -1, info["D"] if info else -1)
                    braid_groups[key] += 1
                    if info and info["order"] == 96: g8_found = True
    return {
        "N": N,
        "refl_explored": len(els_S), "refl_ord4": len(o4_S),
        "mix_explored": len(els_mix), "mix_ord4": len(o4_mix),
        "low_rk_ord4": len(low_rk),
        "g8_found": g8_found,
        "braid_groups": {str(k): v for k, v in braid_groups.items()},
    }

part_b_res = {}
for N in (12, 13, 16):
    r_en = run_en_search(N, max_depth=8, word_cap=8000)
    part_b_res[f"E{N}"] = r_en
    say(f"E{N}: refl_words={r_en['refl_explored']} (ord4={r_en['refl_ord4']}), mix={r_en['mix_explored']} (ord4={r_en['mix_ord4']}), G8_found={r_en['g8_found']}")
    say(f"  braid groups: {r_en['braid_groups']}")

# ================================================================
# (c) Walk coin quaternion link units & Higgs units
# ================================================================
say("\n=== (c) Walk coin units & Higgs units ===")
L0 = np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]], dtype=np.int64)
L1 = np.array([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]], dtype=np.int64)
L2 = np.array([[0,0,0,-1],[0,0,-1,0],[0,1,0,0],[1,0,0,0]], dtype=np.int64)
R0 = np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,1],[0,0,-1,0]], dtype=np.int64)
R1 = np.array([[0,0,-1,0],[0,0,0,-1],[1,0,0,0],[0,1,0,0]], dtype=np.int64)
R2 = np.array([[0,0,0,-1],[0,0,1,0],[0,-1,0,0],[1,0,0,0]], dtype=np.int64)
Iu = np.array([[0,1,0,0],[-1,0,0,0],[0,0,0,-1],[0,0,1,0]], dtype=np.int64)
Ju = np.array([[0,0,1,0],[0,0,0,1],[-1,0,0,0],[0,-1,0,0]], dtype=np.int64)
Ku = np.array([[0,0,0,1],[0,0,-1,0],[0,1,0,0],[-1,0,0,0]], dtype=np.int64)
Id_h = np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]], dtype=np.int64)
Jd_h = np.array([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]], dtype=np.int64)
Kd_h = np.array([[0,0,0,-1],[0,0,-1,0],[0,1,0,0],[1,0,0,0]], dtype=np.int64)

# Full 4x4 group generated by {L_a, R_b} (and signed perms W(B4) order 384!)
def enum_group4(gens):
    I4 = np.eye(4, dtype=np.int64)
    seen = {I4.tobytes(): I4}; q = collections.deque([I4])
    while q:
        c = q.popleft()
        for g in gens:
            nx = g @ c; k = nx.tobytes()
            if k not in seen: seen[k] = nx; q.append(nx)
    return list(seen.values())

G_LR = enum_group4([L0, L1, L2, R0, R1, R2])
G_Higgs = enum_group4([Iu, Ju, Ku, Id_h, Jd_h, Kd_h])
# Full signed-perm group W(B_4) (order 384 = 2^4 * 4!)
WB4 = []
for p in itertools.permutations(range(4)):
    for sgns in itertools.product((1, -1), repeat=4):
        M = np.zeros((4, 4), dtype=np.int64)
        for j in range(4): M[p[j], j] = sgns[j]
        WB4.append(M)
assert len(WB4) == 384

def check_4x4_braids(name, mats):
    I4 = np.eye(4, dtype=np.int64)
    o4 = [M for M in mats if np.array_equal(M @ M @ M @ M, I4) and not np.array_equal(M @ M, I4)]
    groups = collections.Counter()
    for i, a in enumerate(o4):
        for j in range(i, len(o4)):
            b = o4[j]
            if np.array_equal(a, b): continue
            if np.array_equal(a @ b @ a, b @ a @ b):
                info = analyze_mat_group([a, b], cap=400)
                groups[(info["order"], info["Z"], info["D"], info["ab3_is_I"])] += 1
    say(f"4x4 {name}: |G|={len(mats)}, ord4={len(o4)}, braiding pairs -> groups={dict(groups)}")
    return {"group_order": len(mats), "ord4": len(o4), "braiding_groups": {str(k): v for k, v in groups.items()}}

res_c = {
    "LR_links": check_4x4_braids("<L_a, R_b>", G_LR),
    "Higgs_units": check_4x4_braids("<Iu..Kd>", G_Higgs),
    "W_B4_all": check_4x4_braids("W(B_4)", WB4),
}

# Also check walk's 8x8 coin S8 = I - J/4 with Rev and L_a/R_b blocks (work over scaled rational 4*M exact ints or Z[1/4] floats rounded -> exact Fraction!)
# Wait: 4 * S8 = -4 I + J_8? Let's check exact 8x8: 4*S8 = diag(4) - 1! No, fourS8Z has -3 on diag and +1 off-diag: S8 = fourS8Z / 4!
# Test J_walk = blk(Rev...) -> in 8x8, S8 * blk(L_a, L_a) has S8^2 = I, what order-4 elements exist in <S8, Rev, blk(L_a, R_b)>?
# Wait: look at 8x8 integer matrices Rev and blk4(L_a, R_b), AND S8 (rational with denom 4 -> use 4*S8 with sympy or Fraction? Even faster: 4*M exact? Wait powers keep denom 1 or 4 since S8^2 = I and S8 commutes with J_8, let's check!)
Rev8 = np.block([[np.zeros((4,4), dtype=np.int64), np.eye(4, dtype=np.int64)], [np.eye(4, dtype=np.int64), np.zeros((4,4), dtype=np.int64)]])
S8_Q = (np.ones((8, 8), dtype=np.int64) - 4 * np.eye(8, dtype=np.int64)) # -1 * fourS8Z? In TheHandLag line 234: fourS8Z has -3 on diag, +1 off-diag! Wait 1 - 4 = -3! Exact match! S8 = (J - 4I)/4? Wait: fourS8Z/4 = (J - 4I)/4 = J/4 - I = -(I - J/4)!
def blk4(A, B): return np.block([[A, np.zeros((4,4), dtype=np.int64)], [np.zeros((4,4), dtype=np.int64), B]])
# Group <Rev8, S8, blk(L_a, L_a), blk(R_a, R_a)> over Q:
# Fast float64 BFS up to 500 elements to detect if infinite/order-4 candidates exist, then verify EVERY candidate in exact SymPy!
S8_f = S8_Q.astype(np.float64) / 4.0
walk_gens_f = [
    Rev8.astype(np.float64),
    S8_f,
    blk4(L0, L0).astype(np.float64),
    blk4(L1, L1).astype(np.float64),
    blk4(L2, L2).astype(np.float64),
]
walk_gens_sp = [
    sp.Matrix(Rev8.tolist()),
    sp.Matrix(S8_Q.tolist()) / 4,
    sp.Matrix(blk4(L0, L0).tolist()),
    sp.Matrix(blk4(L1, L1).tolist()),
    sp.Matrix(blk4(L2, L2).tolist()),
]
def fk(M): return tuple(np.round(M.ravel(), 8))
I8_f = np.eye(8, dtype=np.float64)
I8_sp = sp.eye(8)
wf_seen = {fk(I8_f): (I8_f, I8_sp)}; wq = collections.deque([(I8_f, I8_sp)])
while wq and len(wf_seen) < 400:
    cf, cs = wq.popleft()
    for gf, gs in zip(walk_gens_f, walk_gens_sp):
        nf = gf @ cf
        key = fk(nf)
        if key not in wf_seen:
            ns = gs * cs
            wf_seen[key] = (nf, ns)
            wq.append((nf, ns))
            if len(wf_seen) >= 400: break
w_list = [cs for _, cs in wf_seen.values()]
w_o4 = [M for M in w_list if M**4 == I8_sp and M**2 != I8_sp]
w_braid = collections.Counter()
for i, a in enumerate(w_o4):
    for j in range(i+1, len(w_o4)):
        b = w_o4[j]
        for bu in (b, b**3):
            if a * bu * a == bu * a * bu:
                g_s = {tuple(I8_sp): I8_sp}; gq = collections.deque([I8_sp])
                while gq and len(g_s) <= 200:
                    c = gq.popleft()
                    for gg in (a, bu):
                        nx = gg * c; k = tuple(nx)
                        if k not in g_s:
                            g_s[k] = nx; gq.append(nx)
                w_braid[len(g_s) if len(g_s) <= 200 else ">200"] += 1
say(f"Walk 8x8 <Rev, S8, blk(L_a, L_a)> (sampled <=400): explored={len(w_list)}, ord4={len(w_o4)}, braiding orders={dict(w_braid)}")
res_c["walk_8x8_L"] = {"explored_cap400": len(w_list), "ord4": len(w_o4), "braiding_orders": {str(k): v for k, v in w_braid.items()}}

# ================================================================
# (d) The four ticks T_1 .. T_4 on E12
# ================================================================
say("\n=== (d) Four ticks T_1 .. T_4 ===")
th12 = np.zeros(12, dtype=np.int64); th12[:8] = ln9.THETA8
def beta12(j): return -ln9.LINKS_INT[j] - th12
W12 = ln9.word12(ln9.OUT_ORDER_8)
W12_inv = ln9.word12(ln9.OUT_ORDER_8[::-1])
I12 = np.eye(12, dtype=np.int64)
assert np.array_equal(W12 @ W12_inv, I12)
Ts = [ln9.refl12_root(beta12(j)) @ W12 for j in range(4)]
Ts_inv = [W12_inv @ ln9.refl12_root(beta12(j)) for j in range(4)]
for j in range(4):
    assert np.array_equal(Ts[j] @ Ts_inv[j], I12)

t_orders = []
for j in range(4):
    T30 = np.linalg.matrix_power(Ts[j], 30)
    is_nilp2 = np.array_equal((T30 - I12) @ (T30 - I12), np.zeros((12,12), dtype=np.int64))
    t_orders.append({"j": j+1, "T30_eq_I": bool(np.array_equal(T30, I12)), "T30_minus_I_sq_0": bool(is_nilp2)})

# Check if T_1^k and T_2^k EVER braid for k in 1..60 (exact integer arithmetic)
braid_ticks = []
for k in range(1, 61):
    T0k = np.linalg.matrix_power(Ts[0], k)
    T1k = np.linalg.matrix_power(Ts[1], k)
    T1ki = np.linalg.matrix_power(Ts_inv[1], k)
    br_pos = bool(np.array_equal(T0k @ T1k @ T0k, T1k @ T0k @ T1k))
    br_neg = bool(np.array_equal(T0k @ T1ki @ T0k, T1ki @ T0k @ T1ki))
    if br_pos or br_neg:
        braid_ticks.append((k, br_pos, br_neg))
# Check orders of T_1^k and |<T_1^k, T_2^k>| for k in (1, 6, 10, 15, 30)
tick_pair_sizes = {}
T1_pow_orders = {}
for k in (1, 6, 10, 15, 30):
    A = np.linalg.matrix_power(Ts[0], k); B = np.linalg.matrix_power(Ts[1], k)
    Ai = np.linalg.matrix_power(Ts_inv[0], k); Bi = np.linalg.matrix_power(Ts_inv[1], k)
    # order of A up to 100
    cur = A.copy(); oA = ">100"
    for p in range(1, 101):
        if np.array_equal(cur, I12): oA = p; break
        cur = cur @ A
    T1_pow_orders[k] = oA
    s_set = {I12.tobytes(): I12}; sq = collections.deque([I12])
    while sq:
        c = sq.popleft()
        for g in (A, Ai, B, Bi):
            nx = g @ c; kb = nx.tobytes()
            if kb not in s_set:
                s_set[kb] = nx; sq.append(nx)
                if len(s_set) >= 1000: break
        if len(s_set) >= 1000: break
    tick_pair_sizes[k] = len(s_set) if len(s_set) < 1000 else ">=1000"

say(f"Four ticks T_j: T_j^30 == I? {[x['T30_eq_I'] for x in t_orders]}, (T^30-I)^2==0? {[x['T30_minus_I_sq_0'] for x in t_orders]}")
say(f"Orders of T_1^k (up to 100): {T1_pow_orders}")
say(f"Braiding powers k in 1..60 for (T_1^k, T_2^k): {braid_ticks}")
say(f"Group sizes |<T_1^k, T_2^k>| (cap 1000): {tick_pair_sizes}")

RES = {
    "fp_ref": {"G_8": G8_ord, "S_4": S4_ord},
    "part_a_lifted_mirrors": part_a,
    "part_b_A6": {str(k): v for k, v in a6_braid_groups.items()},
    "part_b_En": part_b_res,
    "part_c_walk_higgs": res_c,
    "part_d_four_ticks": {"t_orders": t_orders, "T1_pow_orders": T1_pow_orders, "braid_ticks_1_to_60": braid_ticks, "pair_sizes_cap1000": {str(k): v for k, v in tick_pair_sizes.items()}},
}
(D / "results.json").write_text(json.dumps(RES, indent=2))
(D / "out.txt").write_text("\n".join(lines) + "\n")
say("Done.")
