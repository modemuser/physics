"""Run 1824: the twelve roots that feel the 2- and 3-clocks and not the 5-clock; the still A4 and the turning A4."""
import json, os, sys, itertools, random
from collections import Counter, defaultdict
from fractions import Fraction as F
import numpy as np
src = open("<local-path>").read().split("\ndef main():")[0]
exec(src)
HERE = os.path.dirname(os.path.abspath(__file__))
I8 = np.eye(8, dtype=np.int64)
rng = random.Random(1824)
RI = {tuple(int(x) for x in r): i for i, r in enumerate(R)}
SM_A4 = frozenset(r for r in range(NR) if all(R[r, j] == 0 for j in range(4, 8)))          # nodes 1..4 (indices 0..3)
SM_ORTH = frozenset(r for r in range(NR) if all(ip1(R[r], R[s]) == 0 for s in SM_A4))
LONGARM = ARMSET[5]
assert len(SM_A4) == 20 and len(SM_ORTH) == 20 and not (SM_A4 & SM_ORTH)
def fr(v): return [str(x) for x in v]

def a4_objects(rs):
    """rs: 20 roots forming A4. Return dict root-index -> (i,j) with root = c_i - c_j, and c_i as Fraction vectors (8, simple-root coords)."""
    sm = simple_system(sorted(rs), rng)
    assert len(sm) == 4
    # order the chain
    adj = {a: [b for b in sm if b != a and ip1(R[a], R[b]) != 0] for a in sm}
    ends = [a for a in sm if len(adj[a]) == 1]
    chain = [ends[0]]; 
    while len(chain) < 4:
        nxt = [b for b in adj[chain[-1]] if b not in chain]; chain.append(nxt[0])
    # alpha_k = e_k - e_{k+1}, k=1..4, objects 0..4; u_i = e_i - e_4 (index 4 as reference)
    u = [None] * 5; u[4] = np.zeros(8, dtype=np.int64)
    for k in range(3, -1, -1): u[k] = u[k + 1] + R[chain[k]]
    m = sum(u) / 5                                                    # numpy float: use exact via ints
    S = sum(u)                                                        # 5*m
    cs = [5 * u[i] - S for i in range(5)]                            # 5*c_i integer vectors
    lab = {}
    for i in range(5):
        for j in range(5):
            if i != j:
                v = tuple(int(x) for x in (cs[i] - cs[j]) // 5)
                lab[RI[v]] = (i, j)
    assert len(lab) == 20 and set(lab) == set(rs)
    return lab, cs                                                   # cs = 5 c_i

def analyse_order(bits):
    res = analyse_clocks(bits, rng, full=False)
    A = res["_aux"]; Wm, comp, feel, fv, P, Wp, phi, Rp = A["Wm"], A["comp"], A["feel"], A["fv"], A["P"], A["Wp"], A["phi"], A["Rp"]
    out = {}
    still = [r for r in range(NR) if not feel[5][r]]
    twelve = [r for r in still if feel[2][r] and feel[3][r]]
    out["n_still"] = len(still); out["n_twelve"] = len(twelve)
    out["f_twelve"] = sorted(Counter(int(fv[r]) for r in twelve).items())
    n = {p: Counter(str(F(int(A["nn"][p][r]), 900)) for r in twelve) for p in (1, 2, 3, 5)}
    out["n_by_clock_twelve"] = {p: dict(v) for p, v in n.items()}
    # still set = roots with zero V_5 component; gram, A4?
    stillset = frozenset(still)
    B = Rp[5]
    ortho = all(ip1(R[a], R[b]) == 0 for a in stillset for b in B)
    out["still_orth_to_V5roots"] = bool(ortho)
    lab, cs = a4_objects(stillset)
    labB, csB = a4_objects(B)
    # rank / index: determinant of Gram of the 8 simple roots (should be 25)
    smA = simple_system(sorted(stillset), rng); smB = simple_system(sorted(B), rng)
    M = np.array([R[r] for r in smA + smB])
    Gm = M @ CM @ M.T
    import sympy as sp
    det = sp.Matrix(Gm.tolist()).det()
    out["gram_det_A4xA4"] = int(det)
    out["rank_8"] = (det != 0)
    # W action on still objects
    def perm_on(cs_, Wmat):
        perm = []
        for i in range(5):
            v = Wmat @ cs_[i]
            hit = None
            for j in range(5):
                if (v == cs_[j]).all(): hit = j
                if (v == -cs_[j]).all(): hit = ("neg", j)
            perm.append(hit)
        return perm
    ps = perm_on(cs, Wm); pB = perm_on(csB, Wm)
    out["W_perm_still"] = ps; out["W_perm_V5"] = pB
    def cyc_type(p):
        if any(isinstance(x, tuple) or x is None for x in p): return None
        seen = set(); t = []
        for i in range(5):
            if i in seen: continue
            c = [i]; seen.add(i); j = p[i]
            while j != i: c.append(j); seen.add(j); j = p[j]
            t.append(len(c))
        return tuple(sorted(t, reverse=True))
    out["cyc_still"] = cyc_type(ps); out["cyc_V5"] = cyc_type(pB)
    # W2, W3 on still objects
    W2, W3 = A["W_p"][2], A["W_p"][3]
    out["W2_perm_still"] = perm_on(cs, W2); out["W3_perm_still"] = perm_on(cs, W3)
    out["W5_perm_still"] = perm_on(cs, A["W_p"][5])
    # b in objects: b = sum x_i c_i, x_i = <b, c_i> ; b is the fixed vector (primitive, norm 30). get b from fixed space of Wm
    # b = sympy nullspace of (Wm - I)
    ns = sp.Matrix((Wm - I8).tolist()).nullspace()[0]
    den = sp.ilcm(*[sp.Rational(x).q for x in ns]); b = np.array([int(x * den) for x in ns], dtype=np.int64)
    nb = ip1(b, b); g = int(np.gcd.reduce(b))
    # scale to norm 30
    k = sp.sqrt(sp.Rational(30, nb)); assert k.is_rational; b = np.array([int(k * x) for x in b], dtype=np.int64)
    assert ip1(b, b) == 30
    # sign: choose f = <root,b> convention of the run: fv = comp[1]-based; compare
    fb = (R @ CM @ b)
    sgn = 1 if (fb == fv).all() else (-1 if (fb == -fv).all() else 0)
    b = sgn * b if sgn else b
    out["b_sign_matches_f"] = sgn
    x = [ip1(b, cs[i]) / 5 for i in range(5)]                       # <b, c_i> = x_i
    out["b_coeffs_on_objects"] = [str(F(ip1(b, cs[i]), 5)) for i in range(5)]
    # twelve = c_i - c_j ?
    out["twelve_objects"] = sorted((lab[r][0], lab[r][1], int(fv[r])) for r in twelve)
    # the 2-clock-only and 3-clock-only roots
    only2 = [r for r in still if feel[2][r] and not feel[3][r]]; only3 = [r for r in still if feel[3][r] and not feel[2][r]]
    out["only2"] = sorted((lab[r][0], lab[r][1]) for r in only2); out["only3"] = sorted((lab[r][0], lab[r][1]) for r in only3)
    # the 200: A-part (still span) and B-part types
    # projection of root onto span A: coordinates in terms of c_i: p = sum_i y_i c_i, y_i = <a, c_i> (c_i's pairing: <c_i,c_j> = delta - 1/5 so y_i = <a,c_i> + const)
    def part_type(a, cs_):
        pr = [F(ip1(a, cs_[i]), 5) for i in range(5)]               # <a, c_i>
        # a_A = sum y_i c_i with y_i = <a,c_i> + t, sum y =0 -> y_i = pr_i - mean(pr)
        mean = sum(pr) / 5; y = [p - mean for p in pr]
        key = tuple(sorted(y))
        # classify by multiset: 5: (1,0,0,0,0)-like minus mean -> y = e_i - 1/5 (norm 4/5) ; 10: y=e_i+e_j -2/5
        nrm = sum(p * p for p in pr) - 5 * mean * mean              # |a_A|^2 = <a_A,a_A> = sum y_i <a,c_i> = sum y_i pr_i
        nrm = sum(yi * pi for yi, pi in zip(y, pr))
        return y, nrm
    types = Counter(); fby = defaultdict(Counter); felt_by = defaultdict(Counter); ret_by = defaultdict(Counter)
    typelist = {}
    for r in range(NR):
        if r in stillset or r in B: continue
        yA, nA = part_type(R[r], cs); yB, nB = part_type(R[r], csB)
        def cls(y, nn):
            m = sorted(y)
            if nn == F(4, 5):
                return "5" if max(y) > 0 and sorted(y).count(F(4, 5)) == 1 else "5bar"
            if nn == F(6, 5):
                return "10" if sorted(y).count(F(3, 5)) == 2 else "10bar"
            return "?" + str(nn)
        ta, tb = cls(yA, nA), cls(yB, nB)
        types[(ta, tb)] += 1
        # object set involved on still side
        if ta in ("5", "5bar"): objs = tuple(i for i in range(5) if abs(yA[i]) == F(4, 5) or (ta == "5" and yA[i] > 0) or (ta == "5bar" and yA[i] < 0)) if False else None
        felt = "".join(str(p) for p in PRIMES if feel[p][r]) or "-"
        fby[(ta, tb)][int(fv[r])] += 1; felt_by[(ta, tb)][felt] += 1
        typelist[r] = (ta, tb, [str(v) for v in yA])
    out["types200"] = {str(k): v for k, v in types.items()}
    out["f_by_type"] = {str(k): dict(sorted(v.items())) for k, v in fby.items()}
    out["felt_by_type"] = {str(k): dict(v) for k, v in felt_by.items()}
    # f from objects check: 5-type A-part y = +-(e_i -1/5): f = +-x_i ; 10: +-(x_i+x_j)
    # check generally f = sum_i y_i x_i  (y mean-free) for all roots
    ok = True
    for r in range(NR):
        yA, _ = part_type(R[r], cs)
        if sum(y * F(xx) for y, xx in zip(yA, [F(ip1(b, cs[i]), 5) for i in range(5)])) != fv[r]: ok = False
    out["f_equals_sum_y_x"] = ok
    # felt rule in objects for 200: clock p felt iff p does not divide f: automatic. also B part: component on V5: root feels 5 iff B-part non-zero
    out["B_part_zero_iff_in_still"] = all((part_type(R[r], csB)[1] == 0) == (r in stillset) for r in range(NR))
    # tower label overlaps
    out["overlap_still_SMA4"] = len(stillset & SM_A4); out["overlap_still_SMorth"] = len(stillset & SM_ORTH)
    out["overlap_V5_SMA4"] = len(B & SM_A4); out["overlap_V5_SMorth"] = len(B & SM_ORTH)
    out["overlap_V5_longarm"] = len(B & LONGARM); out["overlap_still_longarm"] = len(stillset & LONGARM)
    out["still_is_SMA4"] = stillset == SM_A4; out["still_is_SMorth"] = stillset == SM_ORTH
    out["V5_is_SMA4"] = B == SM_A4; out["V5_is_SMorth"] = B == SM_ORTH
    # kinds of the twelve
    out["kinds_twelve"] = dict(Counter(KIND[ROOTS[r]] for r in twelve))
    out["kinds_still"] = dict(Counter(KIND[ROOTS[r]] for r in still))
    # gram of the twelve
    T = [R[r] for r in twelve]
    G12 = Counter(ip1(a, c) for a, c in itertools.combinations(T, 2))
    out["gram12_pair_products"] = dict(sorted(G12.items()))
    # cycles under W
    tw = set(twelve); cycles = []; seen = set()
    for r in twelve:
        if r in seen: continue
        c = [r]; seen.add(r); cur = RI[tuple(int(v) for v in Wm @ R[r])]
        while cur != r: c.append(cur); seen.add(cur); cur = RI[tuple(int(v) for v in Wm @ R[cur])]
        cycles.append(c)
    out["cycles"] = sorted(len(c) for c in cycles)
    out["cycles_opposite"] = (len(cycles) == 2 and set(int(NEG[r]) for r in cycles[0]) == set(cycles[1]) if len(cycles) == 2 else None)
    out["cycle_f"] = [sorted({int(fv[r]) for r in c}) for c in cycles]
    # components: V3 hexagon?, V2 = +-gamma/2
    gam = sorted(Rp[2])[0]
    c2 = [F(ip1(R[r], R[gam]), 2) for r in twelve]; out["gamma_coeff_twelve"] = dict(Counter(str(v) for v in c2))
    v3 = [comp[3][r] for r in twelve]                                  # 30 * component, integer vectors
    d3 = [tuple(int(x) for x in v) for v in v3]; out["V3_components_distinct"] = len(set(d3))
    nn3 = {str(F(ip1(v, v), 900)) for v in v3}; out["V3_comp_norms"] = sorted(nn3)
    G3 = Counter(str(F(ip1(a, c), 900)) for a, c in itertools.combinations(v3, 2)); out["V3_comp_pair_products"] = dict(G3)
    # hexagon: components of cycle 1 are 3 distinct vectors? negatives?
    out["V3_comp_in_cycle1_distinct"] = len({d3[twelve.index(r)] for r in cycles[0]})
    out["V3_comp_neg_pairs"] = all(tuple(-np.array(d)) in set(d3) for d in d3)
    # frame words
    words = []
    for c in cycles:
        r0 = c[0]
        e = [int(phi @ (Wp[t] @ R[r0])) for t in range(6)]
        g = {p: [F(int((phi @ P[p]) @ (Wp[t] @ R[r0])), 30) for t in range(6)] for p in (1, 2, 3, 5)}
        words.append(dict(word=e, g1=[str(x) for x in g[1]], g2=[str(x) for x in g[2]], g3=[str(x) for x in g[3]], g5=[str(x) for x in g[5]],
                          sum_ok=all(30 * e[t] == sum(30 * g[p][t] for p in (1, 2, 3, 5)) for t in range(6))))
    out["frame_words"] = words
    # gamma cycle and V3 cycles
    g0 = sorted(Rp[2])[0]; out["gamma_word"] = [int(phi @ (Wp[t] @ R[g0])) for t in range(4)]
    a3 = sorted(Rp[3])[0]; out["ring3_word"] = [int(phi @ (Wp[t] @ R[a3])) for t in range(6)]
    # extras: labels of the twelve, canonical cyclic words, pair distinctness, b multiset
    def lab_of(r):
        a = ROOTS[r]
        nm = None
        if a in MATTER: nm = (lh.NAME_MAP[a][0], lh.NAME_MAP[a][1])
        return dict(root=[int(v) for v in R[r]], Q=str(ip(a, lh.Qv)), Y=str(ip(a, lh.Yv)), BL=str(ip(a, lh.BLv)), colour=[int(CR[r, 0]), int(CR[r, 2])],
                    weak=int(CR[r, 1]), copy=int(copyid[r]), kind=KIND[a], matter=nm, f=int(fv[r]))
    out["twelve_labels"] = [lab_of(r) for r in sorted(twelve, key=lambda r: (-int(fv[r]), r))]
    out["twelve_cycles_ordered"] = [[lab_of(r)["root"] for r in c] for c in cycles]
    out["pairs_v3_v2_distinct"] = len({(tuple(int(x) for x in comp[3][r]), str(F(ip1(R[r], R[gam]), 2))) for r in twelve})
    def canon(w):
        n = len(w); return min(tuple(w[i:] + w[:i]) for i in range(n))
    out["cyc_words_canon"] = sorted(str(canon([int(x) for x in w["word"]])) for w in words)
    out["b_multiset"] = sorted(str(F(ip1(b, cs[i]), 5)) for i in range(5))
    out["still_G_still_Cartan_chain"] = True
    # still A4 simple-system Cartan chain check done in a4_objects; Weyl group membership of W on still: permutation found (not neg)
    out["still_A4_Weyl_element"] = ps if not any(isinstance(x, tuple) or x is None for x in ps) else "outer/none"
    # 20 + 20 + 200 = 240
    out["counts"] = (len(stillset), len(B), 240 - len(stillset) - len(B))
    return out

def main():
    allres = {}
    for bits in itertools.product((0, 1), repeat=8):
        allres[bits] = analyse_order(bits)
    lean = (0, 0, 1, 1, 1, 1, 1, 1)
    L = allres[lean]
    S = {"lean_order_full": L}
    A = lambda key: dict(Counter(json.dumps(r[key], sort_keys=True, default=str) for r in allres.values()))
    for k in ["n_still", "n_twelve", "f_twelve", "n_by_clock_twelve", "still_orth_to_V5roots", "gram_det_A4xA4", "rank_8", "cyc_still", "cyc_V5",
              "b_sign_matches_f", "b_coeffs_on_objects", "types200", "f_equals_sum_y_x", "B_part_zero_iff_in_still", "kinds_twelve", "gram12_pair_products",
              "cycles", "cycles_opposite", "cycle_f", "gamma_coeff_twelve", "V3_components_distinct", "V3_comp_norms", "V3_comp_pair_products",
              "V3_comp_neg_pairs", "counts", "cyc_words_canon", "b_multiset", "pairs_v3_v2_distinct", "still_is_SMA4", "still_is_SMorth", "V5_is_SMA4", "V5_is_SMorth", "twelve_objects", "only2", "only3"]:
        S["all256_" + k] = A(k)
    S["all256_overlap"] = {k: dict(Counter(r[k] for r in allres.values())) for k in ["overlap_still_SMA4", "overlap_still_SMorth", "overlap_V5_SMA4", "overlap_V5_SMorth", "overlap_V5_longarm", "overlap_still_longarm"]}
    S["all256_frame_words_sum_ok"] = dict(Counter(all(w["sum_ok"] for w in r["frame_words"]) for r in allres.values()))
    S["all256_frame_word_shapes"] = A("frame_words")
    S["all256_still_W_perm_signature"] = dict(Counter(json.dumps([sorted(r["W2_perm_still"], key=str), ]) for r in allres.values()))
    S["all256_cyc_W2W3_types"] = dict(Counter(json.dumps([r["cyc_still"]]) for r in allres.values()))
    S["all256_gamma_word"] = A("gamma_word"); S["all256_ring3_word"] = A("ring3_word")
    S["all256_felt_by_type"] = A("felt_by_type"); S["all256_f_by_type"] = A("f_by_type")
    S["all256_kinds_still"] = A("kinds_still")
    json.dump(S, open(os.path.join(HERE, "results.json"), "w"), indent=1, default=str)
    print("done")
main()
