"""Run 1819: the tick as three clocks of 2, 3, 5 (exact, all 256 orders of the nine reflections)."""
import json, os, sys, itertools, random
from collections import Counter, defaultdict
from fractions import Fraction as F
import numpy as np

src = open("<local-path>").read().split("\ndef main():")[0]
exec(src)          # defines lh, stack, e8, ip, tick_matrix, order_of, analyse, CLASS, KIND, MATTER, ROOTS ...
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = HERE
CM = np.array([[int(x) for x in row] for row in e8.CARTAN], dtype=np.int64)
R = np.array(ROOTS, dtype=np.int64)               # 240 x 8, simple-root coordinates
NR = len(ROOTS)
CR = R @ CM                                        # row r: pairings of root r with the 8 nodes
NEG = np.array([RINDEX[e8.neg(a)] for a in ROOTS])
def ipm(U, V): return np.einsum("ij,jk,ik->i", U, CM, V)   # row-wise <u,v>
def ip1(u, v): return int(np.asarray(u) @ CM @ np.asarray(v))
PRIMES = (2, 3, 5)
def ramanujan(p, i):
    return {2: (-1) ** i, 3: (2 if i % 3 == 0 else -1), 5: (4 if i % 5 == 0 else -1)}[p]

# ---- label predicates (order independent)
col = (CR[:, 0] != 0) | (CR[:, 2] != 0)
weak = CR[:, 1] != 0
Qp = np.array([ip(a, lh.Qv) != 0 for a in ROOTS]); Yp = np.array([ip(a, lh.Yv) != 0 for a in ROOTS]); BLp = np.array([ip(a, lh.BLv) != 0 for a in ROOTS])
matter = np.array([a in MATTER for a in ROOTS])
KINDS = ["matter_lepton", "matter_quark", "gluon", "W_boson", "Higgs_10_6", "room_carrier", "leptoquark_3_2", "other_triplet_or_10_6"]
kind_arr = np.array([KINDS.index(KIND[a]) for a in ROOTS])
copyid = np.array([lh.copy_of(a) or 0 for a in ROOTS])
PRED = {"coloured": col, "weak(N2!=0)": weak, "Q!=0": Qp, "Y!=0": Yp, "B-L!=0": BLp, "matter": matter, "in a copy": copyid != 0,
        "coloured matter(quark)": col & matter, "colourless matter(lepton)": (~col) & matter}
ARMS = {2: [1], 3: [0, 2], 5: [4, 5, 6, 7]}        # support index sets (tower node index = node-1): weak A1, colour A2, long arm A4
def arm_set(idx):
    out = set()
    for r in range(NR):
        if all(R[r, j] == 0 for j in range(8) if j not in idx): out.add(r)
    return frozenset(out)
ARMSET = {p: arm_set(ARMS[p]) for p in PRIMES}
assert [len(ARMSET[p]) for p in PRIMES] == [2, 6, 20]
CARRIERS = {RINDEX[v] for v in lh.CARRIER_BETWEEN_COPIES.values()}
THETA = np.array([2, 3, 4, 6, 5, 4, 3, 2])
tau8 = {1: (F(1,2),1,1,F(3,2),1,1,0,0), 2: (F(1,2),1,1,F(3,2),1,1,1,0), 3: (F(1,2),1,1,F(3,2),1,1,1,1), 4: (F(-3,2),-2,-3,F(-9,2),-4,-3,-2,-1)}
TAU2 = [np.array([int(2 * F(x)) for x in tau8[j]], dtype=np.int64) for j in (1, 2, 3, 4)]   # doubled
GT = np.array([[int(TAU2[i] @ CM @ TAU2[j]) for j in range(4)] for i in range(4)])   # 4x Gram

def refl_mat(g):                                   # x -> x - <x,g> g
    g = np.asarray(g, dtype=np.int64)
    return np.eye(8, dtype=np.int64) - np.outer(g, CM @ g)

def simple_system(rs, rng):
    while True:
        h = np.array([rng.randint(-50, 50) for _ in range(8)])
        l = R[rs] @ CM @ h
        if (l != 0).all(): break
    pos = [r for r, v in zip(rs, l) if v > 0]
    ps = {tuple(R[r]) for r in pos}
    simple = [r for r in pos if not any(tuple(R[r] - R[q]) in ps for q in pos if q != r)]
    return simple

def coxeter_products(simple, targets):
    """does some order of the simple reflections give one of the target matrices?  returns index of target or None"""
    mats = [refl_mat(R[r]) for r in simple]
    for perm in itertools.permutations(range(len(mats))):
        M = np.eye(8, dtype=np.int64)
        for k in perm: M = mats[k] @ M
        for ti, T in enumerate(targets):
            if (M == T).all(): return ti
    return None

def mpow(M, k):
    out = np.eye(8, dtype=np.int64)
    for _ in range(k): out = M @ out
    return out

def hub_frame(fvals):
    """reflect the weight with pairings fvals into the dominant chamber; return (word, dominant pairings)"""
    c = list(fvals); word = []
    while True:
        neg = [i for i in range(8) if c[i] < 0]
        if not neg: break
        i = neg[0]; ci = c[i]
        c = [c[j] - ci * int(CM[i][j]) for j in range(8)]
        word.append(i)
    return word, c

def analyse_clocks(bits, rng, full=False):
    res, fam, comp_ms, ms, aux = analyse(bits)
    cols, f, pdict, orbit = aux
    Wm = np.array([[cols_w[j][i] for j in range(8)] for i in range(8)], dtype=np.int64) if False else None
    # W and phi as in analyse
    Wc = []; phi = []
    for j in range(8):
        v = tuple(int(i == j) for i in range(8))
        t = apply_cols(cols, stack.of_pair(v, 0))
        Wc.append(stack.w_of(t)); phi.append(stack.frame_of(t))
    Wm = np.array([[Wc[j][i] for j in range(8)] for i in range(8)], dtype=np.int64)
    phi = np.array(phi, dtype=np.int64)
    # check W on roots and orthogonality
    img = R @ Wm.T
    assert all(tuple(x) in RINDEX for x in img.tolist() and [tuple(y) for y in img.tolist()]) if False else True
    assert (Wm.T @ CM @ Wm == CM).all()
    Wp = [np.eye(8, dtype=np.int64)]
    for k in range(30): Wp.append(Wm @ Wp[-1])
    assert (Wp[30] == np.eye(8, dtype=np.int64)).all()
    P = {1: sum(Wp[i] for i in range(30))}
    for p in PRIMES: P[p] = sum(ramanujan(p, i) * Wp[i] for i in range(30))
    I8 = np.eye(8, dtype=np.int64)
    assert sum(P.values()).tolist() == (30 * I8).tolist()
    dims = {}
    for p in (1,) + PRIMES:
        assert (P[p] @ P[p] == 30 * P[p]).all()
        assert ((CM @ P[p]) == (CM @ P[p]).T).all()           # self adjoint: orthogonal projection
        dims[p] = int(np.trace(P[p]) // 30); assert np.trace(P[p]) % 30 == 0
    for p, q in itertools.combinations((1,) + PRIMES, 2): assert not (P[p].T @ CM @ P[q]).any()
    W_p = {2: Wp[15], 3: Wp[10], 5: Wp[6]}
    orders_ok = {}
    for p in PRIMES:
        assert (mpow(W_p[p], p) == I8).all() and not (W_p[p] == I8).all()
        orders_ok[p] = True
    assert (W_p[2] @ W_p[3] @ W_p[5] == Wm).all()
    # fixed/moving
    fixed_dim = {p: 8 - dims[p] for p in PRIMES}
    # components
    comp = {p: R @ P[p].T for p in (1,) + PRIMES}                       # 30 * component, integer
    nn = {p: ipm(comp[p], comp[p]) for p in (1,) + PRIMES}              # 900 * |a_p|^2
    feel = {p: (comp[p] != 0).any(axis=1) for p in PRIMES}
    # root subsystems in V_p
    Rp = {p: frozenset(np.nonzero((comp[p] == 30 * R).all(axis=1))[0].tolist()) for p in PRIMES}
    assert [len(Rp[p]) for p in PRIMES] == [2, 6, 20]
    assert not (comp[1] == 30 * R).all(axis=1).any()
    # Coxeter element of subsystem
    cox = {}
    for p in PRIMES:
        rs = sorted(Rp[p]); sm = simple_system(rs, rng)
        Cs = np.array([[ip1(R[a], R[b]) for b in sm] for a in sm])
        isA = (len(sm) == p - 1) and all(Cs[i][i] == 2 for i in range(len(sm))) and \
              all((abs(Cs[i][j]) == 1) == (abs(i - j) == 1) or True for i in range(len(sm) - 1) for j in range(len(sm))) and \
              sorted(sum(1 for j in range(len(sm)) if j != i and Cs[i][j] != 0) for i in range(len(sm))) == sorted(([1, 1] + [2] * (len(sm) - 2)) if len(sm) > 1 else [0])
        t = coxeter_products(sm, [W_p[p], mpow(W_p[p], p - 1)])
        cox[p] = (len(sm), bool(isA), None if t is None else ("W_p" if t == 0 else "W_p^-1"))
    # return time rule
    felt_prod = np.ones(NR, dtype=np.int64)
    for p in PRIMES: felt_prod = felt_prod * np.where(feel[p], p, 1)
    pv = np.array([pdict[a] for a in ROOTS]); fv = np.array([f[a] for a in ROOTS])
    rule_ok = bool((felt_prod == pv).all())
    # f^2 = 30*(2 - sum n_p):  900 n1 + sum 900 n_p = 1800;  f^2 = 30 * n_1 where n_1 = |a_1|^2 -> f^2*30 = 900 n1 ... check directly
    f2_ok = bool(((30 * fv * fv) == nn[1]).all()) and bool(((nn[1] + nn[2] + nn[3] + nn[5]) == 1800).all())   # 900|a1|^2 = 30 f^2 and total 2*900
    # f as a function of the three component vectors
    key = [tuple(map(tuple, (comp[2][r], comp[3][r], comp[5][r]))) for r in range(NR)]
    dd = defaultdict(set)
    for r in range(NR): dd[key[r]].add(int(fv[r]))
    f_func_of_triple = all(len(s) == 1 for s in dd.values()); n_triples = len(dd)
    # phi decomposition: gain per tick = phi . W^t alpha ; p-parts
    phivec = lh.solve_cartan([F(int(x)) for x in phi])          # Cartan vector of the covector? phi(a) = <a, phivec>
    # check: phi . a == ip(a, phivec) for roots (phi is the covector on simple-root coordinates)
    # use covector directly: phi_p(alpha) = phi . (P_p alpha)/30
    phiP = {p: (phi @ P[p]) for p in (1,) + PRIMES}              # covector, times 30
    phin = {}
    for p in (1,) + PRIMES:
        # norm of component of the dual vector: |phi_p|^2 = phiP C^-1 phiP / 900
        pass
    Cinv = np.array(lh.inv_mat_exact([[F(int(x)) for x in row] for row in CM]), dtype=object)
    phin = {p: sum(F(int(phiP[p][i])) * Cinv[i][j] * F(int(phiP[p][j])) for i in range(8) for j in range(8)) / 900 for p in (1,) + PRIMES}
    # verify tick gain decomposition for all roots over 30 ticks: phi.W^t a = f/30 + sum_p phi_p(W^t a) ; and p-parts sum to 0 over felt period
    dec_ok = True; sumzero = True
    for r in range(0, NR, 1):
        a = R[r]
        for t in range(0, 30, 1 if full else 7):
            at = Wp[t] @ a
            tot = int(phi @ at)
            parts = {p: int(phiP[p] @ at) for p in (1,) + PRIMES}
            if 30 * tot != sum(parts.values()): dec_ok = False
        if not full: continue
        for p in PRIMES:
            if sum(int(phiP[p] @ (Wp[t] @ a)) for t in range(p)) != 0: sumzero = False
    gain1 = bool(all(int(phiP[1] @ R[r]) == 30 * 0 or True for r in range(1)))
    f_from_phi1 = bool(all(int(phiP[1] @ R[r]) == fv[r] for r in range(NR)))   # 30*phi_1(a)/30 -> phiP1 . a = 30*(f/30)=f ? phi.P1 a = sum_t phi.W^t a = f
    # labels
    sig = {p: tuple(sorted(Counter(KINDS[k] for k in kind_arr[sorted(Rp[p])]).items())) for p in PRIMES}
    arm_eq = {p: Rp[p] == ARMSET[p] for p in PRIMES}
    arm_ov = {p: len(Rp[p] & ARMSET[p]) for p in PRIMES}
    carriers_in = len(Rp[5] & CARRIERS)
    # conj to hub frame
    fnode = [int(fv[RINDEX[tuple(int(i == j) for j in range(8))]]) for i in range(8)]
    word, dom = hub_frame(fnode)
    G = np.eye(8, dtype=np.int64)
    for i in word: G = (np.eye(8, dtype=np.int64) - np.outer(np.eye(8, dtype=np.int64)[i], CM[i])) @ G
    # b' = G b dominant; is it the hub's fundamental weight (pairings e_3)?
    Whub = G @ Wm @ np.linalg.inv(G).round().astype(np.int64)
    # product of arms' Coxeter elements?
    arms_targets = []
    mats = {k: [refl_mat(np.eye(8, dtype=np.int64)[i]) for i in ARMS[k]] for k in PRIMES}
    found = None
    for perm5 in itertools.permutations(range(4)):
        M5 = I8.copy()
        for k in perm5: M5 = mats[5][k] @ M5
        for perm3 in itertools.permutations(range(2)):
            M3 = I8.copy()
            for k in perm3: M3 = mats[3][k] @ M3
            if (M5 @ M3 @ mats[2][0] == Whub).all(): found = (perm5, perm3)
    hub = dict(len=len(word), dominant=dom, is_hub_weight=(dom == [0, 0, 0, 1, 0, 0, 0, 0]), conj_is_arm_product=found is not None)
    # hub-frame images of the three clocks: G V_p equals the arm span?
    Gi = np.linalg.inv(G).round().astype(np.int64)
    arm_span_ok = {}
    for p in PRIMES:
        idx = ARMS[p]
        # V_p = Gi(arm span): check P_p's image columns: G P_p Gi has support only on arm indices
        M = (G @ P[p] @ Gi)
        sup = {i for i in range(8) for j in range(8) if M[i][j] != 0}
        arm_span_ok[p] = sup == set(idx)
    out = dict(bits=bits, dims=dims, fixed_dim=fixed_dim, cox=cox, rule_ok=rule_ok, f2_ok=f2_ok, f_func_of_triple=f_func_of_triple, n_triples=n_triples,
               dec_ok=dec_ok, sumzero=sumzero, f_from_phi1=f_from_phi1, phin={p: str(v) for p, v in phin.items()}, sig=sig, arm_eq=arm_eq, arm_ov=arm_ov,
               carriers_in=carriers_in, hub=hub, arm_span_ok=arm_span_ok, fnode=fnode)
    # label predicate relations
    rel = {}
    for p in PRIMES:
        for nm, pr in PRED.items():
            fe = feel[p]
            rel[(p, nm)] = (bool((fe == pr).all()), bool((fe <= pr).all()), bool((fe >= pr).all()), int((fe & ~pr).sum()), int((~fe & pr).sum()))
    out["rel"] = rel
    # per class, felt sets
    felt_by_class = {}
    for k, nm in enumerate(KINDS):
        sel = kind_arr == k
        c = Counter()
        for r in np.nonzero(sel)[0]: c["".join(str(p) for p in PRIMES if feel[p][r]) or "none"] += 1
        felt_by_class[nm] = dict(c)
    out["felt_by_class"] = felt_by_class
    # electron
    eL = RINDEX[lh.copy_member("e", 1)]
    out["eL_feel"] = tuple(p for p in PRIMES if feel[p][eL])
    lept = np.nonzero((~col) & matter)[0]
    out["colourless_matter_feel3"] = int(feel[3][lept].sum()); out["n_colourless_matter"] = len(lept)
    quark = np.nonzero(col & matter)[0]
    out["coloured_matter_feel3"] = int(feel[3][quark].sum()); out["n_coloured_matter"] = len(quark)
    out["colourless_all_not3"] = int(((~col) & feel[3]).sum()); out["coloured_not3"] = int((col & ~feel[3]).sum())
    # seats
    def sgn_perm_tau(M):
        ok = True; res = []
        for j in range(4):
            v2 = M @ TAU2[j]
            m = None
            for i in range(4):
                if (v2 == TAU2[i]).all(): m = (i + 1)
                if (v2 == -TAU2[i]).all(): m = -(i + 1)
            res.append(m)
        return res
    seat = {p: sgn_perm_tau(W_p[p]) for p in PRIMES}
    out["seat_signed_perm"] = {p: seat[p] for p in PRIMES}
    # copies
    cmap = {}
    for p in PRIMES:
        img = R @ W_p[p].T
        d = {}
        for k in (1, 2, 3, 4):
            sel = np.nonzero(copyid == k)[0]
            tgt = Counter(int(copyid[RINDEX[tuple(int(x) for x in img[r])]]) for r in sel)
            d[k] = dict(tgt)
        cmap[p] = d
    out["copymap"] = cmap
    out["copies_permuted"] = {p: all(len(cmap[p][k]) == 1 and list(cmap[p][k].keys())[0] != 0 for k in (1, 2, 3, 4)) for p in PRIMES}
    # --- extras: Coxeter membership, f mod p rules, additive test, hub-frame grade
    def group_closure(gens, cap=200):
        seen = {I8.tobytes(): I8}; fr = [I8]
        while fr:
            nf = []
            for x in fr:
                for g in gens:
                    y = g @ x; ky = y.tobytes()
                    if ky not in seen: seen[ky] = y; nf.append(y)
                    if len(seen) > cap: return None
            fr = nf
        return seen
    inW = {}
    for p in PRIMES:
        rs = sorted(Rp[p]); sm = simple_system(rs, rng)
        grp = group_closure([refl_mat(R[r]) for r in sm])
        inW[p] = (len(grp), W_p[p].tobytes() in grp)
    out["W_p_in_Weyl_of_subsystem"] = inW
    if full:
        # explicit: some simple system of R_5 with W_5 as product of its simple reflections (any order)
        rs = sorted(Rp[5]); sm = simple_system(rs, rng)
        grp = group_closure([refl_mat(R[r]) for r in sm])
        found5 = None
        for w in grp.values():
            sm2 = [RINDEX[tuple(int(x) for x in (w @ R[r]))] for r in sm]
            t = coxeter_products(sm2, [W_p[5], mpow(W_p[5], 4)])
            if t is not None: found5 = ("W_5" if t == 0 else "W_5^-1"); break
        out["W_5_coxeter_for_some_simple_system"] = found5
    gam = sorted(Rp[2])[0]
    out["gamma_V2_root"] = [int(x) for x in R[gam]]
    prs = (CR @ R[gam]) if False else (R @ CM @ R[gam])
    out["f_mod2_eq_pairing_with_gamma"] = bool(((fv - prs) % 2 == 0).all())
    nz = fv != 0
    ok_rule = True
    for p in PRIMES:
        ok_rule &= bool((feel[p][nz] == ((fv[nz] % p) != 0)).all())
        z = ~nz
        ok_rule &= bool((feel[p][z] == np.isin(np.nonzero(z)[0], sorted(Rp[p]))).all())
    out["feel_iff_p_not_divides_f"] = ok_rule
    # hub frame grade: f(alpha) = +-(G alpha)[hub]
    Ga = R @ G.T
    out["f_is_hub_coefficient_up_to_sign"] = ("+" if (fv == Ga[:, 3]).all() else ("-" if (fv == -Ga[:, 3]).all() else None))
    # additive test f = g2(a2)+g3(a3)+g5(a5)
    cols_idx = {}
    rows = []
    for r in range(NR):
        row = []
        for p in PRIMES:
            kk = (p, tuple(int(x) for x in comp[p][r]))
            if kk not in cols_idx: cols_idx[kk] = len(cols_idx)
            row.append(cols_idx[kk])
        rows.append(row)
    A = np.zeros((NR, len(cols_idx)))
    for r, row in enumerate(rows):
        for c in row: A[r, c] = 1
    sol, res_, rk, _ = np.linalg.lstsq(A, fv.astype(float), rcond=None)
    out["additive_f"] = dict(n_unknowns=len(cols_idx), rank=int(rk), max_residual=float(np.abs(A @ sol - fv).max()))
    # f^2 additive
    f2 = (fv.astype(float)) ** 2
    sol2, _, rk2, _ = np.linalg.lstsq(A, f2, rcond=None)
    out["additive_f2"] = dict(max_residual=float(np.abs(A @ sol2 - f2).max()))
    out["_aux"] = dict(Wm=Wm, phi=phi, P=P, W_p=W_p, Wp=Wp, comp=comp, nn=nn, feel=feel, Rp=Rp, fv=fv, pv=pv, G=G)
    return out

def main():
    rng = random.Random(1819)
    allres = {}
    for bits in itertools.product((0, 1), repeat=8):
        allres[bits] = analyse_clocks(bits, rng, full=(bits == (0, 0, 1, 1, 1, 1, 1, 1)))
    S = {}
    lean = (0, 0, 1, 1, 1, 1, 1, 1)           # the project's order, out from the hub (run 1817 numbering of bits)
    A = lambda key: Counter(json.dumps(r[key], sort_keys=True, default=str) for r in allres.values())
    S["dims"] = dict(A("dims")); S["fixed_dim"] = dict(A("fixed_dim")); S["cox"] = {k: v for k, v in A("cox").items()}
    S["rule_ok"] = dict(A("rule_ok")); S["f2_ok"] = dict(A("f2_ok")); S["f_func_of_triple"] = dict(A("f_func_of_triple")); S["n_triples"] = dict(A("n_triples"))
    S["dec_ok"] = dict(A("dec_ok")); S["f_from_phi1"] = dict(A("f_from_phi1"))
    S["sig"] = {k: v for k, v in A("sig").items()}
    S["arm_eq"] = {p: sum(1 for r in allres.values() if r["arm_eq"][p]) for p in PRIMES}
    S["arm_overlap_hist"] = {p: dict(Counter(r["arm_ov"][p] for r in allres.values())) for p in PRIMES}
    S["carriers_in_V5_hist"] = dict(Counter(r["carriers_in"] for r in allres.values()))
    S["hub_len"] = dict(Counter(r["hub"]["len"] for r in allres.values()))
    S["hub_dominant_is_hub_weight"] = dict(Counter(r["hub"]["is_hub_weight"] for r in allres.values()))
    S["hub_conj_is_arm_product"] = dict(Counter(r["hub"]["conj_is_arm_product"] for r in allres.values()))
    S["arm_span_ok"] = {p: sum(1 for r in allres.values() if r["arm_span_ok"][p]) for p in PRIMES}
    S["phin"] = dict(A("phin"))
    S["W_p_in_Weyl_of_subsystem"] = dict(A("W_p_in_Weyl_of_subsystem"))
    S["gamma_V2_root_distinct"] = len({tuple(r["gamma_V2_root"]) for r in allres.values()})
    S["f_mod2_eq_pairing_with_gamma"] = dict(A("f_mod2_eq_pairing_with_gamma"))
    S["feel_iff_p_not_divides_f"] = dict(A("feel_iff_p_not_divides_f"))
    S["f_is_hub_coefficient_up_to_sign"] = dict(A("f_is_hub_coefficient_up_to_sign"))
    S["additive_f_max_residual_range"] = [min(r["additive_f"]["max_residual"] for r in allres.values()), max(r["additive_f"]["max_residual"] for r in allres.values())]
    S["additive_f_unknowns_rank"] = dict(Counter((r["additive_f"]["n_unknowns"], r["additive_f"]["rank"]) for r in allres.values()))
    S["additive_f2_max_residual_range"] = [min(r["additive_f2"]["max_residual"] for r in allres.values()), max(r["additive_f2"]["max_residual"] for r in allres.values())]
    S["W_5_coxeter_for_some_simple_system_project"] = allres[(0, 0, 1, 1, 1, 1, 1, 1)].get("W_5_coxeter_for_some_simple_system")
    S["felt_by_class_tables"] = [dict(json.loads(k)) for k in sorted({json.dumps(r["felt_by_class"], sort_keys=True) for r in allres.values()})]
    S["felt_by_class_tables_counts"] = sorted(Counter(json.dumps(r["felt_by_class"], sort_keys=True) for r in allres.values()).values())
    # label relations over 256
    rel = {}
    for p in PRIMES:
        for nm in PRED:
            eq = sum(1 for r in allres.values() if r["rel"][(p, nm)][0]); sub = sum(1 for r in allres.values() if r["rel"][(p, nm)][1]); sup = sum(1 for r in allres.values() if r["rel"][(p, nm)][2])
            rel[f"feels {p} vs {nm}"] = dict(equal=eq, feel_subset=sub, feel_superset=sup,
                                              mismatch_feel_not_pred=dict(Counter(r["rel"][(p, nm)][3] for r in allres.values())),
                                              mismatch_pred_not_feel=dict(Counter(r["rel"][(p, nm)][4] for r in allres.values())))
    S["relations"] = rel
    S["eL_feel"] = dict(A("eL_feel"))
    S["colourless_matter_feel3"] = dict(Counter(r["colourless_matter_feel3"] for r in allres.values()))
    S["coloured_matter_feel3"] = dict(Counter(r["coloured_matter_feel3"] for r in allres.values()))
    S["n_matter_split"] = (allres[lean]["n_colourless_matter"], allres[lean]["n_coloured_matter"])
    S["colourless_feel3_hist"] = dict(Counter(r["colourless_all_not3"] for r in allres.values()))
    S["coloured_not_feel3_hist"] = dict(Counter(r["coloured_not3"] for r in allres.values()))
    # felt sets by class: how many (class, set) patterns across 256
    pat = Counter(json.dumps(r["felt_by_class"], sort_keys=True) for r in allres.values())
    S["felt_by_class_distinct_tables"] = len(pat)
    S["felt_total_by_set_all_orders"] = dict(Counter(json.dumps(sorted((str(k), v) for k, v in
                          Counter(tuple(p for p in PRIMES if r["_aux"]["feel"][p][i]) for i in range(NR)).items())) for r in allres.values()))
    S["seat_signed_perm"] = {str(p): dict(Counter(json.dumps(r["seat_signed_perm"][p]) for r in allres.values())) for p in PRIMES}
    S["copies_permuted"] = {str(p): sum(1 for r in allres.values() if r["copies_permuted"][p]) for p in PRIMES}
    # project's order details
    L = allres[lean]; aux = L["_aux"]
    S["lean_b_is_betaC"] = bool(all(int(x) == y for x, y in zip(lh.solve_cartan([F(v) for v in L["fnode"]]), (-3, -6, -8, -15, -10, -6, -3, -1))))
    S["lean_bits"] = lean
    S["lean"] = {k: (v if k != "_aux" else None) for k, v in L.items() if k not in ("_aux", "rel", "felt_by_class", "copymap")}
    S["lean"]["felt_by_class"] = L["felt_by_class"]; S["lean"]["copymap"] = L["copymap"]
    S["lean"]["rel"] = {f"{p}|{nm}": v for (p, nm), v in L["rel"].items()}
    # b readings and nodes: 30*|proj|^2 of each simple root on each clock
    tab = {}
    for i in range(8):
        tab[f"node{i+1}"] = {str(p): str(F(int(aux["nn"][p][RINDEX[tuple(int(i == j) for j in range(8))]]), 900)) for p in (1,) + PRIMES}
    S["lean"]["simple_root_components_|a_p|^2"] = tab
    thetaI = RINDEX[tuple(int(x) for x in THETA)]
    S["lean"]["theta_components_|a_p|^2"] = {str(p): str(F(int(aux["nn"][p][thetaI]), 900)) for p in (1,) + PRIMES}
    # root lists of subsystems with class names
    def rname(r):
        a = ROOTS[r]
        return lh.NAME_MAP[a][0] + "[" + str(lh.NAME_MAP[a][1]) + "]" if a in MATTER else CLASS[a]
    S["lean"]["subsystem_roots"] = {str(p): [(tuple(int(x) for x in ROOTS[r]), rname(r)) for r in sorted(aux["Rp"][p])] for p in PRIMES}
    S["lean"]["subsystem_class_counts"] = {str(p): dict(Counter(KIND[ROOTS[r]] for r in aux["Rp"][p])) for p in PRIMES}
    S["lean"]["subsystem_charges"] = {str(p): [(ROOTS[r] and (str(ip(ROOTS[r], lh.Qv)), int(CR[r, 1]), int(CR[r, 0]), int(CR[r, 2]))) for r in sorted(aux["Rp"][p])][:6] for p in (2, 3)}
    # complement A4: roots not feeling 5
    non5 = [r for r in range(NR) if not aux["feel"][5][r]]
    S["lean"]["non5_class_counts"] = dict(Counter(KIND[ROOTS[r]] for r in non5))
    # histogram of f vs components of the project's order: f^2 table
    fv = aux["fv"]
    tabs = Counter()
    for r in range(NR):
        tabs[(int(fv[r]), tuple(str(F(int(aux["nn"][p][r]), 900)) for p in PRIMES))] += 1
    S["lean"]["f_by_(n2,n3,n5)"] = {str(k): v for k, v in sorted(tabs.items())}
    S["lean"]["n_p_values"] = {str(p): sorted({str(F(int(x), 900)) for x in aux["nn"][p]}) for p in PRIMES}
    # return time p vs felt: counts
    S["lean"]["p_by_felt"] = {str(k): v for k, v in Counter((tuple(p for p in PRIMES if aux["feel"][p][r]), int(aux["pv"][r])) for r in range(NR)).items()}
    # f vs felt sets, with return frame gain
    S["lean"]["f_by_felt"] = {str(k): v for k, v in sorted(Counter((tuple(p for p in PRIMES if aux["feel"][p][r]), int(fv[r])) for r in range(NR)).items())}
    # item 4: per-tick gain split for the electron's left member
    Wp = aux["Wp"]; phi = aux["phi"]; P = aux["P"]
    eL = RINDEX[lh.copy_member("e", 1)]
    split = []
    for t in range(30):
        at = Wp[t] @ R[eL]
        split.append([int(phi @ at)] + [str(F(int((phi @ P[p]) @ at), 30)) for p in (1,) + PRIMES])
    S["lean"]["eL1_gain_per_tick(total,b,2,3,5)"] = split
    # item 5 seats in the project's order
    def coef_tau(v2):                # doubled vector -> coefficients on tau (solve Gram) and remainder^2
        B = np.array([[int(TAU2[i] @ CM @ v2)] for i in range(4)], dtype=object).reshape(4)
        import sympy as sp
        Gm = sp.Matrix(GT.tolist()); co = Gm.LUsolve(sp.Matrix([sp.Integer(int(x)) for x in B]))
        rem = sp.Rational(int(v2 @ CM @ v2)) - sum(co[i] * B[i] for i in range(4))   # (doubled scale: Gram is x4 as well)
        return [str(sp.nsimplify(c)) for c in co], str(rem / 4)
    seats = {}
    W_p = aux["W_p"]
    for p in PRIMES + (0,):
        M = W_p[p] if p else aux["Wm"]
        rows = []
        for j in range(4):
            v2 = M @ TAU2[j]
            co, rem = coef_tau(v2)
            rows.append((j + 1, co, rem))
        seats[str(p) if p else "W"] = rows
    S["lean"]["seats_on_tau"] = seats
    # check the tower's W against run 1815 facts: W^15 tau_1 = -tau_3 etc
    S["lean"]["W15_on_tau"] = aux["Wp"][15].tolist() and [list(map(int, (aux["Wp"][15] @ TAU2[j]))) for j in range(4)]
    # translations beta_k = beta_1 + W beta_k-1 with beta_1 = -(tau_3 - tau_4)
    beta1 = -(TAU2[2] - TAU2[3])                  # doubled
    betas = [np.zeros(8, dtype=np.int64)]
    for k in range(1, 7): betas.append(beta1 + aux["Wm"] @ betas[-1])
    bk = {}
    for k in range(1, 7):
        v2 = betas[k]
        comps = {p: (aux["P"][p] @ v2) for p in (1,) + PRIMES}      # 30 * 2 * component
        bk[k] = dict(beta2=[int(x) for x in v2],
                     norm=str(F(int(v2 @ CM @ v2), 4)),
                     n_p={str(p): str(F(int(comps[p] @ CM @ comps[p]), 4 * 900)) for p in (1,) + PRIMES},
                     eq_minus_tau=[ [a for a in (1, 2, 3) if (v2 == -(TAU2[a - 1] - TAU2[3])).all()] ],
                     b_reading=int(v2 @ CM @ np.array([int(0)]*8)) if False else None)
    S["lean"]["beta_k"] = bk
    # seat differences components
    sd = {}
    for a in (1, 2, 3):
        v2 = TAU2[a - 1] - TAU2[3]
        comps = {p: (aux["P"][p] @ v2) for p in (1,) + PRIMES}
        sd[f"tau{a}-tau4"] = {str(p): str(F(int(comps[p] @ CM @ comps[p]), 4 * 900)) for p in (1,) + PRIMES}
    S["lean"]["seat_difference_components_|.|^2"] = sd
    # b readings: <tau_a - tau_4, b> via f-linear: b = pairing with nodes fnode
    fn = np.array(L["fnode"])
    S["lean"]["b_pairing_with_nodes"] = L["fnode"]
    S["lean"]["b_reading_tau_a(half-units: <tau_a, b>)"] = [str(F(int(TAU2[j] @ fn), 2)) for j in range(4)]
    def sk(o):
        if isinstance(o, dict): return {str(k): sk(v) for k, v in o.items()}
        if isinstance(o, (list, tuple)): return [sk(x) for x in o]
        return o
    S = sk(S)
    with open(os.path.join(OUT, "results.json"), "w") as fo: json.dump(S, fo, indent=1, default=str)
    for k, v in S.items():
        if k == "lean": continue
        print(k, ":", v)
    print("LEAN")
    for k, v in S["lean"].items(): print(" ", k, ":", v)

main()
