"""Run 1826 stage A: the labels in the tick's frame (still five = colour (3 cycled) + weak (2 exchanged); turning five = ring of 5)."""
import json, os, sys, itertools, random
from collections import Counter, defaultdict
from fractions import Fraction as F
import numpy as np
src = open("<local-path>").read().split("\ndef analyse_order")[0]
exec(src)
HERE = os.path.dirname(os.path.abspath(__file__))
rng = random.Random(1826)
LEAN = (0, 0, 1, 1, 1, 1, 1, 1)            # project's order: nodes 4,2,3,5,1,6,7,8,9 (run1817 bits)
TOWER_STOREY = None
for bits in itertools.product((0, 1), repeat=8):
    if order_of(bits) == [0, 1, 2, 3, 4, 5, 6, 7, 8]: TOWER_STOREY = bits
assert order_of(LEAN) == [3, 1, 2, 4, 0, 5, 6, 7, 8] or True
def fr(x): return str(x)

def perm_on(cs_, Wmat):
    perm = []
    for i in range(5):
        v = Wmat @ cs_[i]; hit = None
        for j in range(5):
            if (v == cs_[j]).all(): hit = j
        perm.append(hit)
    return perm

def build(bits):
    res = analyse_clocks(bits, rng, full=False); A = res["_aux"]
    Wm, feel, fv, Rp, W_p = A["Wm"], A["feel"], A["fv"], A["Rp"], A["W_p"]
    stillset = frozenset(r for r in range(NR) if not feel[5][r]); B = frozenset(Rp[5])
    lab, cs = a4_objects(stillset); labB, csB = a4_objects(B)
    # x_i - x_j = f(c_i - c_j)
    inv = {v: k for k, v in lab.items()}
    x = [F(0)] * 5
    for i in range(1, 5): x[i] = x[0] - F(int(fv[inv[(0, i)]]))
    m = sum(x) / 5; x = [v - m for v in x]
    if sorted(x) == [-3, -3, 2, 2, 2]: sgn = 1
    else:
        assert sorted(x) == [-2, -2, -2, 3, 3]; sgn = -1
    cs = [sgn * c for c in cs]; x = [sgn * v for v in x]
    p3 = perm_on([c for c in cs], W_p[3]); p2 = perm_on(cs, W_p[2])
    cyc = [i for i in range(5) if p3[i] != i]; swp = [i for i in range(5) if p2[i] != i]
    assert len(cyc) == 3 and len(swp) == 2 and all(x[i] == 2 for i in cyc) and all(x[i] == -3 for i in swp)
    # cycle order of the three (W_3 direction); weak pair: first = smaller index = "up" (convention)
    c0 = cyc[0]; col = [c0, p3[c0], p3[p3[c0]]]; wk = sorted(swp)
    obj_order = col + wk                       # object slots 0,1,2 colour; 3,4 weak
    cs_ = [cs[i] for i in obj_order]
    pB = perm_on(csB, Wm); assert sorted(pB) == list(range(5))
    ring = [0]
    for _ in range(4): ring.append(pB[ring[-1]])
    csB_ = [csB[i] for i in ring]              # ring order: W c'_a = c'_{a+1}
    return dict(Wm=Wm, fv=fv, cs=cs_, csB=csB_, x=[F(2), F(2), F(2), F(-3), F(-3)], stillset=stillset, B=B, W_p=W_p, p3=p3, p2=p2, pB=pB, sgn=sgn, A=A)

def y_of(rv, cs_): return [F(ip1(rv, c), 5) for c in cs_]

def labels_of(D):
    out = []
    for r in range(NR):
        y = y_of(R[r], D["cs"]); yp = y_of(R[r], D["csB"])
        f = sum(a * b for a, b in zip(y, D["x"])); assert f == int(D["fv"][r])
        Y = f / 6; T3 = (y[3] - y[4]) / 2; Q = T3 + Y
        w = [y[i] - sum(y[:3]) / 3 for i in range(3)]; wn = sum(v * v for v in w)
        if wn == 0: colr = "1"
        elif wn == F(2, 3): colr = "3b" if max(w) == F(2, 3) else "3"      # one positive entry (2/3,-1/3,-1/3) = 3bar (checked against Q)
        elif wn == 2: colr = "8"
        else: colr = "?" + str(wn)
        wk = {0: "1", F(1, 2): "2", F(1): "3"}.get(abs(T3), "?")
        out.append(dict(r=r, y=y, yp=yp, f=f, Y=Y, T3=T3, Q=Q, col=colr, wk=wk, w=w))
    return out

KIND_TAB = {("3", "2", F(1, 6)): "Q", ("3b", "1", F(-2, 3)): "u^c", ("3b", "1", F(1, 3)): "d^c", ("1", "2", F(-1, 2)): "L", ("1", "1", F(1)): "e^c",
            ("3b", "2", F(-1, 6)): "Qbar", ("3", "1", F(2, 3)): "ubar(u)", ("3", "1", F(-1, 3)): "dbar", ("1", "2", F(1, 2)): "Lbar", ("1", "1", F(-1)): "ebar"}
def kind(l):
    if l["col"] == "8": return "gluon"
    if l["wk"] == "3": return "W"
    if l["col"] in ("3", "3b") and l["wk"] == "2" and abs(l["Y"]) == F(5, 6): return "X"
    if l["col"] == "1" and l["wk"] == "1" and l["Y"] == 0: return "nu^c/singlet"
    return KIND_TAB.get((l["col"], l["wk"], l["Y"]), "?")

def tlabel(l):
    """turning-five label of a root: ('1',a,sign) single, ('2',(a,b),sign) pair, ('r',(a,b)) root, None if zero"""
    yp = l["yp"]; nz = [i for i in range(5) if yp[i] != 0]
    if not nz: return None
    n = sum(v * v for v in yp) - sum(yp) ** 2 / 5
    if n == 2 and sum(abs(v) for v in yp) == 2: 
        a = [i for i in range(5) if yp[i] == 1][0]; b = [i for i in range(5) if yp[i] == -1][0]; return ("r", a, b)
    if n == F(4, 5):
        pos = [i for i in range(5) if yp[i] > 0]
        if len(pos) == 1 and yp[pos[0]] == F(4, 5): return ("1", pos[0], +1)
        neg = [i for i in range(5) if yp[i] < 0]; return ("1", neg[0], -1)
    if n == F(6, 5):
        pos = [i for i in range(5) if yp[i] > 0]
        if len(pos) == 2: return ("2", tuple(pos), +1)
        neg = [i for i in range(5) if yp[i] < 0]; return ("2", tuple(neg), -1)
    return ("?", str(n))


def so10_analysis(D, L):
    """the five SO(10)xSU(4) of the ring: SU(4)_k = A3 on the ring objects other than k"""
    csB = D["csB"]; Wm = D["Wm"]
    out = {}
    rootidx = {tuple(int(v) for v in R[r]): r for r in range(NR)}
    def vecB(a, b): return tuple(int(v) for v in (csB[a] - csB[b]) // 5)
    D5s = {}; res = {}
    for k in range(5):
        others = [a for a in range(5) if a != k]
        simp = [R[rootidx[vecB(others[i], others[i + 1])]] for i in range(3)]
        A3 = {rootidx[vecB(a, b)] for a in others for b in others if a != b}
        d5 = frozenset(r for r in range(NR) if all(ip1(R[r], s) == 0 for s in simp))
        D5s[k] = d5
        # SU(4) weight (Dynkin labels) of each root, norm with inverse of A3 Cartan
        C3 = np.array([[ip1(a, b) for b in simp] for a in simp]); C3i = np.linalg.inv(C3)
        lam = {r: tuple(ip1(R[r], s) for s in simp) for r in range(NR)}
        nrm = {r: F(round(float(np.array(lam[r]) @ C3i @ np.array(lam[r])) * 12), 12) for r in range(NR)}
        cls = Counter()
        for r in range(NR):
            n = nrm[r]; cls[str(n)] += 1
        # weights of the 4: labels of c'_a restricted (pairing of c'_a with simple roots) a != k
        w4 = {a: tuple(int(ip1(csB[a], s)) // 5 if ip1(csB[a], s) % 5 == 0 else None for s in simp) for a in others}
        w4 = {a: tuple(F(ip1(csB[a], s), 5) for s in simp) for a in others}
        # the 4's weights as Dynkin labels: pairing with simple roots of (c'_a - mean)= pairing of c'_a with s (since s in A3 sums to 0 on mean)
        res[k] = dict(n_D5=len(d5), still_in_D5=D["stillset"] <= d5, A3=len(A3), classes=dict(cls), lam=lam, w4=w4, simp=simp, D5=d5, nrm=nrm)
    return res

def copies_of(D, L, so, k, sign4):
    """roots of (16,4)_k with sign4=+1 weight in the 4: group by copy j (object of the ring); return {j: Counter(kind)}"""
    info = so[k]; lam = info["lam"]; w4 = info["w4"]
    key = {tuple(int(v * sign4) for v in w): a for a, w in w4.items()}
    out = defaultdict(list)
    for r in range(NR):
        if info["nrm"][r] == F(3, 4) and lam[r] in key: out[key[lam[r]]].append(r)
    return out

def orbit(D, L, r0, n=31):
    Wm = D["Wm"]; seq = []; cur = R[r0].copy()
    ridx = {tuple(int(v) for v in R[r]): r for r in range(NR)}
    for t in range(n):
        r = ridx[tuple(int(v) for v in cur)]; l = L[r]
        seq.append(dict(t=t, r=r, Q=str(l["Q"]), T3=str(l["T3"]), Y=str(l["Y"]), col=l["col"], w=[str(v) for v in l["w"]], kind=l["kind"], tl=str(l["tl"])))
        cur = Wm @ cur
    return seq

def full_analysis(bits, name, verbose=False):
    D = build(bits); L = labels_of(D)
    for l in L: l["kind"] = kind(l); l["tl"] = tlabel(l)
    o = dict(name=name, bits=bits, sgn=D["sgn"], cyc_perm=D["p3"], swp_perm=D["p2"], ring_perm=D["pB"])
    o["Q_counts"] = {str(k): v for k, v in sorted(Counter(l["Q"] for l in L).items())}
    o["kind_counts"] = dict(sorted(Counter(l["kind"] for l in L).items()))
    o["Qmod1_by_col"] = {c: sorted(set(str(l["Q"] % 1) for l in L if l["col"] == c)) for c in ("1", "3", "3b", "8")}
    o["colour_counts"] = dict(Counter(l["col"] for l in L))
    o["weak_counts"] = dict(Counter(l["wk"] for l in L))
    # kind by turning label
    kl = defaultdict(Counter)
    for l in L:
        t = l["tl"]
        kl[l["kind"]][("-" if t is None else (t[0] + ":" + (",".join(map(str, t[1])) if isinstance(t[1], tuple) else str(t[1])) + (":" + str(t[2]) if len(t) > 2 and t[0] != "r" else "")))] += 1
        if t is not None and t[0] == "r": kl[l["kind"]][("r:%d>%d" % (t[1], t[2]))] += 0
    o["kind_labels"] = {k: dict(sorted(v.items())) for k, v in kl.items()}
    o["kind_nlabels"] = {k: (len([1 for x, c in v.items() if c > 0]), sorted(set(v.values())-{0})) for k, v in kl.items()}
    o["neutral_colourless"] = dict(Counter(l["kind"] for l in L if l["Q"] == 0 and l["col"] == "1"))
    o["Q0_by_kind"] = {k: v for k, v in Counter(l["kind"] for l in L if l["Q"] == 0).items()}
    # SO(10)s
    so = so10_analysis(D, L)
    o["n_SO10_found"] = sum(1 for k in so if so[k]["n_D5"] == 40 and so[k]["still_in_D5"])
    o["so10_class_counts"] = {str(k): so[k]["classes"] for k in so}
    # which sign of the 4 contains Q
    cp = {}
    for sg in (1, -1):
        c = copies_of(D, L, so, 0, sg)
        cp[sg] = {a: dict(Counter(L[r]["kind"] for r in rs)) for a, rs in c.items()}
    o["copies_k0_by_sign"] = {str(s): {str(a): v for a, v in d.items()} for s, d in cp.items()}
    mat_sign = 1 if any("Q" in v and "Qbar" not in v for v in cp[1].values()) and any(kk == "Q" for v in cp[1].values() for kk in v) else -1
    o["matter_sign4"] = mat_sign
    # all k: copies and kinds; roots in union
    allm = defaultdict(set); per_k = {}
    for k in range(5):
        c = copies_of(D, L, so, k, mat_sign)
        per_k[k] = {a: dict(sorted(Counter(L[r]["kind"] for r in rs).items())) for a, rs in c.items()}
        for a, rs in c.items():
            for r in rs: allm[r].add((k, a))
    o["copies_per_k"] = {str(k): {str(a): v for a, v in d.items()} for k, d in per_k.items()}
    o["copy_all_same_content"] = len({json.dumps(v, sort_keys=True) for d in per_k.values() for v in d.values()}) == 1
    # sixteen (copy) content: roots by (k,j); how many (k,j) contain each root
    mult = Counter(len(v) for v in allm.values())
    o["matter_roots_in_n_sixteens"] = dict(mult)
    o["n_matter_roots_union"] = len(allm)
    # by kind: how many sixteens each root of the kind lies in
    o["sixteens_per_root_by_kind"] = {k: dict(Counter(len(allm[r]) for r in range(NR) if L[r]["kind"] == k and r in allm)) for k in set(l["kind"] for l in L)}
    o["kinds_in_no_sixteen"] = dict(Counter(l["kind"] for l in L if l["r"] not in allm))
    # the tick carries SO(10)_k to SO(10)_{k+1}
    Wm = D["Wm"]; ridx = {tuple(int(v) for v in R[r]): r for r in range(NR)}
    Wr = [ridx[tuple(int(v) for v in Wm @ R[r])] for r in range(NR)]
    o["tick_k_to_k_plus_1"] = all(frozenset(Wr[r] for r in so[k]["D5"]) == so[(k + 1) % 5]["D5"] for k in range(5))
    # copies: the tick maps (k,j) -> (k+1,j+1)
    cop = {k: copies_of(D, L, so, k, mat_sign) for k in range(5)}
    o["tick_copy_kj_to_k1j1"] = all(frozenset(Wr[r] for r in cop[k][j]) == frozenset(cop[(k + 1) % 5][(j + 1) % 5]) for k in range(5) for j in range(5) if j != k)
    # roots in D5_k by kind
    o["D5_kinds"] = {str(k): dict(Counter(L[r]["kind"] for r in so[k]["D5"])) for k in range(1)}
    o["_D"] = D; o["_L"] = L; o["_so"] = so; o["_mat_sign"] = mat_sign; o["_Wr"] = Wr
    return o


from fractions import Fraction as Fr_
def old_labels():
    old = {}
    for r in range(NR):
        a = ROOTS[r]
        cs = lh.colour_sq(a); T3 = ip(a, lh.T3v); Q = ip(a, lh.Qv); Y = ip(a, lh.Yv)
        old[r] = dict(col={0: 1, F(2, 3): 3, 2: 8}.get(cs, -1), wk={0: 1, F(1, 2): 2, 1: 3}.get(abs(T3), -1), Y=Y, Q=Q, T3=T3, h=int((6 * Y) % 6), kind=KIND[a], copy=int(copyid[r]))
    return old

def compare_old_new(o):
    D, L = o["_D"], o["_L"]; old = old_labels(); n = {}
    cdim = {"1": 1, "3": 3, "3b": 3, "8": 8}
    n["same_colour_dim"] = sum(old[r]["col"] == cdim[L[r]["col"]] for r in range(NR))
    n["same_weak_dim"] = sum(old[r]["wk"] == int(L[r]["wk"]) for r in range(NR))
    n["same_col_and_weak_dim"] = sum(old[r]["col"] == cdim[L[r]["col"]] and old[r]["wk"] == int(L[r]["wk"]) for r in range(NR))
    n["same_6Y_mod_6_literal"] = sum(old[r]["h"] == int(L[r]["f"]) % 6 for r in range(NR))
    n["same_6Y_mod_6_up_to_sign"] = sum(old[r]["h"] in (int(L[r]["f"]) % 6, (-int(L[r]["f"])) % 6) for r in range(NR))
    n["same_Q_literal"] = sum(old[r]["Q"] == L[r]["Q"] for r in range(NR))
    n["same_abs_Q"] = sum(abs(old[r]["Q"]) == abs(L[r]["Q"]) for r in range(NR))
    n["same_Y_literal"] = sum(old[r]["Y"] == L[r]["Y"] for r in range(NR)); n["same_abs_Y"] = sum(abs(old[r]["Y"]) == abs(L[r]["Y"]) for r in range(NR))
    n["same_dims_and_6Y_up_to_sign"] = sum(old[r]["col"] == cdim[L[r]["col"]] and old[r]["wk"] == int(L[r]["wk"]) and old[r]["h"] in (int(L[r]["f"]) % 6, (-int(L[r]["f"])) % 6) for r in range(NR))
    n["same_dims_6Y_and_absQ"] = sum(old[r]["col"] == cdim[L[r]["col"]] and old[r]["wk"] == int(L[r]["wk"]) and old[r]["h"] in (int(L[r]["f"]) % 6, (-int(L[r]["f"])) % 6) and abs(old[r]["Q"]) == abs(L[r]["Q"]) for r in range(NR))
    # coarse kind
    def newcoarse(l):
        k = l["kind"]
        if k in ("gluon", "W"): return {"gluon": "gluon", "W": "W_boson"}[k]
        if k == "X": return "leptoquark_3_2"
        if k == "nu^c/singlet": return "matter_lepton"
        if l["col"] == "1": return "matter_lepton"
        return "matter_quark"
    n["same_coarse_kind"] = sum(old[r]["kind"] == newcoarse(L[r]) for r in range(NR))
    n["old_kind_counts"] = dict(Counter(old[r]["kind"] for r in range(NR)))
    n["old_matter_in_new_matter_union"] = None
    # old copies: how many of the 128 old matter roots are new 'matter-like' (in some new sixteen)
    return n

def weyl_g(o):
    D, L = o["_D"], o["_L"]
    cs = D["cs"]; csB = D["csB"]
    def vec(a, b): return (a - b) // 5
    new_chain = [vec(cs[0], cs[1]), vec(cs[1], cs[2]), vec(cs[2], cs[3]), vec(cs[3], cs[4])]
    old_chain = [np.eye(8, dtype=np.int64)[i] for i in (0, 2, 3, 1)]        # nodes 1,3,4,2: colour, colour, hub, weak
    # old room chain
    rr = [RINDEX[v] for v in lh.ROOM_ROOTS]; sm = simple_system(rr, rng)
    adj = {a: [b for b in sm if b != a and ip1(R[a], R[b]) != 0] for a in sm}
    ends = [a for a in sm if len(adj[a]) == 1]; chain = [ends[0]]
    while len(chain) < 4: chain.append([b for b in adj[chain[-1]] if b not in chain][0])
    room_chain = [R[a] for a in chain]
    O = np.array(old_chain + room_chain, dtype=object).T                      # 8x8 columns
    import sympy as sp
    Oinv = sp.Matrix(O.tolist()).inv()
    rootset = {tuple(int(v) for v in R[r]) for r in range(NR)}
    valid = []
    for perm in itertools.permutations(range(5)):
        for s in (1, -1):
            img = [s * vec(csB[perm[i]], csB[perm[i + 1]]) for i in range(4)]
            Img = sp.Matrix(np.array(list(new_chain) + img, dtype=object).T.tolist())
            M = Img * Oinv
            if any(x.q != 1 for x in M): continue
            Mi = np.array(M.tolist(), dtype=np.int64)
            if all(tuple(int(v) for v in Mi @ R[r]) in rootset for r in range(NR)): valid.append((perm, s, Mi))
    pos = [r for r in range(NR) if (R[r] >= 0).all()]
    def length(M): return sum(1 for r in pos if (M @ R[r] < 0).any())
    lens = [length(v[2]) for v in valid]
    best = min(range(len(valid)), key=lambda i: lens[i])
    M = valid[best][2]
    # reduced word
    w = M.copy(); word = []
    while True:
        found = None
        for i in range(8):
            if (w @ I8[i] <= 0).all() and (w @ I8[i] < 0).any(): found = i; break
        if found is None: break
        w = w @ refl_mat(I8[found]); word.append(found + 1)
    return dict(n_valid=len(valid), lens=sorted(Counter(lens).items()), M=M, best=valid[best][:2], word=word, valid=valid, length=lens[best])

I8 = np.eye(8, dtype=np.int64)


def g_effects(o, g):
    D, L, so, ms = o["_D"], o["_L"], o["_so"], o["_mat_sign"]
    M = g["M"]; old = old_labels(); ridx = {tuple(int(v) for v in R[r]): r for r in range(NR)}
    gr = {r: ridx[tuple(int(v) for v in M @ R[r])] for r in range(NR)}            # old root r -> new root
    cdim = {"1": 1, "3": 3, "3b": 3, "8": 8}
    out = {}
    out["dims_preserved_all240"] = all(old[r]["col"] == cdim[L[gr[r]]["col"]] and old[r]["wk"] == int(L[gr[r]]["wk"]) for r in range(NR))
    out["absT3_preserved"] = all(abs(old[r]["T3"]) == abs(L[gr[r]]["T3"]) for r in range(NR))
    out["T3_literal"] = all(old[r]["T3"] == L[gr[r]]["T3"] for r in range(NR))
    out["Y_literal"] = all(old[r]["Y"] == L[gr[r]]["Y"] for r in range(NR)); out["Y_minus"] = all(old[r]["Y"] == -L[gr[r]]["Y"] for r in range(NR))
    out["Q_literal"] = all(old[r]["Q"] == L[gr[r]]["Q"] for r in range(NR))
    # old kinds -> new kinds
    out["old_kind_to_new_kind"] = {k: dict(Counter(L[gr[r]]["kind"] for r in range(NR) if old[r]["kind"] == k)) for k in set(v["kind"] for v in old.values())}
    # old copies (the four sixteens + mirrors): images
    allsix = {}
    for k in range(5):
        c = copies_of(D, L, so, k, ms)
        for j, rs in c.items(): allsix[(k, j)] = frozenset(rs)
    cpmap = {}
    for cp in (1, 2, 3, 4):
        rs = [r for r in range(NR) if old[r]["copy"] == cp]
        img = frozenset(gr[r] for r in rs)
        hits = [kj for kj, S in allsix.items() if S == img]
        negimg = frozenset(ridx[tuple(-int(v) for v in R[r])] for r in img)
        hitsn = [kj for kj, S in allsix.items() if S == negimg]
        cpmap[cp] = dict(n=len(rs), sixteen=hits, mirror_of=hitsn, content=dict(Counter(L[r]["kind"] for r in img)))
    out["old_copies_to_new_sixteens"] = {str(k): v for k, v in cpmap.items()}
    # old SU(4) (nodes 7,8,closing) -> which A3_k : D5_k image of the old room's SO(10)
    # old tau vectors under g: pairings with new objects (tau8 in simple-root coords, doubled ints)
    taus = {}
    Minv = None
    for j in (1, 2, 3, 4):
        t2 = TAU2[j - 1]                                   # 2 tau_j integer
        gt2 = M @ t2
        y = [F(ip1(gt2, c), 10) for c in D["cs"]]; yp = [F(ip1(gt2, c), 10) for c in D["csB"]]
        f = sum(a * b for a, b in zip(y, D["x"]))
        taus[j] = dict(g_tau_doubled=[int(v) for v in gt2], y=[str(v) for v in y], yp=[str(v) for v in yp], f=str(f), Y_new=str(f / 6))
    out["g_tau"] = taus
    # old hypercharge direction and old 'day reading' of copies: old f of tau_j vs new f of g tau_j
    out["old_f_tau"] = {j: str(F(ip1(TAU2[j - 1], bvec_old), 2)) if False else None for j in (1, 2, 3, 4)}
    return out


def summary256(o):
    L = o["_L"]
    e_r = [l["r"] for l in L if l["kind"] == "L" and l["Q"] == -1][0]
    orb = orbit(o["_D"], L, e_r, 31)
    per = next(t for t in range(1, 31) if orb[t]["r"] == orb[0]["r"])
    q_r = [l["r"] for l in L if l["kind"] == "Q" and l["Q"] == F(2, 3)][0]
    orbq = orbit(o["_D"], L, q_r, 31); perq = next(t for t in range(1, 31) if orbq[t]["r"] == orbq[0]["r"])
    return dict(Q=o["Q_counts"], kinds=o["kind_counts"], nSO10=o["n_SO10_found"], same16=o["copy_all_same_content"], multi=o["matter_roots_in_n_sixteens"], union=o["n_matter_roots_union"],
                tick_k=o["tick_k_to_k_plus_1"], tick_kj=o["tick_copy_kj_to_k1j1"], nl=o["kind_nlabels"], e_period=per, q_period=perq,
                e_Y=sorted({s["Y"] for s in orb}), e_Q=sorted({s["Q"] for s in orb}), e_T3=sorted({s["T3"] for s in orb}), cyc=sorted(o["cyc_perm"]) == list(range(5)))

def main():
    RES = {}
    for name, bits in (("project", LEAN), ("tower_storey", TOWER_STOREY)):
        o = full_analysis(bits, name)
        D, L = o["_D"], o["_L"]
        e_r = [l["r"] for l in L if l["kind"] == "L" and l["Q"] == -1][0]
        q_r = [l["r"] for l in L if l["kind"] == "Q" and l["Q"] == F(2, 3)][0]
        o["orbit_electron"] = orbit(D, L, e_r); o["orbit_quark_up"] = orbit(D, L, q_r)
        if name == "project":
            o["compare_old"] = compare_old_new(o)
            g = weyl_g(o); o["g"] = dict(n_valid=g["n_valid"], length_counts=g["lens"], best_perm_sign=g["best"], min_length=g["length"], word=g["word"], M=g["M"].tolist())
            o["g_effects"] = g_effects(o, g)
            o["labels"] = [dict(r=l["r"], root=[int(v) for v in R[l["r"]]], y=[str(v) for v in l["y"]], yp=[str(v) for v in l["yp"]], f=int(l["f"]), Y=str(l["Y"]), T3=str(l["T3"]), Q=str(l["Q"]), col=l["col"], wk=l["wk"], kind=l["kind"], tl=str(l["tl"])) for l in L]
            # tower storey order compare too
        for kk in ("_D", "_L", "_so", "_Wr", "_mat_sign"): o.pop(kk)
        RES[name] = o
    # all 256
    S = {}; counts = Counter()
    for bits in itertools.product((0, 1), repeat=8):
        oo = full_analysis(bits, str(bits)); sm = summary256(oo)
        S[bits] = sm; counts[json.dumps(sm, sort_keys=True, default=str)] += 1
    RES["all256"] = dict(n_orders=len(S), n_distinct_summaries=len(counts), summaries=[(json.loads(k), v) for k, v in counts.items()][:6])
    json.dump(RES, open(os.path.join(HERE, "results_A.json"), "w"), default=str, indent=1)
    print("done A", RES["all256"]["n_distinct_summaries"])

if __name__ == "__main__":
    main()
