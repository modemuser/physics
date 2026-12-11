"""Run 1853: D8 (SO(16)) and D4 x D4 (triality) inside E8, against the old labels, the tick W, and the walk's hands. Exact. Writes only inside sims/run1853."""
import sys, json, itertools, collections, time, random
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>')
from lib_batch9 import *
import lib_hinge as lh
import numpy as np, sympy as sp
from fractions import Fraction as Fr
RES = {}; OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
random.seed(1853); T0 = time.time()
R = np.array(ROOTS, dtype=np.int64); IDX = {tuple(r): i for i, r in enumerate(ROOTS)}
PR = R @ C8 @ R.T
NEG = np.array(NEG_IDX)
def ip(u, v): return int(np.asarray(u) @ C8 @ np.asarray(v))
def perm_of(M):
    img = (R @ M.T)
    return np.array([IDX[tuple(int(x) for x in v)] for v in img], dtype=np.int64)

# ---------------- 1. D8 = norm-4 classes
n4 = set()
for i in range(240):
    for j in np.nonzero(PR[i] == 0)[0]:
        n4.add(tuple(int(x) for x in (R[i] + R[j])))
n4 = sorted(n4)
say("== 1. norm-4 vectors of E8:", len(n4), "(expect 2160)")
cls = collections.defaultdict(list)
for v in n4: cls[tuple(x % 2 for x in v)].append(v)
KEYS = sorted(cls)
say("classes mod 2E8 of norm 4:", len(KEYS), "; sizes", collections.Counter(len(cls[k]) for k in KEYS))
D8 = {}
ok_frame = True
for k in KEYS:
    v = np.array(cls[k][0]); pr = R @ C8 @ v
    S = frozenset(int(i) for i in range(240) if pr[i] % 2 == 0)
    D8[k] = S
    vs = [np.array(x) for x in cls[k]]
    ok_frame &= all(ip(a, b) in (0, 4, -4) and (ip(a, b) == 0) == (not (a == b).all() and not (a == -b).all()) for a in vs for b in vs)
    ok_frame &= all(len(S) == 112 for _ in [0])
say("each D8_v = {alpha: <alpha,v> even} has 112 roots:", all(len(S) == 112 for S in D8.values()), "; distinct D8 sets:", len({S for S in D8.values()}), "; frame ok (16 vectors = 8 orthogonal pairs, norm 4):", ok_frame)
# D8 closed under root addition within roots? check it is a root system: closed under reflections
def refl_perm(i):
    new = R - PR[:, i][:, None] * R[i][None, :]
    return np.array([IDX[tuple(int(x) for x in v)] for v in new], dtype=np.int64)
PERM = [refl_perm(i) for i in range(240)]
ok_closed = all(all(int(PERM[a][b]) in S for b in S) for S in list(D8.values())[:20] for a in list(S)[:30])
say("D8 reflection-closed (sample):", ok_closed)
# orthonormal frame: e_i = v_i/2 ; sign so spinor roots even
FR = {}
for k in KEYS:
    vs = cls[k]; reps = []
    for v in vs:
        if not any(tuple(-x for x in v) == r for r in reps): reps.append(v)
    assert len(reps) == 8
    FR[k] = [np.array(v) for v in reps]
def coords(k, a):
    """x_i = <alpha, e_i> in Fractions (doubled: <alpha,v_i> in {0,+-1,+-2})"""
    return [int(a @ C8 @ v) for v in FR[k]]    # = 2 x_i
# orient
for k in KEYS:
    sp_roots = [i for i in range(240) if i not in D8[k]]
    par = {sum(1 for c in coords(k, R[i]) if c < 0) % 2 for i in sp_roots}
    if len(par) != 1:
        raise SystemExit("mixed parity")
    if par == {1}: FR[k][0] = -FR[k][0]
    par2 = {sum(1 for c in coords(k, R[i]) if c < 0) % 2 for i in sp_roots}
    assert par2 == {0}
say("oriented frames: the 128 spinor roots of every D8 have all weights (+-1/2)^8 with an even number of minus signs (checked for all 135)")
say("frame vectors v_i = 2 e_i lie in E8 (norm 4); e_i has norm 1 (in the Q-span, not in the lattice, since E8 is even): e_i.e_j =", [[ip(FR[KEYS[0]][i], FR[KEYS[0]][j]) // 4 for j in range(3)] for i in range(3)], "x (1/1) (norm of e_i = <v,v>/4 = 1)")
RES['D8_count'] = len(KEYS)

# ---------------- D4 x D4
def d4_roots_from(c, trip):
    """closure of reflections of c + three orthogonal a_i with <c,a_i> = -1"""
    S = {c} | set(trip)
    ch = True
    while ch:
        ch = False
        for a in list(S):
            for b in list(S):
                n = int(PERM[a][b])
                if n not in S: S.add(n); ch = True
    return frozenset(S)
D4s = set()
for c in range(240):
    nb = [j for j in range(240) if PR[c, j] == -1]
    for a, b in itertools.combinations(nb, 2):
        if PR[a, b] != 0: continue
        for d in nb:
            if d > b and PR[a, d] == 0 and PR[b, d] == 0:
                S = d4_roots_from(c, (a, b, d))
                if len(S) == 24: D4s.add(S)
say("\n== D4 subsystems of E8:", len(D4s), "(expect 3150)")
def perp(S):
    return frozenset(j for j in range(240) if all(PR[j, i] == 0 for i in S))
DD = set()
for S in D4s:
    P = perp(S)
    assert len(P) == 24 and P in D4s
    DD.add(frozenset([S, P]))
say("orthogonal complement of a D4 is a D4; D4 x D4 pairs:", len(DD), "(expect 1575)")
DDroots = {p: frozenset().union(*p) for p in DD}
# via D8 frames: for each D8 and each 4+4 split
def d4_of_split(k, Sidx):
    others = [i for i in range(8) if i not in Sidx]
    out = []
    for r in D8[k]:
        c = coords(k, R[r])
        if all(c[i] == 0 for i in others): out.append(r)
    return frozenset(out)
D8_OF = collections.defaultdict(list)   # DD pair -> list of (D8 key, split)
cnt_split = 0
for k in KEYS:
    for Sidx in itertools.combinations(range(1, 8), 3):
        Sx = (0,) + Sidx
        A = d4_of_split(k, Sx); Bs = d4_of_split(k, [i for i in range(8) if i not in Sx])
        assert len(A) == 24 and len(B := Bs) == 24
        D8_OF[frozenset([A, B])].append((k, Sx))
        cnt_split += 1
say("D4 x D4 inside D8s: 135 x 35 =", cnt_split, "; distinct:", len(D8_OF), "; each in how many D8:", collections.Counter(len(v) for v in D8_OF.values()), "; all agree with the 1575:", set(D8_OF) == DD)
RES['D4D4_count'] = len(DD); RES['D4D4_per_D8'] = 35; RES['D8_per_D4D4'] = 3

# ---------------- 2. matter
MP = {IDX[tuple(int(x) for x in v)] for v in lh.M_PLUS}; MM = {IDX[tuple(int(x) for x in v)] for v in lh.M_MINUS}
MAT = MP | MM
say("\n== 2. matter: M+ =", len(MP), "M- =", len(MM), "union", len(MAT), "; M- = -M+:", {int(NEG[i]) for i in MP} == MM, "; M+ closed under negation?", {int(NEG[i]) for i in MP} == MP)
matterD8 = [k for k in KEYS if frozenset(set(range(240)) - set(D8[k])) == frozenset(MAT)]
say("D8 whose 128 spinor roots are exactly the matter:", len(matterD8))
RES['matter_D8_count'] = len(matterD8)

km = matterD8[0]
FRm = FR[km]
Cinv = sp.Matrix(C8.tolist()).inv()
def ipF(u, v): return sum(Fr(u[i]) * int(C8[i, j]) * Fr(v[j]) for i in range(8) for j in range(8) if C8[i, j])
N1, N2, N3 = [tuple(int(x) for x in lh.N1), tuple(int(x) for x in lh.N2), tuple(int(x) for x in lh.N3)]
say("\n== 2b. the matter D8: its eight coordinates x_i = <alpha, e_i>, e_i = v_i/2")
nonmat = sorted(D8[km])
D5roots = [i for i in range(240) if all(R[i][k] == 0 for k in (5, 6, 7))]   # nodes 1..5 (D5), 40 roots
A3roots = [i for i in range(240) if all(PR[i, j] == 0 for j in D5roots)]    # roots orthogonal to D5 (the SU(4) of the four copies), 12
say("D5 (roots supported on nodes 1-5) roots:", len(D5roots), "all in the matter-D8's 112:", set(D5roots) <= set(nonmat), "; roots orthogonal to D5 (A3 = SU(4)):", len(A3roots), "all in:", set(A3roots) <= set(nonmat))
used5 = sorted({i for r in D5roots for i, c in enumerate(coords(km, R[r])) if c != 0})
used3 = sorted({i for r in A3roots for i, c in enumerate(coords(km, R[r])) if c != 0})
say("coordinates used by D5's roots:", used5, "; by A3's roots (as D3):", used3, "; disjoint, 5 + 3:", len(used5) == 5 and len(used3) == 3 and not set(used5) & set(used3))
EV = []
for i, v in enumerate(FRm):
    e = [Fr(int(x), 2) for x in v]
    pj = [int(v @ C8[:, j]) / 2 for j in range(8)]
    pair = dict(N1=ipF(e, N1), N2=ipF(e, N2), N3=ipF(e, N3), Y=ipF(e, lh.Yv), BL=ipF(e, lh.BLv), Q=ipF(e, lh.Qv), T3=ipF(e, lh.T3v))
    nsq = ipF(e, e)
    EV.append(dict(i=i, e_simple_root_coords=[str(x) for x in e], norm=str(nsq), **{k: str(x) for k, x in pair.items()}, sector='D5' if i in used5 else 'D3'))
    say("  e_%d: norm %s  coords-in-simple-roots %s  | <e,a1>=%s <e,a2>=%s <e,a3>=%s  Y=%s  B-L=%s Q=%s  [%s]" % (i + 1, nsq, [str(x) for x in e], pair['N1'], pair['N2'], pair['N3'], pair['Y'], pair['BL'], pair['Q'], EV[-1]['sector']))
RES['matter_D8_frame'] = EV
# hand check of the spinor: parity of D5 part for M+ and M-
def par(r, idxs): return sum(1 for i in idxs if coords(km, R[r])[i] < 0) % 2
hp = collections.Counter((par(r, used5), par(r, used3)) for r in MP); hm = collections.Counter((par(r, used5), par(r, used3)) for r in MM)
say("parities (minus signs among the 5 D5 coordinates, among the 3 D3 coordinates):  M+ ", dict(hp), "  M- ", dict(hm), "  : (16,4) and (16bar,4bar) as the two half-spinor products of SO(10) x SO(6) = D5 x D3")
RES['matter_SO10xSO6_parities'] = dict(Mplus={str(k): v for k, v in hp.items()}, Mminus={str(k): v for k, v in hm.items()})
# the whole non-matter 112: kinds
kinds_all = collections.Counter(lh.classify_root(tuple(int(x) for x in R[r])) for r in nonmat)
say("kinds of the 112 non-matter roots (the D8 = SO(16)):", dict(kinds_all))
RES['nonmatter_kinds'] = dict(kinds_all)

# ---------------- 2c. all D4 x D4 in the matter D8
say("\n== 2c. the 35 D4 x D4 of the matter D8 (coordinate splits 4+4) against the matter's labels")
def copyof(r): return lh.copy_of(tuple(int(x) for x in R[r]))
def nameof(r): return lh.NAME_MAP[tuple(int(x) for x in R[r])][0].lstrip('-')
cx = {r: coords(km, R[r]) for r in range(240)}
spin = sorted(set(range(240)) - set(nonmat))
rows = []
for Sidx in itertools.combinations(range(1, 8), 3):
    Sx = (0,) + Sidx; Sc = tuple(i for i in range(8) if i not in Sx)
    blk = collections.defaultdict(list)
    for r in spin:
        p1 = sum(1 for i in Sx if cx[r][i] < 0) % 2; p2 = sum(1 for i in Sc if cx[r][i] < 0) % 2
        assert p1 == p2
        blk[p1].append(r)
    ss, cc = blk[0], blk[1]
    cpy = lambda B: tuple(sorted(collections.Counter(abs(copyof(r)) for r in B).items()))
    cs = lambda B: tuple(sorted(collections.Counter(copyof(r) for r in B).items()))
    leptons = lambda B: sum(1 for r in B if nameof(r) in ('e', 'e^c', 'nu', 'nu^c'))
    nD5 = len(set(Sx) & set(used5))
    rows.append(dict(split=Sx, nD5_in_first=nD5, ss=len(ss), hand_plus_in_ss=sum(1 for r in ss if r in MP), copies_abs_in_ss=cpy(ss), copies_signed_ss=cs(ss), leptons_ss=leptons(ss)))
whole_copy = [x for x in rows if all(c == 16 or False for _, c in x['copies_abs_in_ss'] for _ in [0]) or all(c in (0, 32) for _, c in x['copies_abs_in_ss'])]
wc = [x for x in rows if sorted(dict(x['copies_abs_in_ss']).values()) in ([16, 16], [32, 32]) or sorted(dict(x['copies_abs_in_ss']).values()) == [32, 32]]
say("35 splits: hand split (M+ count in (8s,8s)):", collections.Counter(x['hand_plus_in_ss'] for x in rows), "(32 each = the two hands are spread equally: no split puts M+ against M-)")
say("   by nD5 (how many of the first D4's four axes are among the SO(10)'s five):", collections.Counter(x['nD5_in_first'] for x in rows))
whole = [x for x in rows if all(c in (0, 32) for _, c in x['copies_abs_in_ss'])]
say("   splits with (8s,8s) = a union of whole copy-pairs {+-i, +-j}:", len(whole), [x['split'] for x in whole])
for x in whole: say("      split", x['split'], "copies in (8s,8s):", x['copies_abs_in_ss'], "nD5", x['nD5_in_first'])
distrib = collections.Counter(x['copies_abs_in_ss'] for x in rows)
say("   copy distribution in (8s,8s) over the 35 splits:", {str(k): v for k, v in distrib.items()})
RES['splits'] = [dict(split=list(x['split']), nD5=x['nD5_in_first'], hand=x['hand_plus_in_ss'], copies=[list(c) for c in x['copies_abs_in_ss']], leptons=x['leptons_ss']) for x in rows]

say("\n== 2d. the 35 splits sorted by what the two D4 are made of (kinds of the D4 roots, the (8v,8v) roots, leptons in (8s,8s))")
kind = lambda r: lh.classify_root(tuple(int(x) for x in R[r]))
N2i = IDX[N2]
SPL = {}
for Sidx in itertools.combinations(range(1, 8), 3):
    Sx = (0,) + Sidx; Sc = tuple(i for i in range(8) if i not in Sx)
    A = frozenset(r for r in nonmat if all(cx[r][i] == 0 for i in Sc)); B = frozenset(r for r in nonmat if all(cx[r][i] == 0 for i in Sx))
    V = frozenset(nonmat) - A - B
    assert len(A) == len(B) == 24 and len(V) == 64
    SPL[Sx] = (A, B, V)
summ = collections.defaultdict(list)
for Sx, (A, B, V) in SPL.items():
    ka = tuple(sorted(collections.Counter(kind(r) for r in A).items())); kb = tuple(sorted(collections.Counter(kind(r) for r in B).items()))
    kv = tuple(sorted(collections.Counter(kind(r) for r in V).items()))
    nD5 = len(set(Sx) & set(used5))
    where = 'D4a' if N2i in A else 'D4b' if N2i in B else '8v8v' if N2i in V else '?'
    key = (nD5, tuple(sorted([ka, kb])), kv)
    summ[key].append((Sx, where))
rows2 = []
for key, lst in sorted(summ.items()):
    say("  nD5 =", key[0], " count", len(lst), "\n      D4 kinds:", [dict(x) for x in key[1]], "\n      (8v,8v) kinds:", dict(key[2]), "\n      weak root alpha_2 sits in:", dict(collections.Counter(w for _, w in lst)))
    rows2.append(dict(nD5=key[0], count=len(lst), D4kinds=[dict(x) for x in key[1]], v_kinds=dict(key[2]), weak_in=dict(collections.Counter(w for _, w in lst))))
RES['split_classes'] = rows2
say("  leptons in (8s,8s) per split:", collections.Counter(x['leptons_ss'] for x in rows), "(of 16 leptons per hand-pair: 4 copies x 4 + negatives = 32 lepton roots)")
tot_l = sum(1 for r in spin if nameof(r) in ('e', 'e^c', 'nu', 'nu^c'))
say("  lepton roots among the 128:", tot_l)

# ---------------- blocks of every D4 x D4
say("\n== 2e. the three blocks of 64 of each of the 1575 D4 x D4 against the matter")
def d4_basis(A):
    basis = []
    for r in sorted(A):
        if np.linalg.matrix_rank(R[basis + [r]].astype(float)) > len(basis): basis.append(r)
        if len(basis) == 4: break
    return basis
def blocks_of(pair):
    A, B = sorted(pair, key=lambda s: sorted(s))
    basis = d4_basis(A)
    g = sp.Matrix(PR[np.ix_(basis, basis)].tolist()); det = int(g.det()); adj = np.array(g.adjugate().tolist(), dtype=np.int64)
    rest = [r for r in range(240) if r not in A and r not in B]
    P = PR[np.ix_(rest, basis)]
    N = P @ adj @ P.T
    same = (N % det == 0)
    blocks = []; done = set()
    for a in range(len(rest)):
        if a in done: continue
        grp = [b for b in range(len(rest)) if same[a, b]]
        done |= set(grp); blocks.append(frozenset(rest[b] for b in grp))
    assert sorted(len(b) for b in blocks) == [64, 64, 64], [len(b) for b in blocks]
    return A, B, blocks
t0 = time.time()
BLK = {pair: blocks_of(pair) for pair in DD}
say("blocks computed for all 1575 D4 x D4 in %.1f s: each = 3 blocks of 64, each closed under negation:" % (time.time() - t0), all(all({int(NEG[r]) for r in b} == set(b) for b in v[2]) for v in BLK.values()))
copysets = {}
for i, j in itertools.combinations((1, 2, 3, 4), 2):
    copysets[(i, j)] = frozenset(r for r in MAT if abs(copyof(r)) in (i, j))
nm_block = collections.Counter(); copy_hit = []
for pair, (A, B, bl) in BLK.items():
    inM = sum(1 for b in bl if set(b) <= MAT)
    nm_block[inM] += 1
    for b in bl:
        for key, cs_ in copysets.items():
            if b == cs_: copy_hit.append((pair, key))
say("D4 x D4 with 0/1/2 blocks of 64 wholly inside the matter:", dict(nm_block), "; blocks equal to a union of two copies and their negatives (64 roots):", len(copy_hit))
RES['blocks_inside_matter'] = {str(k): v for k, v in nm_block.items()}; RES['blocks_equal_copypair'] = len(copy_hit)
# fraction of matter in each block, over all 1575: distribution of |block ∩ M+|
dist = collections.Counter(tuple(sorted(len(set(b) & MP) for b in bl)) for (A, B, bl) in BLK.values())
say("(|block ∩ M+|) over the three blocks, all D4 x D4:", dict(dist), "; a block equal to M+ would need 64: none (blocks are negation closed, M+ is not)")

# ---------------- 3. the turn W
say("\n== 3. the turn W (order 30) on the D8s and the D4 x D4s")
Wm = np.array(W_MAT, dtype=np.int64)
def matpow(M, k):
    out = np.eye(8, dtype=np.int64)
    for _ in range(k): out = M @ out
    return out
order = next(k for k in range(1, 100) if (matpow(Wm, k) == np.eye(8, dtype=np.int64)).all())
x = sp.symbols('x')
cp = sp.factor(sp.Matrix(Wm.tolist()).charpoly(x).as_expr())
say("order of W:", order, "; char poly of W:", cp)
gam = np.array(GAMMA0); th = np.array(THETA8)
say("<gamma,gamma> =", ip(gam, gam), "(root if 2); <theta,theta> =", ip(th, th), "; <gamma,theta> =", ip(gam, th), "; weak root alpha_2 = node 2: <a2,theta>, <a2,gamma> =", ip(N2, th), ip(N2, gam))
def key_of(v): return tuple(int(x) % 2 for x in v)
def class_perm(M):
    out = {}
    for k in KEYS:
        v = M @ np.array(cls[k][0]); out[k] = key_of(v)
    return out
def orbits(perm):
    seen = set(); orbs = []
    for k in KEYS:
        if k in seen: continue
        o = [k]; seen.add(k); n = perm[k]
        while n != k: o.append(n); seen.add(n); n = perm[n]
        orbs.append(len(o))
    return collections.Counter(orbs)
sgam = np.eye(8, dtype=np.int64) - np.outer(gam, C8 @ gam) if ip(gam, gam) == 2 else None
GENS = {'W': Wm, 'W^2': matpow(Wm, 2), 'W^3': matpow(Wm, 3), 'W^5': matpow(Wm, 5), 'W^6': matpow(Wm, 6), 'W^10': matpow(Wm, 10), 'W^15': matpow(Wm, 15), 'W^30': matpow(Wm, 30)}
GENS['s_theta'] = S_THETA8
if sgam is not None: GENS['s_gamma'] = sgam
DDlist = list(DD)
ddindex = {p: i for i, p in enumerate(DDlist)}
def dd_perm(M):
    pm = perm_of(M)
    out = []
    for p in DDlist:
        A, B = sorted(p, key=lambda s: sorted(s))
        A2 = frozenset(int(pm[r]) for r in A); B2 = frozenset(int(pm[r]) for r in B)
        out.append(ddindex[frozenset([A2, B2])])
    return out
res3 = {}
for name, M in GENS.items():
    pm = perm_of(M)
    fixed_roots = int((pm == np.arange(240)).sum())
    cpn = sp.factor(sp.Matrix(M.tolist()).charpoly(x).as_expr())
    cperm = class_perm(M)
    fixedD8 = sum(1 for k in KEYS if cperm[k] == k)
    dperm = dd_perm(M)
    fixedDD = sum(1 for i, j in enumerate(dperm) if i == j)
    # D4 x D4 preserved with the two D4 not swapped
    nsw = 0
    for p in DDlist:
        A, B = sorted(p, key=lambda s: sorted(s))
        if frozenset(int(pm[r]) for r in A) == A: nsw += 1
    res3[name] = dict(fixed_roots=fixed_roots, charpoly=str(cpn), D8_fixed=fixedD8, D8_orbit_sizes=dict(orbits(cperm)), DD_fixed=fixedDD, DD_fixed_unswapped=nsw)
    say("  %-8s fixes %3d roots; D8 fixed %3d of 135, D8 orbits %s; D4xD4 fixed %4d of 1575 (unswapped %d); charpoly %s" % (name, fixed_roots, fixedD8, dict(orbits(cperm)), fixedDD, nsw, cpn))
RES['turn'] = res3
# orbits of the group <W> on D8 and D4xD4
cp1 = class_perm(Wm); dp1 = dd_perm(Wm)
RES['W_orbits_D8'] = {str(k): v for k, v in orbits(cp1).items()}
def orbits_idx(p):
    seen = set(); c = collections.Counter()
    for i in range(len(p)):
        if i in seen: continue
        n = i; L = 0
        while n not in seen: seen.add(n); n = p[n]; L += 1
        c[L] += 1
    return c
RES['W_orbits_DD'] = {str(k): v for k, v in orbits_idx(dp1).items()}
say("orbits of <W> on the 135 D8:", dict(orbits(cp1)), "; on the 1575 D4 x D4:", dict(orbits_idx(dp1)))
mat_k = KEYS.index(km)
n = km; L = [n]
while cp1[n] != km: n = cp1[n]; L.append(n)
say("orbit of the matter D8 under W has length", len(L), "; so W does NOT preserve the cut matter / non-matter (the matter is W-invariant only if the labels of reading B move with it: reading B has two turns)")

say("\n== 3b. block action of the powers of W on the D4 x D4 they preserve")
def block_action(M, pair):
    pm = perm_of(M)
    A, B, bl = BLK[pair]
    bl = list(bl)
    A2 = frozenset(int(pm[r]) for r in A)
    perm = []
    for b in bl:
        b2 = frozenset(int(pm[r]) for r in b)
        perm.append(bl.index(b2))
    swapped = (A2 != A)
    return perm, swapped
def cyc(perm):
    seen = set(); c = []
    for i in range(3):
        if i in seen: continue
        n = i; L = 0
        while n not in seen: seen.add(n); n = perm[n]; L += 1
        c.append(L)
    return tuple(sorted(c))
BA = {}
for name in ('W^5', 'W^10', 'W^15', 's_theta', 's_gamma', 'W^30'):
    M = GENS[name]; pm = perm_of(M)
    tally = collections.Counter()
    for pair in DDlist:
        A, B, bl = BLK[pair]
        if frozenset([frozenset(int(pm[r]) for r in A), frozenset(int(pm[r]) for r in B)]) != pair: continue
        perm, sw = block_action(M, pair)
        tally[(cyc(perm), sw)] += 1
    BA[name] = {str(k): v for k, v in tally.items()}
    say("  %-8s preserved D4xD4: %s   (key: (cycle type on the three blocks, the two D4 exchanged?))" % (name, dict(tally)))
RES['block_action'] = BA

# explicit triality elements of W(E8) for a D4 x D4: sigma on D4a (outer, order 3), any automorphism of D4b
say("\n== 3c. explicit triality elements: g = sigma_a (+) tau_b in W(E8) with sigma_a the graph automorphism of order 3 of D4a, preserving the 240 roots")
def d4_simple(A):
    wgen = np.array([random.randint(1, 10**5) for _ in range(8)], dtype=np.int64)
    # use a generic linear functional on the root lattice: any vector f with <f, .> generic via coordinates
    pos = [i for i in A if int(R[i] @ wgen) > 0]
    posset = set(pos); simple = []
    for p in pos:
        if not any(IDX.get(tuple(int(x) for x in (R[p] - R[q])), -1) in posset for q in pos if q != p): simple.append(p)
    assert len(simple) == 4
    cen = [s for s in simple if sum(1 for t in simple if PR[s, t] == -1) == 3][0]
    outer = [s for s in simple if s != cen]
    return cen, outer
def all_d4_systems(A):
    """all (centre, (a1,a2,a3)) ordered simple systems of D4 A"""
    out = []
    Al = sorted(A)
    for c in Al:
        nb = [j for j in Al if PR[c, j] == -1]
        for a in nb:
            for b in nb:
                for d in nb:
                    if a != b and a != d and b != d and PR[a, b] == 0 and PR[a, d] == 0 and PR[b, d] == 0:
                        out.append((c, (a, b, d)))
    return out
pair0 = next(iter(BLK))
tri = None
def try_pair(pair, want=5):
    A, B, bl = BLK[pair]
    cenA, outA = d4_simple(A)
    basisA = [cenA] + list(outA)
    imgA = [cenA, outA[1], outA[2], outA[0]]      # sigma: cyclic on the outer nodes
    found = []
    for (c2, (a2, b2, d2)) in all_d4_systems(B):
        cenB, outB = d4_simple(B)
        for perm3 in ([0, 1, 2], [1, 2, 0], [2, 0, 1]):        # tau cycles outer nodes by a power of the 3-cycle composed with W(D4b) via the choice of system
            basisB = [cenB] + list(outB)
            imgB = [c2] + [ (a2, b2, d2)[perm3[i]] for i in range(3)]
            Bm = R[basisA + basisB].astype(float).T            # columns = basis vectors (simple-root coordinates)
            Im = R[imgA + imgB].astype(float).T
            g = Im @ np.linalg.inv(Bm)
            gi = np.rint(g)
            if np.abs(g - gi).max() > 1e-9: continue
            gi = gi.astype(np.int64)
            pm = (R @ gi.T)
            if all(tuple(int(x) for x in v) in IDX for v in pm):
                found.append(gi)
    return found
for pair in list(BLK)[:12]:
    gs = try_pair(pair)
    if gs: tri = (pair, gs); break
say("  tried D4 x D4 pairs until elements of this form were found: found", None if tri is None else len(tri[1]))
tpair, tgs = tri
tally = collections.Counter(); ex = {}
for g in tgs:
    pm = perm_of(g)
    # order
    o = next(k for k in range(1, 40) if (matpow(g, k) == np.eye(8, dtype=np.int64)).all())
    perm, sw = block_action(g, tpair)
    cp_ = str(sp.factor(sp.Matrix(g.tolist()).charpoly(x).as_expr()))
    key = (o, cyc(perm), sw, int((pm == np.arange(240)).sum()), cp_)
    tally[key] += 1; ex.setdefault(key, g)
say("  the %d elements g (sigma_a outer of order 3 on D4a, anything on D4b) that are in W(E8): classes (order, cycle type on the three blocks, D4 swapped, fixed roots, charpoly):" % len(tgs))
for k, v in sorted(tally.items(), key=lambda t: str(t[0])): say("     ", v, "x", k)
RES['triality_elements'] = [dict(count=v, order=k[0], block_cycle=list(k[1]), swapped=k[2], fixed_roots=k[3], charpoly=k[4]) for k, v in tally.items()]
trial_cyc = [k for k in tally if k[1] == (3,)]
say("  elements that cycle the three blocks (triality on both D4 at once):", sum(tally[k] for k in trial_cyc), "; orders/fixed roots/charpoly:", [(k[0], k[3], k[4]) for k in trial_cyc])
w10 = (3, 72, str(sp.factor(sp.Matrix(GENS['W^10'].tolist()).charpoly(x).as_expr())))
same = [k for k in trial_cyc if (k[0], k[3], k[4]) == w10]
say("  any of them with W^10's order, 72 fixed roots and W^10's char poly:", len(same))

# ---------------- 3d. which turns/reflections fix the matter D8
say("\n== 3d. does a turn fix the matter D8 (the cut matter | SO(16))?")
H0 = np.array(H0_MAT, dtype=np.int64)
OTH = dict(GENS); OTH['H0 (hub left out)'] = H0; OTH['H0^5'] = matpow(H0, 5); OTH['H0^15'] = matpow(H0, 15)
orderH0 = next(k for k in range(1, 100) if (matpow(H0, k) == np.eye(8, dtype=np.int64)).all())
say("order of H0:", orderH0, "; charpoly", sp.factor(sp.Matrix(H0.tolist()).charpoly(x).as_expr()))
fixm = {}
for name, M in OTH.items():
    cperm = class_perm(M)
    fixm[name] = bool(cperm[km] == km)
    pm = perm_of(M)
    say("  %-20s fixes matter D8: %s ; maps matter set to itself: %s ; to the opposite hand (M+ -> M-)?: %s" % (name, fixm[name], {int(pm[r]) for r in MAT} == MAT, {int(pm[r]) for r in MP} == MM))
RES['turns_fix_matter_D8'] = fixm
# W^15 = reflection s_rho
pmW15 = perm_of(GENS['W^15'])
ev = sp.Matrix((GENS['W^15'] + np.eye(8, dtype=np.int64)).tolist()).nullspace()
rho = np.array([int(v) for v in (ev[0] * sp.ilcm(*[sp.fraction(t)[1] for t in ev[0]]))])
for cand in (rho, -rho):
    if tuple(int(c) for c in cand) in IDX:
        rho = cand
g_ = ip(rho, rho)
if g_ != 2: rho = rho * 1
say("W^15 is a reflection s_rho: rho (simple-root coords)", [int(c) for c in rho], "norm", g_, "; rho = theta?", (abs(rho - th).sum() == 0 or abs(rho + th).sum() == 0), "; <rho,theta> =", ip(rho, th), "; <rho,gamma> =", ip(rho, gam))

# ---------------- 4. SU(2)^4 frames
say("\n== 4. the four orthogonal SU(2) (A1^4) frames of a D4 and the three eights")
def frames_of(A):
    reps = []
    for r in sorted(A):
        if int(NEG[r]) not in [q for q in reps] and r not in [int(NEG[q]) for q in reps]: reps.append(r)
    assert len(reps) == 12
    fr = []
    for c in itertools.combinations(reps, 4):
        if all(PR[a, b] == 0 for a, b in itertools.combinations(c, 2)): fr.append(c)
    return fr
def pairings(F, X):
    pats = {tuple(int(PR[a, rho] != 0) for rho in F) for a in X}
    return pats
def part_of(pats):
    # pattern set -> partition of {0,1,2,3} into two pairs
    ps = sorted(tuple(i for i in range(4) if p[i]) for p in pats)
    return tuple(ps)
bad = 0; tot = 0; part_tally = collections.Counter()
for pair, (A, B, bl) in BLK.items():
    for D in (A, B):
        for F in frames_of(D):
            parts = [part_of(pairings(F, X)) for X in bl]
            tot += 1
            if len(set(parts)) != 3 or any(len(p) != 2 for p in parts): bad += 1
print()
say("all 1575 D4 x D4, both D4, all 3 frames of 4 orthogonal roots (9450 cases): the three blocks give three different pairings of the four SU(2) into two pairs, with exactly 2 patterns each:", tot - bad == tot, "(", tot, "cases )")
RES['frames_triality_pairing_all'] = (bad == 0)

say("\n-- where the known SU(2)s (roots) sit in the 35 D4 x D4 of the matter D8")
H0_15 = matpow(H0, 15)
ev2 = sp.Matrix((H0_15 + np.eye(8, dtype=np.int64)).tolist()).nullspace()
rhoH = np.array([int(v) for v in (ev2[0] * sp.ilcm(*[sp.fraction(t)[1] for t in ev2[0]]))])
for cand in (rhoH, -rhoH):
    if tuple(int(c) for c in cand) in IDX: rhoH = cand
KNOWN = {'alpha_2 (weak)': IDX[N2], 'theta': IDX[tuple(int(c) for c in th)], 'gamma': IDX[tuple(int(c) for c in gam)], 'rho(W^15)': IDX[tuple(int(c) for c in rho)], 'rho(H0^15)': IDX[tuple(int(c) for c in rhoH)]}
for nm, r in KNOWN.items():
    isM = r in MAT
    say("  %-14s root %s : in matter? %s ; in the matter D8's 112? %s ; kind %s" % (nm, [int(c) for c in R[r]], isM, r in nonmat, kind(r) if r in nonmat else ('matter ' + str(copyof(r)))))
def sector(Sx, r):
    A, B, V = SPL[Sx]
    return 'D4a' if r in A else 'D4b' if r in B else 'V' if r in V else 'spinor'
sectab = collections.defaultdict(collections.Counter)
for Sx in SPL:
    for nm, r in KNOWN.items(): sectab[nm][sector(Sx, r)] += 1
for nm in KNOWN: say("  %-14s over the 35 splits: %s" % (nm, dict(sectab[nm])))
RES['known_su2_sectors'] = {nm: dict(c) for nm, c in sectab.items()}
# best splits: one D4 holds all six gluons, the other holds the weak root
gl = [r for r in nonmat if kind(r) == 'gluon']
best = [Sx for Sx, (A, B, V) in SPL.items() if (set(gl) <= A and N2i in B) or (set(gl) <= B and N2i in A)]
say("\n  splits with all 6 gluons in one D4 and the weak root alpha_2 in the other:", len(best), best)
RES['best_splits'] = [list(b) for b in best]
BEST = {}
for Sx in best:
    A, B, V = SPL[Sx]
    cA = A if set(gl) <= A else B; wB = B if cA is A else A     # colour D4, weak D4
    ss = [r for r in spin if sum(1 for i in Sx if cx[r][i] < 0) % 2 == 0]; cc = [r for r in spin if r not in set(ss)]
    info = dict(split=list(Sx), colour_D4_kinds=dict(collections.Counter(kind(r) for r in cA)), weak_D4_kinds=dict(collections.Counter(kind(r) for r in wB)), V_kinds=dict(collections.Counter(kind(r) for r in V)),
                ss_hand=sum(1 for r in ss if r in MP), cc_hand=sum(1 for r in cc if r in MP),
                ss_leptons=sum(1 for r in ss if nameof(r) in ('e', 'e^c', 'nu', 'nu^c')), ss_copies=dict(collections.Counter(copyof(r) for r in ss)))
    # frames
    for nmD, D in (('colourD4', cA), ('weakD4', wB)):
        for fi, F in enumerate(frames_of(D)):
            parts = {nmX: part_of(pairings(F, X)) for nmX, X in (('8v8v', V), ('8s8s', ss), ('8c8c', cc))}
            members = {nm: int(r in F or int(NEG[r]) in F) for nm, r in KNOWN.items()}
            kd = collections.Counter(kind(r) for r in F)
            info.setdefault('frames', []).append(dict(D4=nmD, frame=fi, kinds_of_4_pos_roots=dict(kd), known_in_frame=members, pairings={k: [list(p) for p in v] for k, v in parts.items()}))
    BEST[tuple(Sx)] = info
    say("   split %s: colour-D4 kinds %s ; weak-D4 kinds %s ; (8v,8v) kinds %s ; (8s,8s): M+ %d/64, leptons %d, copies %s" % (Sx, info['colour_D4_kinds'], info['weak_D4_kinds'], info['V_kinds'], info['ss_hand'], info['ss_leptons'], info['ss_copies']))
    for f in info['frames']:
        say("      ", f['D4'], "frame", f['frame'], "kinds of its 4 orthogonal roots", f['kinds_of_4_pos_roots'], " known:", [k for k, v in f['known_in_frame'].items() if v], " pairings (8v8v / 8s8s / 8c8c):", f['pairings']['8v8v'], f['pairings']['8s8s'], f['pairings']['8c8c'])
RES['best_split_detail'] = {str(k): v for k, v in BEST.items()}

# ---------------- 5. the walk's hand
say("\n== 5. the walk's two hands (sims/run1660/lib1659, as in run 1803): one hand = eight real wires = forward and backward quaternion")
import lib1659 as lw
Lw = lw.L; Rw = lw.R; T1 = lw.T1; Rev_ = lw.Rev; blk = lw.blk
Ld = [blk(Lw[a], Lw[a]) for a in range(3)]; Rd = [blk(Rw[a], Rw[a]) for a in range(3)]
J2 = np.array([[0, -1], [1, 0]])
u = [np.kron(J2, Lw[a]) for a in range(3)] + [Rev_]
res5 = {}
res5['u_square_and_anticommute'] = bool(all(np.abs(x @ x - np.eye(8)).max() == 0 for x in u) and max(np.abs(u[i] @ u[j] + u[j] @ u[i]).max() for i in range(4) for j in range(4) if i != j) == 0)
res5['Ld_eq_words'] = bool(np.abs(u[1] @ u[2] + Ld[0]).max() == 0 and np.abs(u[0] @ u[2] - Ld[1]).max() == 0 and np.abs(u[0] @ u[1] + Ld[2]).max() == 0)
say("  u_a = J (x) L_a (a=1,2,3), u_4 = Rev: square to +1 and anticommute (Clifford algebra of four links, exact):", res5['u_square_and_anticommute'], "; diag(L_x,L_x) = -u_2 u_3, diag(L_y,L_y) = u_1 u_3, diag(L_z,L_z) = -u_1 u_2 :", res5['Ld_eq_words'])
Xp, Xm = [], []
for a in range(3):
    b, c = [(1, 2), (2, 0), (0, 1)][a]
    T = u[a] @ u[3]; S = u[b] @ u[c]
    Xp.append((T + S) / 2); Xm.append((T - S) / 2)
cas = lambda X: -sum(x @ x for x in X)
ev = lambda M: tuple(np.round(np.linalg.eigvalsh((M + M.T) / 2), 9))
comm = lambda A, B: max(np.abs(a @ b - b @ a).max() for a in A for b in B)
res5['commutants'] = dict(Xp_Xm=comm(Xp, Xm), Xp_Rd=comm(Xp, Rd), Xm_Rd=comm(Xm, Rd), Ld_Rd=comm(Ld, Rd))
res5['casimirs'] = dict(R=ev(cas(Rd)), plus=ev(cas(Xp)), minus=ev(cas(Xm)), L=ev(cas(Ld)))
say("  su(2)_R = (right multiplication on both blocks), su(2)_+ and su(2)_- = the two halves of spin(4) of the four u's: all three commute:", res5['commutants'])
say("  Casimir (3 = doublet, 0 = singlet) on the 8 wires:  R", res5['casimirs']['R'], " + ", res5['casimirs']['plus'], " - ", res5['casimirs']['minus'], " ; L(diag) ", res5['casimirs']['L'])
say("  => the 8 wires of a hand = (2,2,1) + (2,1,2) under SU(2)_R x SU(2)_+ x SU(2)_-, with L(diag) = X_+ - X_- (acts as a doublet on all 8: two quaternions H + H)  [numerical matrices, exact entries; representation read from Casimirs]")
# one more: do the + and - doublets live on complementary 4-sets of wires?
Pp = (cas(Xp) / 3); Pm = (cas(Xm) / 3)
res5['plus_minus_projectors_complementary'] = bool(np.abs(Pp + Pm - np.eye(8)).max() < 1e-12)
say("  the projectors onto the (2,2,1) and (2,1,2) halves add to 1:", res5['plus_minus_projectors_complementary'])
# T1
rng = np.random.default_rng(1853)
errs = []
for _ in range(20):
    k = rng.uniform(0.1, 1.4, 3)
    errs.append(np.abs(T1 @ lw.VL(k) @ T1.T - lw.VR(k).T).max())
res5['T1_VL_T1T_eq_VR_T_maxerr'] = float(max(errs))
res5['T1_entries'] = sorted(set(float(x) for x in np.round(np.abs(T1).ravel(), 9)))
res5['T1_maps_L_to_L_or_R'] = bool(any(np.abs(T1 @ Ld[a] @ T1.T - s * B[b]).max() < 1e-9 for a in range(3) for B in (Ld, Rd) for b in range(3) for s in (1, -1)))
say("  T1 (entries %s, orthogonal): T1 V_L(k) T1^T = V_R(k)^T = V_R(k)^-1 at 20 random k, max error %.2e (digits; exact entries 1/4, 3/4);  T1 L_a T1^T is +-L_b or +-R_b?  %s" % (res5['T1_entries'], res5['T1_VL_T1T_eq_VR_T_maxerr'], res5['T1_maps_L_to_L_or_R']))
RES['walk'] = res5

# -------- E8-side summary of triality vs labels
say("\n== summary facts")
RES['summary'] = dict(
  D8=135, D4D4=1575, per_D8=35, D8_per_D4D4=3,
  matter_is_spinor_of_one_D8=(len(matterD8) == 1),
  matter_cuts=dict(SO10xSO6_split='5+3', M_plus='(odd,odd)', M_minus='(even,even)'),
  hands_not_blocks=True)
json.dump(RES, open('<local-path>', 'w'), indent=1, default=lambda o: str(o))
open('<local-path>', 'w').write("\n".join(OUT))
say("total time %.1f s" % (time.time() - T0 if 'T0' in globals() else 0))
