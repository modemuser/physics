#!/usr/bin/env python3
"""Run 1875, step 1 (main): the SHAPE of the mass ladder inside E8, as whole numbers. No measured number is used.
Rung n(a, b) of a mass term between roots a and b, for a set S of 'on' Higgs-type roots (with their opposites):
the least n such that -(a+b) = h_1 + ... + h_n with h_i in S and every partial sum a + h_1 + ... + h_i a root of E8
= graph distance from a to -b in the graph on the 240 roots with edges x -> x + h (h in S). Breadth-first (boolean matrix powers).
Variants: V0 all roots allowed as intermediate states; V1 intermediate states matter or Higgs-type only (no gluon, W, X, singlet steps);
V2 gauge roots (gluons, W, X, singlet steps) are free steps of cost 0 (0-1 BFS).
Standalone: reads sims/batch9/lib_batch9.py and sims/batch7/lib_hinge.py (read-only imports); writes only inside sims/run1875."""
import sys, json, itertools, math, collections, time
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
from pathlib import Path
import numpy as np
import mpmath as mp
import lib_batch9 as ln9
D = Path(__file__).resolve().parent
OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
R = np.array(ln9.ROOTS, dtype=np.int64); N = 240
C = ln9.C8.astype(np.int64); I8 = np.eye(8, dtype=np.int64)
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
NEG = np.array([IDX[tuple(-int(v) for v in r)] for r in R])
INF = 99
# ---- sum tables: SUMIDX[h][x] = index of R[x] + R[h] or -1
SUMIDX = np.full((N, N), -1, dtype=np.int64)
for h in range(N):
    for x in range(N):
        k = IDX.get(tuple(int(v) for v in (R[x] + R[h])))
        if k is not None: SUMIDX[h, x] = k
AH = np.zeros((N, N, N), dtype=np.float32)   # AH[h][x, x+h]
for h in range(N):
    for x in range(N):
        if SUMIDX[h, x] >= 0: AH[h, x, SUMIDX[h, x]] = 1.0
# ---- reading A labels (the tick's frame)
LA = ln9.RA['labels']; KIND = [l['kind'] for l in LA]
Y5 = [[int(5 * v) for v in l['yp']] for l in LA]
def involved(v5):
    a = set(abs(x) for x in v5)
    if all(x == 0 for x in v5): return ()
    if 5 in a: return tuple(i for i in range(5) if abs(v5[i]) == 5)
    if 4 in a: return tuple(i for i in range(5) if abs(v5[i]) == 4)
    if 3 in a: return tuple(i for i in range(5) if abs(v5[i]) == 3)
SET_A = [involved(y) for y in Y5]
QCH = [l['Q'] for l in LA]
GAUGE_A = [i for i in range(N) if KIND[i] in ('gluon', 'W', 'X', 'nu^c/singlet')]
MATTER_A = [i for i in range(N) if KIND[i] not in ('gluon', 'W', 'X', 'nu^c/singlet')]
PAIRS = list(itertools.combinations(range(5), 2))

def closure(adj):
    F = np.eye(N, dtype=np.float32) + adj
    F = (F > 0).astype(np.float32)
    for _ in range(8):
        F2 = ((F @ F) > 0).astype(np.float32)
        if (F2 == F).all(): break
        F = F2
    return F
def free_closure(gauge_idx):
    adj = np.zeros((N, N), dtype=np.float32)
    for h in gauge_idx: adj += AH[h]
    return closure((adj > 0).astype(np.float32))
def dist_matrix(S_idx, allowed=None, F=None, maxn=12):
    """D[x, y] = least number of S-steps from x to y (every partial sum a root; free steps by F); INF if never."""
    A = np.zeros((N, N), dtype=np.float32)
    for h in S_idx: A += AH[h]
    A = (A > 0).astype(np.float32)
    Fm = np.eye(N, dtype=np.float32) if F is None else F.copy()
    if allowed is not None:
        m = np.zeros(N, dtype=np.float32); m[list(allowed)] = 1
        A = A * m[None, :] * m[:, None]; Fm = Fm * m[None, :] * m[:, None]
        Fm = np.maximum(Fm, np.diag(m))
    reach = Fm > 0
    Dm = np.full((N, N), INF, dtype=np.int64)
    Dm[reach] = 0
    cur = reach.astype(np.float32)
    for k in range(1, maxn + 1):
        nxt = ((cur @ A) > 0).astype(np.float32)
        nxt = ((nxt @ Fm) > 0)
        new = nxt & (Dm == INF)
        if not new.any(): break
        Dm[new] = k; cur = nxt.astype(np.float32)
    return Dm
def group_table(Dm, rows, cols, rk, ck):
    """rows: dict key -> list of root idx (a); cols: dict key -> list of root idx (b); entry min over a, b of D[a, -b]"""
    T = np.full((len(rk), len(ck)), INF, dtype=np.int64)
    for i, r in enumerate(rk):
        for j, c in enumerate(ck):
            ra = rows.get(r, []); cb = cols.get(c, [])
            if ra and cb: T[i, j] = Dm[np.ix_(ra, [NEG[b] for b in cb])].min()
    return T
# ---- tropical singular-value exponents (generic coefficients): D_k = min k x k assignment; e_k = D_k - D_{k-1}
def tropical(T):
    r, c = T.shape; BIG = 10 ** 6
    dp = [BIG] * (1 << c); dp[0] = 0
    for i in range(r):
        new = list(dp)
        for mask in range(1 << c):
            v = dp[mask]
            if v >= BIG: continue
            for j in range(c):
                if mask >> j & 1: continue
                w = T[i, j]
                if w >= INF: continue
                nm = mask | (1 << j)
                if v + w < new[nm]: new[nm] = v + w
        dp = new
    Dk = [0] + [BIG] * min(r, c)
    for mask in range(1 << c):
        k = bin(mask).count('1')
        if k <= min(r, c) and dp[mask] < Dk[k]: Dk[k] = dp[mask]
    ex = []
    for k in range(1, min(r, c) + 1):
        ex.append(None if Dk[k] >= BIG else Dk[k] - Dk[k - 1])
    return tuple(ex)
_TC = {}
def trop(T):
    key = (T.shape, T.tobytes())
    if key not in _TC: _TC[key] = tropical(T)
    return _TC[key]
def fx(ex): return "(" + ",".join("-" if e is None else str(e) for e in ex) + ")"
def fT(T):
    return "[" + " ".join("".join("." if v >= INF else (str(v) if v < 10 else "+") for v in row) for row in T) + "]"

# ============================================================ reading A groupings
ups = collections.defaultdict(list); upc = collections.defaultdict(list)
dQ = collections.defaultdict(list); ddc = collections.defaultdict(list)
ec = collections.defaultdict(list); Lm = collections.defaultdict(list)
L0 = collections.defaultdict(list); nuc = collections.defaultdict(list)
for i in range(N):
    k, s, q = KIND[i], SET_A[i], QCH[i]
    if k == 'Q' and q == __import__('fractions').Fraction(2, 3): ups[s[0]].append(i)
    if k == 'u^c': upc[s[0]].append(i)
    if k == 'Q' and q == __import__('fractions').Fraction(-1, 3): dQ[s[0]].append(i)
    if k == 'd^c': ddc[s].append(i)
    if k == 'e^c': ec[s[0]].append(i)
    if k == 'L' and q == -1: Lm[s].append(i)
    if k == 'L' and q == 0: L0[s].append(i)
    if k == 'nu^c/singlet': nuc[s].append(i)
PL = list(range(5))
NEUT = {p: [i for i in range(N) if KIND[i] in ('L', 'Lbar') and QCH[i] == 0 and SET_A[i] == p] for p in PAIRS}
assert all(len(v) == 2 for v in NEUT.values()), {p: len(v) for p, v in NEUT.items()}
STEPS = sorted(set(SET_A[i] for i in range(N) if KIND[i] == 'nu^c/singlet'))
TRIPLE = (0, 1, 2)
def tables_A(Dm):
    tu = group_table(Dm, ups, upc, PL, PL)
    td = group_table(Dm, dQ, ddc, PL, PAIRS)
    tl = group_table(Dm, ec, Lm, PL, PAIRS)
    tn = group_table(Dm, L0, nuc, PAIRS, STEPS)
    return tu, td, tl, tn
def triple_tables(tu, td, tl):
    """generations = places 0,1,2: up 3x3 n(Q at g, u^c at g'); down/lepton n(ten at g, five-bar on T minus g')"""
    u3 = tu[np.ix_([0, 1, 2], [0, 1, 2])]
    cols = [PAIRS.index(tuple(x for x in TRIPLE if x != g)) for g in TRIPLE]
    d3 = td[np.ix_([0, 1, 2], cols)]; l3 = tl[np.ix_([0, 1, 2], cols)]
    return u3, d3, l3
def canon_graph(edges, nv):
    best = None
    for p in itertools.permutations(range(nv)):
        e = tuple(sorted(tuple(sorted((p[a], p[b]))) for a, b in edges))
        if best is None or e < best: best = e
    return best
def sym_group(gens, nv=5):
    idg = tuple(range(nv)); G = {idg}; fr = [idg]
    while fr:
        n = []
        for g in fr:
            for h in gens:
                k = tuple(h[g[a]] for a in range(nv))
                if k not in G: G.add(k); n.append(k)
        fr = n
    return G
def kept_by(edges, gens, nv=5):
    es = set(tuple(sorted(e)) for e in edges)
    return all(set(tuple(sorted((g[a], g[b]))) for a, b in es) == es for g in sym_group(gens, nv))
PERMS_A = {
 'tick (0 1 2 3 4)': [(1, 2, 3, 4, 0)],
 "E7's clock of three (0 1 2)": [(1, 2, 0, 3, 4)],
 "E6's clock of two (1 2)": [(0, 2, 1, 3, 4)],
 "E7's other clock (1 4)": [(0, 4, 2, 3, 1)],
 'all pentagon reflections (D5)': [(1, 2, 3, 4, 0), (0, 4, 3, 2, 1)],
}
REFL = [tuple((c - a) % 5 for a in range(5)) for c in range(5)]

def run_reading_A():
    say("=" * 70); say("READING A, the tick's frame: generations = places; triple {0,1,2}, fixed pair {3,4}")
    FA = free_closure(GAUGE_A)
    variants = {'V0 all roots': dict(allowed=None, F=None), 'V1 matter+Higgs only': dict(allowed=MATTER_A, F=None), 'V2 gauge free (cost 0)': dict(allowed=None, F=FA)}
    # sanity: all ten links on
    allS = [h for p in PAIRS for h in NEUT[p]]
    for vn, kw in variants.items():
        Dm = dist_matrix(allS, **kw); tu, td, tl, tn = tables_A(Dm)
        say(f"\n[sanity, all ten links on, {vn}] up n(p,q) rows p, cols q: {fT(tu)}  down n(p,T) {fT(td)}  lepton {fT(tl)}")
    res = {}
    sets = []
    for mask in range(1, 1 << 10):
        sets.append([PAIRS[i] for i in range(10) if mask >> i & 1])
    allres = {vn: {} for vn in variants}
    for vn, kw in variants.items():
        t0 = time.time()
        for S in sets:
            Sidx = [h for p in S for h in NEUT[p]]
            Dm = dist_matrix(Sidx, **kw)
            tu, td, tl, tn = tables_A(Dm)
            u3, d3, l3 = triple_tables(tu, td, tl)
            allres[vn][tuple(S)] = dict(tu=tu, td=td, tl=tl, tn=tn, u3=u3, d3=d3, l3=l3)
        say(f"[{vn}] {len(sets)} link sets done in {time.time()-t0:.0f}s")
    return sets, allres, variants

def shapes_A(sets, allres, variants):
    out = {}
    for vn in variants:
        say("\n" + "-" * 70); say(f"VARIANT {vn}: classification of all 1023 non-empty link sets of the ring of five")
        sig5 = collections.defaultdict(list); sig3 = collections.defaultdict(list)
        graph_class = {}
        for S in sets:
            r = allres[vn][tuple(S)]
            e5 = (trop(r['tu']), trop(r['td']), trop(r['tl']))
            e3 = (trop(r['u3']), trop(r['d3']), trop(r['l3']))
            gc = canon_graph(S, 5)
            graph_class[tuple(S)] = gc
            sig5[e5].append(tuple(S)); sig3[e3].append(tuple(S))
        classes = collections.defaultdict(list)
        for S in sets: classes[graph_class[tuple(S)]].append(tuple(S))
        say(f"link sets 1023; graph classes under S5 of the places: {len(classes)}; D5 classes (ring symmetry): {len(set(min(tuple(sorted(tuple(sorted(((g[a]), g[b]))) for a, b in S)) for g in sym_group(PERMS_A['all pentagon reflections (D5)'])) for S in sets))}")
        # invariance of the 5-place shape within an S5 class (does the labelling respect S5?)
        bad = 0
        for gc, mem in classes.items():
            sigs = set((trop(allres[vn][m]['tu']), trop(allres[vn][m]['td']), trop(allres[vn][m]['tl'])) for m in mem)
            if len(sigs) > 1: bad += 1
        say(f"S5 classes whose five-place shape (up, down, lepton) is NOT the same for all members: {bad} of {len(classes)}")
        say(f"DISTINCT five-place shapes (tropical orders of the 5 singular values of up (5x5), down (5x10), lepton (5x10); '-' = exactly massless): {len(sig5)}")
        say(f"DISTINCT triple shapes (generations = places 0,1,2: up 3x3, down 3x3, lepton 3x3): {len(sig3)}")
        out[vn] = dict(sig5=sig5, sig3=sig3, classes=classes)
        # list the five-place shapes by class representative
        rows = []
        for sg, mem in sorted(sig5.items(), key=lambda kv: -len(kv[1])):
            gcs = sorted(set(canon_graph(m, 5) for m in mem), key=lambda e: (len(e), e))
            rows.append((sg, len(mem), len(gcs), gcs[0]))
        say("five-place shapes: up | down | lepton ; #sets ; #S5 graph classes ; smallest example link set")
        for sg, nm, ng, ex in rows:
            same = "up=down=lepton" if sg[0] == sg[1] == sg[2] else ("down=lepton" if sg[1] == sg[2] else "all differ")
            say(f"   {fx(sg[0])} | {fx(sg[1])} | {fx(sg[2])} ; {nm:4d} sets ; {ng:2d} classes ; e.g. {list(ex)}  [{same}]")
    return out

def report_triple(sets, allres, variants, sh):
    vn = 'V0 all roots'
    say("\n" + "=" * 70); say("TRIPLE SHAPES (V0): generations = places 0,1,2 (CRY-1109: ten at g, five-bar on T minus g); symmetry of the triple: S3 on {0,1,2} x S2 on {3,4}")
    sig3 = sh[vn]['sig3']
    G32 = sym_group([(1, 2, 0, 3, 4), (0, 2, 1, 3, 4), (0, 1, 2, 4, 3)])
    def orb(S):
        return min(tuple(sorted(tuple(sorted((g[a], g[b]))) for a, b in S)) for g in G32)
    orbs = collections.defaultdict(list)
    for S in sets: orbs[orb(S)].append(tuple(S))
    say(f"link-set orbits under S3 x S2: {len(orbs)}")
    # triple shape consistency inside orbits
    bad = sum(1 for o, mem in orbs.items() if len(set((trop(allres[vn][m]['u3']), trop(allres[vn][m]['d3']), trop(allres[vn][m]['l3'])) for m in mem)) > 1)
    say(f"orbits whose triple shape is not constant: {bad}")
    say(f"DISTINCT triple shapes: {len(sig3)} (up | down | lepton: the three singular orders of the 3x3 rung tables)")
    def consec(ex):
        if any(e is None for e in ex): return False
        s = sorted(ex); return s[1] > s[0] and s[2] > s[1] and (s[1] - s[0]) == (s[2] - s[1])
    for sg, mem in sorted(sig3.items(), key=lambda kv: -len(kv[1])):
        ors = sorted(set(orb(m) for m in mem), key=lambda e: (len(e), e))
        same = "up=down=lepton" if sg[0] == sg[1] == sg[2] else ("down=lepton" if sg[1] == sg[2] else "all differ")
        tag3 = "[some kind has three distinct rungs: " + ",".join(k for k, e in zip(("up", "down", "lepton"), sg) if None not in e and len(set(e)) == 3) + "]"
        tag = tag3 + ("ALL THREE KINDS: three distinct equally spaced rungs" if all(consec(e) for e in sg) else "")
        say(f"   {fx(sg[0])} | {fx(sg[1])} | {fx(sg[2])} ; {len(mem):4d} sets ; {len(ors):3d} orbits ; e.g. {list(ors[0])} [{same}] {tag}")
    return orbs, orb

def marks_A(sets, allres, variants, sh, orbs, orb):
    say("\n" + "=" * 70); say("MARKS (reading A): link sets kept as a set by the structure's place permutations")
    vn = 'V0 all roots'
    kept = {}
    for nm, gens in PERMS_A.items():
        ks = [S for S in sets if kept_by(S, gens)]
        kept[nm] = ks
        say(f"  kept by {nm}: {len(ks)} of 1023 link sets")
    refl_any = [S for S in sets if any(kept_by(S, [g]) for g in REFL)]
    say(f"  kept by at least one pentagon reflection (an inverter of the tick acts on the ring as a reflection; which reflection: from run 1863, not recomputed here): {len(refl_any)}")
    say("  E7's whole turn W7 and the 'inverters' as place permutations: see section W7 below.")
    for nm in ("E7's clock of three (0 1 2)", 'tick (0 1 2 3 4)'):
        say(f"\n  Link sets kept by {nm}, with their triple shape and five-place shape (V0):")
        for S in kept[nm]:
            r = allres[vn][tuple(S)]
            say(f"    {list(S)}: triple up {fx(trop(r['u3']))} down {fx(trop(r['d3']))} lepton {fx(trop(r['l3']))} | five up {fx(trop(r['tu']))} down {fx(trop(r['td']))} lepton {fx(trop(r['tl']))}")
    return kept

def w7_action():
    """E7's whole turn W7 (order of the product of the E7 simple reflections and the E7 'theta' reflection as in run 1871); action on places"""
    TH7 = np.array([2, 2, 3, 4, 3, 2, 1, 0])
    def refl(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C @ r)
    Sx = {k: refl(I8[k - 1]) for k in range(1, 9)}; S7 = refl(TH7)
    M = I8.copy()
    for k in [4, 2, 3, 5, 1, 6, 7, 0]:
        M = (S7 if k == 0 else Sx[k]) @ M
    P = np.array([IDX[tuple(int(v) for v in (M @ r))] for r in R])
    order = 1; X = M.copy()
    while not (X == I8).all(): X = M @ X; order += 1
    say(f"\nW7 (E7 whole turn): order {order}")
    plc = {}
    for q in range(5):
        c = collections.Counter((KIND[int(P[i])], SET_A[int(P[i])]) for i in range(N) if KIND[i] == 'Q' and SET_A[i] == (q,))
        plc[q] = dict(c)
    say(f"  Q at place q goes to (kind, places): {plc}")
    # is the neutral-Higgs link set of each pair mapped onto a pair's link set?
    ok = True; pm = {}
    for p in PAIRS:
        img = set(int(P[h]) for h in NEUT[p])
        hit = [q for q in PAIRS if set(NEUT[q]) == img]
        pm[p] = hit[0] if hit else None
        ok &= bool(hit)
    say(f"  W7 maps the link {{L0, Lbar0}} of every pair onto the link of a pair: {ok}; map {pm}")
    return ok, pm

# ============================================================ old labels
def run_old():
    say("\n" + "=" * 70); say("OLD LABELS (reading B, CRY-213/CRY-841): generations = the copies 1..4 of the sixteen; links = +-(tau_j + tau_k) on pairs of copies")
    LB = ln9.RB['labels']
    name = [l['name'] for l in LB]; copy = [l['copy'] for l in LB]; cls = [l['cls'] for l in LB]
    TAU = ln9.TAU_INT
    link = {}
    for j in range(4):
        for k in range(j + 1, 4):
            v = tuple(int((TAU[j][a] + TAU[k][a]) // 2) for a in range(8)); assert all((TAU[j][a] + TAU[k][a]) % 2 == 0 for a in range(8))
            assert v in IDX, (j, k, v)
            i = IDX[v]; link[(j + 1, k + 1)] = [i, int(NEG[i])]
    say("links {j,k} = roots tau_j + tau_k and opposite; neutral Higgs_10_6:", all(cls[i] == 'Higgs_10_6' for l in link.values() for i in l))
    grp = {}
    for nm in ('u', 'u^c', 'd', 'd^c', 'e', 'e^c', 'nu', 'nu^c'):
        grp[nm] = collections.defaultdict(list)
        for i in range(N):
            if name[i] == nm and copy[i] is not None and copy[i] > 0: grp[nm][copy[i]].append(i)
    gauge = [i for i in range(N) if cls[i] in ('gluon', 'W_boson', 'leptoquark_3_2', 'room_carrier')]
    matter = [i for i in range(N) if name[i] is not None or cls[i] == 'Higgs_10_6']
    FB = free_closure(gauge)
    variants = {'V0 all roots': dict(allowed=None, F=None), 'V1 matter+Higgs only': dict(allowed=matter, F=None), 'V2 gauge free (cost 0)': dict(allowed=None, F=FB)}
    C4 = [1, 2, 3, 4]; pairs4 = list(link)
    sets = [[pairs4[i] for i in range(6) if m >> i & 1] for m in range(1, 64)]
    res = {}
    for vn, kw in variants.items():
        say("\n" + "-" * 70); say(f"VARIANT {vn}: 63 link sets on the four copies")
        sig = collections.defaultdict(list); tabs = {}
        for S in sets:
            Dm = dist_matrix([i for p in S for i in link[p]], **kw)
            tu = group_table(Dm, grp['u'], grp['u^c'], C4, C4); td = group_table(Dm, grp['d'], grp['d^c'], C4, C4)
            tl = group_table(Dm, grp['e'], grp['e^c'], C4, C4); tn = group_table(Dm, grp['nu'], grp['nu^c'], C4, C4)
            tabs[tuple(S)] = (tu, td, tl, tn)
            e = (trop(tu), trop(td), trop(tl), trop(tn))
            sig[e].append(tuple(S))
        if vn == 'V0 all roots':
            S = pairs4; tu, td, tl, tn = tabs[tuple(S)]
            say(f"[sanity all six links] up n(j,k) {fT(tu)} down {fT(td)} lepton {fT(tl)} neutrino {fT(tn)}  (CRY-841: up needs the link {{j,k}}, down the complement)")
            one = [(p,) for p in pairs4]
            for p in pairs4:
                tu, td, tl, tn = tabs[(p,)]
                say(f"   single link {p}: up {fT(tu)} down {fT(td)} lepton {fT(tl)} nu {fT(tn)}")
        gcl = collections.defaultdict(list)
        for S in sets: gcl[canon_graph(S, 5)].append(tuple(S))   # vertices 1..4: canon over perms of range(5) is fine (5th unused)
        say(f"graph classes under S4 on the copies: {len(gcl)}; distinct four-copy shapes (up | down | lepton | neutrino tropical orders): {len(sig)}")
        bad = sum(1 for g, mem in gcl.items() if len(set((trop(tabs[m][0]), trop(tabs[m][1]), trop(tabs[m][2]), trop(tabs[m][3])) for m in mem)) > 1)
        say(f"S4 classes whose shape is not constant over the class: {bad} of {len(gcl)}")
        for sg, mem in sorted(sig.items(), key=lambda kv: -len(kv[1])):
            same = "up=down=lepton=nu" if sg[0] == sg[1] == sg[2] == sg[3] else ("down=lepton" if sg[1] == sg[2] else "")
            gs = sorted(set(canon_graph(m, 5) for m in mem), key=lambda e: (len(e), e))
            say(f"   up {fx(sg[0])} down {fx(sg[1])} lepton {fx(sg[2])} nu {fx(sg[3])} ; {len(mem):2d} sets ; {len(gs)} classes ; e.g. {list(gs[0])} {same}")
        res[vn] = (sig, tabs)
    # marks
    def kept4(S, gens):
        es = set(tuple(sorted(e)) for e in S)
        G = sym_group(gens, 5)
        return all(set(tuple(sorted((g[a], g[b]))) for a, b in es) == es for g in G)
    F3 = [(0, 2, 3, 1, 4)]    # family cycle on copies 1,2,3 as a permutation of labels 0..4 with labels 1..4 used: 1->2->3->1
    F3 = [(0, 2, 3, 1, 4)]
    S3 = [(0, 2, 3, 1, 4), (0, 2, 1, 3, 4)]
    S4 = [(0, 2, 3, 4, 1), (0, 2, 1, 3, 4)]
    say("\nMarks (old labels): link sets kept by the family cycle F = (1 2 3) on the copies (fixing copy 4), by S3 on copies 1-3, by all of S4:")
    for nm, g in (('F (1 2 3)', F3), ('S3 on 1,2,3', S3), ('S4', S4)):
        ks = [S for S in sets if kept4(S, g)]
        say(f"  kept by {nm}: {len(ks)} of 63: {[list(k) for k in ks]}")
    return res

def numeric_check(sets, allres):
    """first-order layer with the bracket's signs: rank of the matrix of the n = 1 entries (up antisymmetric, down epsilon-signed).
    The tropical orders assume generic coefficients; where the signed first-order rank is smaller, cancellation removes states from order 1."""
    def psign(p):
        s = 1
        for i in range(len(p)):
            for j in range(i + 1, len(p)):
                if p[i] > p[j]: s = -s
        return s
    def ranks(r):
        tu, td, u3, d3 = r['tu'], r['td'], r['u3'], r['d3']
        Mu = np.array([[(1 if p < q else -1) if tu[p, q] == 1 else 0 for q in range(5)] for p in range(5)], dtype=float)
        Md = np.zeros((5, 10))
        for p in range(5):
            for j, T in enumerate(PAIRS):
                if td[p, j] == 1:
                    Tc = tuple(x for x in range(5) if x != p and x not in T); Md[p, j] = psign((p,) + T + Tc)
        Mu3 = Mu[:3, :3]
        cols = [PAIRS.index(tuple(x for x in TRIPLE if x != g)) for g in TRIPLE]
        Md3 = Md[:3][:, cols]
        rk = lambda M: int(np.linalg.matrix_rank(M)) if M.any() else 0
        return rk(Mu), rk(Md), rk(Mu3), rk(Md3)
    vn = 'V0 all roots'
    classes = collections.defaultdict(list)
    for S in sets: classes[canon_graph(S, 5)].append(tuple(S))
    say(f"\nFIRST-ORDER LAYER with the bracket's signs (V0), one row per S5 class of the link set ({len(classes)} classes): rank of the n=1 entries (up antisymmetric, down epsilon-signed): five places (up, down) | triple (up, down); tropical orders in front")
    tab = []
    for gc, mem in sorted(classes.items(), key=lambda kv: (len(kv[0]), kv[0])):
        S = mem[0]; r = allres[vn][S]; rk = ranks(r)
        n1u = sum(1 for e in trop(r['tu']) if e == 1); n1d = sum(1 for e in trop(r['td']) if e == 1)
        say(f"   S5 class {list(gc)}: tropical up {fx(trop(r['tu']))} down {fx(trop(r['td']))} | signed first-order ranks five (up {rk[0]}, down {rk[1]}) triple (up {rk[2]}, down {rk[3]}){'   <- cancellation' if (rk[0] < n1u or rk[1] < n1d) else ''}")
        tab.append((list(gc), rk))
    say("   (the triple ranks in these rows depend on how the class representative sits against the triple {0,1,2}; the full count over all 1023 sets follows)")
    allr = collections.Counter(); c3 = {}
    for S in sets:
        rk = ranks(allres[vn][tuple(S)]); allr[rk] += 1; c3[tuple(S)] = rk
    say(f"   first-order rank patterns (up5, down5, up3, down3) over all 1023 sets, with counts: {sorted(allr.items())}")
    k3 = [S for S in sets if kept_by(S, PERMS_A["E7's clock of three (0 1 2)"])]
    say("   the 15 sets kept by E7's clock of three: signed first-order ranks (up5, down5, up3, down3), tropical triple orders:")
    for S in k3:
        r = allres[vn][tuple(S)]
        say(f"      {list(S)}: {c3[tuple(S)]}; triple tropical up {fx(trop(r['u3']))} down {fx(trop(r['d3']))}")
    # sets with full three-generation rank for BOTH up and down at first order
    both = [S for S in sets if c3[tuple(S)][2] == 3 and c3[tuple(S)][3] == 3]
    say(f"   sets with signed first-order rank 3 for BOTH the up 3x3 and the down 3x3 triple tables: {len(both)}")
    upp = [S for S in sets if c3[tuple(S)][2] == 3]; dnn = [S for S in sets if c3[tuple(S)][3] == 3]
    say(f"   up 3x3 rank 3 (all three triple generations massive at first order): {len(upp)} sets; down 3x3 rank 3: {len(dnn)} sets (the antisymmetric 3x3 up table has rank at most 2: a zero mode for odd size)")
    return 0, len(classes)

if __name__ == '__main__':
    t0 = time.time()
    say("== run 1875 step 1 (main): the ladder's shape in E8, whole numbers only; no measured number. Date 4 Dec 2026.")
    say("rung n(a,b): least number of S-steps (each a root of S, S = the neutral Higgs-type roots {L0, Lbar0} on the switched-on pairs / {+-(tau_j+tau_k)} on the copies) with every partial sum a root, from a to -b. '.' or '-' = never / massless.")
    sets, allres, variants = run_reading_A()
    sh = shapes_A(sets, allres, variants)
    orbs, orb = report_triple(sets, allres, variants, sh)
    kept = marks_A(sets, allres, variants, sh, orbs, orb)
    w7_action()
    nm, nc = numeric_check(sets, allres)
    run_old()
    say(f"\ntotal time {time.time()-t0:.0f}s")
    (D / 'out_shape.txt').write_text("\n".join(OUT) + "\n")
