#!/usr/bin/env python3
"""Run 1871: the graph of mass terms on the ring of five places. Exact (integers, Fractions, sympy char. polys).
Triples a+b+h=0 (a, b matter roots, h Higgs-type), the rule in places, mass matrices of link graphs, invariant link sets.
Writes only inside sims/run1871. No Lean, no git, no registry. Does not exec any other run."""
import sys, json, collections, itertools, time, io
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
import numpy as np, sympy as sp
from fractions import Fraction as Fr
from pathlib import Path
import lib_batch9 as ln9
D = Path(__file__).resolve().parent
OUT = []; RES = {}
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
R = np.array(ln9.ROOTS, dtype=np.int64); N = 240
C = ln9.C8.astype(np.int64); I8 = np.eye(8, dtype=np.int64)
PR = R @ C @ R.T
IDX = {tuple(int(v) for v in r): i for i, r in enumerate(R)}
NEG = np.array([IDX[tuple(-int(v) for v in r)] for r in R])
def rid(v):
    return IDX.get(tuple(int(x) for x in v))
LA = ln9.RA['labels']; KIND = [l['kind'] for l in LA]
Y5 = [[int(5 * v) for v in l['yp']] for l in LA]
def involved(v5):
    a = set(abs(x) for x in v5)
    if all(x == 0 for x in v5): return ()
    if 5 in a: return tuple(i for i in range(5) if abs(v5[i]) == 5)
    if 4 in a: return tuple(i for i in range(5) if abs(v5[i]) == 4)
    if 3 in a: return tuple(i for i in range(5) if abs(v5[i]) == 3)
SET = [involved(y) for y in Y5]
Qch = [LA[i]['Q'] for i in range(N)]
# ---------------- structure constants: Frenkel-Kac cocycle on simple-root coordinates
E = np.zeros((8, 8), dtype=np.int64)
for i in range(8):
    for j in range(8):
        if i == j: E[i, j] = 1
        elif i < j: E[i, j] = int(C[i, j]) % 2
def eps(a, b):
    return -1 if int(np.asarray(a) @ E @ np.asarray(b)) % 2 else 1
say("== 0. setup: roots 240, labels from run 1826 (lib_batch9.RA), places from Y_prime = 5*yp (one place: |4|, pair: |3|, step: |5|)")
# check eps: eps(a,b) eps(b,a) = (-1)^(a,b)
ok = all(eps(R[i], R[j]) * eps(R[j], R[i]) == (-1) ** (int(PR[i, j]) % 2) for i in range(0, N, 7) for j in range(0, N, 5))
say("cocycle check eps(a,b)eps(b,a) = (-1)^<a,b> on a sample:", ok)
# Jacobi on the e_d component for a+b+c=d, no pair sum zero: sum over the three bracket orders
import random
random.seed(1); nj = 0; badj = 0
def N_(i, j):
    k = rid(R[i] + R[j]); return (k, eps(R[i], R[j])) if k is not None else (None, 0)
while nj < 4000:
    a, b, c = random.sample(range(N), 3)
    d = rid(R[a] + R[b] + R[c])
    if d is None: continue
    if any(rid(R[x] + R[y]) is None and not (R[x] + R[y]).any() for x, y in ((a, b), (b, c), (a, c))): continue
    tot = 0
    for (x, y, z) in ((a, b, c), (b, c, a), (c, a, b)):
        k, s1 = N_(y, z)           # [y,z] = s1 e_k
        if k is None: continue
        k2, s2 = N_(x, k)          # [x, e_k]
        if k2 is None: continue
        tot += s1 * s2
    nj += 1; badj += (tot != 0)
say("Jacobi (e_d coefficient) on 4000 random triples a+b+c = d root: failures", badj)
RES['cocycle_ok'] = bool(ok); RES['jacobi_fail'] = badj
HIGGS = [i for i in range(N) if KIND[i] in ('L', 'Lbar')]
say("Higgs-type roots (colourless, weak doublet, Y = +-1/2):", len(HIGGS), "; other colourless doublets: none:", all(not (LA[i]['col'] == '1' and LA[i]['wk'] == '2') or KIND[i] in ('L', 'Lbar') for i in range(N)))
say("colourless roots by kind:", dict(collections.Counter(KIND[i] for i in range(N) if LA[i]['col'] == '1')))
# ---------------- 1. Higgs-type roots on pairs
say("\n== 1. Higgs-type roots: L (Y=-1/2) and Lbar (Y=+1/2) sit on pairs of places")
pairs = list(itertools.combinations(range(5), 2))
adj = lambda p: (p[1] - p[0]) % 5 in (1, 4)
tab = {}
for p in pairs:
    ids = [i for i in HIGGS if SET[i] == p]
    tab[p] = collections.Counter((KIND[i], str(Qch[i])) for i in ids)
say("each pair of places: roots by (kind, electric charge)   [adjacent pairs:", [p for p in pairs if adj(p)], "]")
for p in pairs: say("  ", p, "adjacent" if adj(p) else "non-adj", dict(tab[p]))
RES['higgs_per_pair'] = {str(p): {str(k): v for k, v in c.items()} for p, c in tab.items()}
neut = {}
for p in pairs:
    Ld = [i for i in HIGGS if SET[i] == p and KIND[i] == 'L' and Qch[i] == 0]
    Lb = [i for i in HIGGS if SET[i] == p and KIND[i] == 'Lbar' and Qch[i] == 0]
    assert len(Ld) == 1 and len(Lb) == 1 and NEG[Ld[0]] == Lb[0]
    neut[p] = (Ld[0], Lb[0])
say("one neutral L root (h_down) and its opposite, a neutral Lbar root (h_up), on every pair: confirmed (opposites)")
gam = [i for i in range(N) if KIND[i] == 'W']
say("the two W roots (colourless triplet, Y=0), places:", [SET[i] for i in gam], "; they and gluons, X carry no place (X, W, gluon: places ()):",
    {k: collections.Counter(SET[i] for i in range(N) if KIND[i] == k) for k in ('W', 'gluon', 'X')})
# ---------------- 2. triples
say("\n== 2. all triples a + b + h = 0 with a, b matter roots (Q, u^c, d^c, L, e^c) and h Higgs-type")
MAT = [i for i in range(N) if KIND[i] in ('Q', 'u^c', 'd^c', 'L', 'e^c')]
trip = collections.Counter(); ex = {}
placepat = collections.defaultdict(collections.Counter)
for ia, a in enumerate(MAT):
    for b in MAT[ia:]:
        h = rid(-(R[a] + R[b]))
        if h is None or KIND[h] not in ('L', 'Lbar'): continue
        key = tuple(sorted((KIND[a], KIND[b]))) + (KIND[h],)
        trip[key] += 1
        # place pattern up to relabelling of places: canonical by first appearance
        pa, pb, ph = SET[a], SET[b], SET[h]
        relab = {}
        for x in pa + pb + ph:
            relab.setdefault(x, len(relab))
        pat = (tuple(sorted(relab[x] for x in pa)), tuple(sorted(relab[x] for x in pb)), tuple(sorted(relab[x] for x in ph)))
        if KIND[a] > KIND[b]: pat = (pat[1], pat[0], pat[2])
        placepat[key][pat] += 1
for k, v in sorted(trip.items()):
    say("  ", k, v)
    for pat, c in sorted(placepat[k].items()): say("       places (a, b, h) up to relabelling", pat, c)
RES['triples'] = {str(k): v for k, v in trip.items()}
RES['triple_places'] = {str(k): {str(p): c for p, c in d.items()} for k, d in placepat.items()}
# rule check: counts of roots
say("\nRule checks (counts), p, q, r, s, t places:")
def rule_up():
    n = 0; bad = 0
    for a in MAT:
        for b in MAT:
            if KIND[a] == 'Q' and KIND[b] == 'u^c' and Qch[a] == Fr(2, 3):
                h = rid(-(R[a] + R[b]))
                if h is None: continue
                n += 1
                if not (KIND[h] == 'Lbar' and SET[h] == tuple(sorted(set(SET[a] + SET[b])))): bad += 1
    return n, bad
say("  up (Q_p u^c_q h): triples with a Q(2/3) and a u^c: (count, with Higgs not on {p,q}):", rule_up())
# ---------------- 3. flavour matrices
say("\n== 3. mass matrices: member-level, one colour; links = neutral Higgs roots on a pair; equal strength")
def block(rowsel, colsel, hsel):
    rows = [i for i in range(N) if rowsel(i)]; cols = [i for i in range(N) if colsel(i)]
    ent = {}
    for ri, a in enumerate(rows):
        for ci, b in enumerate(cols):
            h = rid(-(R[a] + R[b]))
            if h is not None and hsel(h): ent[(ri, ci)] = (eps(R[a], R[b]), SET[h])
    return rows, cols, ent
TYPES = {
 'up':   (lambda i: KIND[i] == 'Q' and Qch[i] == Fr(2, 3), lambda i: KIND[i] == 'u^c', lambda h: KIND[h] == 'Lbar' and Qch[h] == 0),
 'down': (lambda i: KIND[i] == 'Q' and Qch[i] == Fr(-1, 3), lambda i: KIND[i] == 'd^c', lambda h: KIND[h] == 'L' and Qch[h] == 0),
 'lept': (lambda i: KIND[i] == 'e^c', lambda i: KIND[i] == 'L' and Qch[i] == -1, lambda h: KIND[h] == 'L' and Qch[h] == 0),
 'nu':   (lambda i: KIND[i] == 'L' and Qch[i] == 0, lambda i: KIND[i] == 'nu^c/singlet', lambda h: KIND[h] == 'Lbar' and Qch[h] == 0),
}
BL = {}
for nm, (rs, cs, hs) in TYPES.items():
    rows, cols, ent = block(rs, cs, hs)
    BL[nm] = (rows, cols, ent)
    say(f"  {nm}: {len(rows)} rows x {len(cols)} cols, {len(ent)} non-zero entries (complete graph)")
# colour components for up/down (rows Q, cols quark-conj): bipartite components
def components(rows, cols, ent):
    par = list(range(len(rows) + len(cols)))
    def f(x):
        while par[x] != x: par[x] = par[par[x]]; x = par[x]
        return x
    for (r, c) in ent: par[f(r)] = f(len(rows) + c)
    comp = collections.defaultdict(list)
    for x in range(len(rows) + len(cols)): comp[f(x)].append(x)
    return list(comp.values())
SUB = {}
for nm in ('up', 'down'):
    rows, cols, ent = BL[nm]; comps = components(rows, cols, ent)
    comps = [c for c in comps if any(x < len(rows) for x in c) and any(x >= len(rows) for x in c)]
    say(f"  {nm}: connected colour blocks of the complete graph: {len(comps)}, sizes", [(sum(x < len(rows) for x in c), sum(x >= len(rows) for x in c)) for c in comps])
    c0 = comps[0]
    SUB[nm] = ([rows[x] for x in c0 if x < len(rows)], [cols[x - len(rows)] for x in c0 if x >= len(rows)])
# one colour: rows by place, cols by place / pair
def flavour(nm, G, svec=None):
    """matrix rows indexed by tens' place (up: Q_p, cols u^c_q) etc. G = set of links (pairs); svec: dict pair -> +-1 vev sign"""
    rs, cs, hs = TYPES[nm]
    if nm in ('up', 'down'):
        rows, cols = SUB[nm]
    else:
        rows = [i for i in range(N) if rs(i)]; cols = [i for i in range(N) if cs(i)]
    M = np.zeros((len(rows), len(cols)), dtype=np.int64); sM = np.zeros_like(M)
    for ri, a in enumerate(rows):
        for ci, b in enumerate(cols):
            h = rid(-(R[a] + R[b]))
            if h is not None and hs(h) and SET[h] in G:
                e = eps(R[a], R[b]); M[ri, ci] = 1; sM[ri, ci] = e * (1 if svec is None else svec[SET[h]])
    return rows, cols, M, sM
# labels of rows/cols
def lab(i):
    return SET[i]
for nm in ('up', 'down', 'lept'):
    rows, cols, M, sM = flavour(nm, set(pairs))
    say(f"  {nm}: rows (places/sets) {[lab(i) for i in rows]}  cols {[lab(i) for i in cols]}")
    say(f"      unsigned complete-graph matrix:\n" + "\n".join("        " + " ".join(f"{x:2d}" for x in r) for r in sM))
    RES[f'{nm}_complete_signed'] = sM.tolist()
# ---------------- 3b. spectra of graphs
def sv(M):
    return np.sort(np.linalg.svd(M.astype(float), compute_uv=False))[::-1]
def nz(s): return [round(float(x), 6) for x in s if x > 1e-9]
def charpoly_factor(M):
    Ms = sp.Matrix(M.tolist()); A = Ms * Ms.T if Ms.shape[0] <= Ms.shape[1] else Ms.T * Ms
    x = sp.symbols('x'); cp = A.charpoly(x).as_expr()
    return sp.factor(cp)
def null_support(M, side):
    A = sp.Matrix(M.tolist())
    ns = (A.T if side == 'L' else A).nullspace()
    return len(ns), sorted(set(k for v in ns for k in range(len(v)) if v[k] != 0))
# D5 acts on places
def d5():
    g = []
    for r in range(5):
        g.append(tuple((a + r) % 5 for a in range(5))); g.append(tuple((-a + r) % 5 for a in range(5)))
    return g
D5 = d5()
def canon(G):
    best = None
    for g in D5:
        im = tuple(sorted(tuple(sorted((g[a], g[b]))) for a, b in G))
        if best is None or im < best: best = im
    return best
allG = {}
for k in range(0, 11):
    for G in itertools.combinations(pairs, k):
        allG.setdefault(canon(G), []).append(G)
say(f"\n  subsets of the 10 pairs up to the dihedral group D5 (order 10): {len(allG)} classes (of 1024 subsets)")
NAMED = {
 'one edge {3,4}': [(3, 4)], 'one diagonal {0,2}': [(0, 2)], 'two edges, a path': [(0, 1), (1, 2)], 'two disjoint edges': [(0, 1), (2, 3)],
 'triangle {0,1,2}': [(0, 1), (1, 2), (0, 2)], 'square 0123 (path 01,12,23 closed by diagonal 03)': [(0, 1), (1, 2), (2, 3), (0, 3)],
 'pentagon (5 edges)': [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)], 'pentagram (5 diagonals)': [(0, 2), (2, 4), (1, 4), (1, 3), (0, 3)],
 'complete graph (10)': list(pairs), 'triangle {0,1,2} + far link {3,4}': [(0, 1), (1, 2), (0, 2), (3, 4)],
 'two diagonals sharing a place': [(0, 2), (0, 3)], 'edge + diagonal crossing': [(0, 1), (0, 2)],
}
def spectra_for(G, signed=True, allsigns=False):
    G = [tuple(sorted(p)) for p in G]; Gs = set(G)
    out = {}
    sign_vecs = [None] if not allsigns else [dict(zip(G, s)) for s in itertools.product((1, -1), repeat=len(G))]
    for nm in ('up', 'down', 'lept', 'nu'):
        specs = set(); rk = set(); info = None
        for sv_ in sign_vecs:
            svd = None if sv_ is None else {p: sv_.get(p, 1) for p in pairs}
            rows, cols, M, sM = flavour(nm, Gs, svd)
            Mx = sM if signed else M
            s = sv(Mx) if Mx.size else np.array([])
            specs.add(tuple(nz(s))); rk.add(len(nz(s)))
            info = (rows, cols, Mx)
        out[nm] = (sorted(specs), sorted(rk), info)
    return out
say("\n  NAMED graphs. For each: rank and non-zero singular values (all 2^k vev signs tried: distinct spectra listed; unsigned = all entries +1)")
RES['named'] = {}
ZERO_PLACES = {}
for nm_g, G in NAMED.items():
    say(f"\n  -- {nm_g}: links {G}")
    r_un = spectra_for(G, signed=False); r_sg = spectra_for(G, signed=True, allsigns=True)
    RES['named'][nm_g] = {}
    for t in ('up', 'down', 'lept', 'nu'):
        specs, rk, info = r_sg[t]; rows, cols, Mu = r_un[t][2]
        nr, nc = Mu.shape; rku = np.linalg.matrix_rank(Mu.astype(float))
        # massless places: rows (tens at p) with zero row of entries; for 'up' cols likewise
        zr = [lab(rows[i]) for i in range(nr) if not Mu[i].any()]; zc = [lab(cols[j]) for j in range(nc) if not Mu[:, j].any()]
        ncount = len(specs)
        say(f"    {t:4}: shape {nr}x{nc}; unsigned rank {rku}, sv {r_un[t][0][0]}; signed ranks {rk}, {ncount} distinct spectra" + (f": {specs[:4]}" if ncount <= 4 else f": first {specs[:3]} ..."))
        Ms = r_sg[t][2][2]
        nl, supl = null_support(Mu, 'L'); nr_, supr = null_support(Mu, 'R')
        nls, supls = null_support(Ms, 'L'); nrs, suprs = null_support(Ms, 'R')
        say(f"          massless rows {zr}   massless cols {zc}")
        say(f"          unsigned: left nullity {nl} (rows involved {[lab(rows[k]) for k in supl]}), right nullity {nr_} (cols involved {[lab(cols[k]) for k in supr]});  eps-signed (last sign vector): left nullity {nls} (rows {[lab(rows[k]) for k in supls]}), right nullity {nrs}")
        RES['named'][nm_g][t] = dict(shape=[nr, nc], unsigned_sv=r_un[t][0][0], signed_spectra=specs[:8], signed_ranks=rk, zero_rows=[str(z) for z in zr], zero_cols=[str(z) for z in zc])
# exact char polys for the pentagon, pentagram, triangle (signed with all-+ vev; and unsigned)
x = sp.symbols('x')
say("\n  exact characteristic polynomials of M M^T (up type), unsigned adjacency and eps-signed with all vevs +1:")
for nm_g in ('triangle {0,1,2}', 'pentagon (5 edges)', 'pentagram (5 diagonals)', 'complete graph (10)', 'square 0123 (path 01,12,23 closed by diagonal 03)', 'triangle {0,1,2} + far link {3,4}'):
    G = NAMED[nm_g]; rows, cols, M, sM = flavour('up', set(tuple(sorted(p)) for p in G))
    say(f"    {nm_g}: unsigned {charpoly_factor(M)} ; signed {charpoly_factor(sM)}")
    RES['named'][nm_g]['up_charpoly_unsigned'] = str(charpoly_factor(M)); RES['named'][nm_g]['up_charpoly_signed'] = str(charpoly_factor(sM))
# up-type symmetric? check M_pq vs M_qp sign structure
rows, cols, M, sM = flavour('up', set(pairs))
say("  up complete matrix: rows' places", [lab(i) for i in rows], "cols' places", [lab(j) for j in cols])
# sign invariants of the bracket: antisymmetric class?
rows, cols, M, sM = flavour('up', set(pairs))
rp = {lab(i)[0]: k for k, i in enumerate(rows)}; cp_ = {lab(j)[0]: k for k, j in enumerate(cols)}
ratios = collections.Counter()
for a_, b_, c_ in itertools.combinations(range(5), 3):
    num = sM[rp[a_], cp_[b_]] * sM[rp[b_], cp_[c_]] * sM[rp[c_], cp_[a_]]
    den = sM[rp[a_], cp_[c_]] * sM[rp[c_], cp_[b_]] * sM[rp[b_], cp_[a_]]
    ratios[int(num * den)] += 1
say("  up-type bracket signs: cycle invariant M_pq M_qr M_rp / (M_pr M_rq M_qp) over the 10 triples of places (rows Q_p, cols u^c_q; invariant under independent sign flips of rows, columns and links):", dict(ratios), "(+1 = symmetric class, -1 = antisymmetric class)")
RES['up_cycle_invariant'] = dict((str(k), v) for k, v in ratios.items())
# triangle with a phase on one link: hermitian circulant analogue, by hand
say("\n  triangle with a phase on one link (hand, from the symmetric part of the matrix): matrix A = [[0,1,1],[1,0,1],[1,1,0]] with entry e^{i phi} on one link (and its conjugate): eigenvalues 2cos((phi + 2 pi n)/3)")
for ph in (0.0, 0.3, 1.0, 2*np.pi/3):
    A = np.array([[0, 1, 1], [1, 0, 1], [1, 1, 0]], dtype=complex); A[0, 1] = np.exp(1j * ph); A[1, 0] = np.exp(-1j * ph)
    say(f"     phi={ph:.4f}: |eig| {[round(abs(v), 6) for v in sorted(np.linalg.eigvalsh(A), key=lambda z: -abs(z))]}  formula {[round(abs(2*np.cos((ph + 2*np.pi*n)/3)), 6) for n in range(3)]}")

# ---------------- 3d. complex vevs on the triangle (phases), bracket signs
say("\n== 3d. complex vevs v_link = exp(i phi_link) of unit size on the triangle {0,1,2} and on the pentagon, bracket signs: do phases change the spectrum?")
rng = np.random.default_rng(7)
def flavour_c(nm, G, vv):
    rs, cs, hs = TYPES[nm]
    if nm in ('up', 'down'): rows, cols = SUB[nm]
    else:
        rows = [i for i in range(N) if rs(i)]; cols = [i for i in range(N) if cs(i)]
    M = np.zeros((len(rows), len(cols)), dtype=complex)
    for ri, a in enumerate(rows):
        for ci, b in enumerate(cols):
            h = rid(-(R[a] + R[b]))
            if h is not None and hs(h) and SET[h] in G: M[ri, ci] = eps(R[a], R[b]) * vv[SET[h]]
    return M
for nm_g in ('triangle {0,1,2}', 'pentagon (5 edges)', 'one edge {3,4}'):
    G = set(tuple(sorted(p)) for p in NAMED[nm_g]); res = {t: set() for t in ('up', 'down', 'lept')}
    for _ in range(6):
        vv = {p: np.exp(1j * rng.uniform(0, 2 * np.pi)) for p in pairs}
        for t in res:
            res[t].add(tuple(round(float(x), 5) for x in np.sort(np.linalg.svd(flavour_c(t, G, vv), compute_uv=False))[::-1] if x > 1e-9))
    say(f"  {nm_g}: distinct non-zero spectra over 6 random sets of unit-size complex vevs: up {sorted(res['up'])}; down {sorted(res['down'])[:3]}; lept {sorted(res['lept'])[:3]}")
    RES.setdefault('phases', {})[nm_g] = {t: [list(x) for x in sorted(v)] for t, v in res.items()}
# unequal magnitudes on the up triangle: antisymmetric 3x3 -> sv (r, r, 0), r^2 = sum of squares
G = set([(0, 1), (1, 2), (0, 2)]); vv = {p: 0 for p in pairs}; vv[(0, 1)] = 1.0; vv[(1, 2)] = 2.0; vv[(0, 2)] = 3.0
sv_ = np.sort(np.linalg.svd(flavour_c('up', G, vv), compute_uv=False))[::-1]
say("  up triangle, vevs 1, 2, 3 on the three links: singular values", [round(float(x), 6) for x in sv_], "; sqrt(1+4+9) =", round(float(np.sqrt(14)), 6))
RES['up_tri_unequal'] = [float(x) for x in sv_]

# ---------------- 3c. all D5 classes summary
say("\n== 3c. all 136 classes of link graphs: (rank up, rank down, rank lept, rank nu), unsigned, with number of links")
summ = collections.defaultdict(list)
for cg, members in sorted(allG.items(), key=lambda kv: (len(kv[0]), kv[0])):
    G = members[0]; r = spectra_for(G, signed=False)
    key = (len(G),) + tuple(int(np.linalg.matrix_rank(r[t][2][2].astype(float))) if r[t][2][2].size else 0 for t in ('up', 'down', 'lept', 'nu'))
    summ[key].append(cg)
for key in sorted(summ): say("   links", key[0], " ranks (up, down, lept, nu)", key[1:], ": classes", len(summ[key]))
RES['classes'] = len(allG)
# which graphs leave exactly three massless up places?
say("\n  graphs (D5 classes) whose up-type matrix has rank 2 (exactly three generations of tens massless):")
for cg, members in sorted(allG.items(), key=lambda kv: (len(kv[0]), kv[0])):
    r = spectra_for(members[0], signed=False)
    if np.linalg.matrix_rank(r['up'][2][2].astype(float)) == 2: say("     ", cg, "unsigned up sv", r['up'][0][0])
# ---------------- 4. invariant link sets
say("\n== 4. the structure's own symmetries on the links")
TH = {7: np.array([2, 2, 3, 4, 3, 2, 1, 0]), 6: np.array([1, 2, 2, 3, 2, 1, 0, 0]), 8: np.array([2, 3, 4, 6, 5, 4, 3, 2])}
def refl(r): r = np.asarray(r, dtype=np.int64); return I8 - np.outer(r, C @ r)
S = {k: refl(I8[k - 1]) for k in range(1, 9)}; STH = {n: refl(TH[n]) for n in TH}
def word(ws, sth):
    M = I8.copy()
    for k in ws: M = (sth if k == 0 else S[k]) @ M
    return M
OUTW = {n: [4, 2, 3, 5, 1] + list(range(6, n + 1)) + [0] for n in (6, 7, 8)}
W8 = word(OUTW[8], STH[8]); assert (W8 == ln9.W_MAT.astype(np.int64)).all()
W7 = word(OUTW[7], STH[7]); W6 = word(OUTW[6], STH[6])
def mpow(M, k):
    o = I8.copy()
    for _ in range(k): o = M @ o
    return o
def perm(M): return np.array([rid(M @ r) for r in R], dtype=np.int64)
cT = [tuple(x) for x in ln9.RA['c_turn']]
actions = {'W (the tick)': W8, 'W^5': mpow(W8, 5), 'W^6': mpow(W8, 6), "E7's clock of three W7^4": mpow(W7, 4), "E6's clock of two W6^3": mpow(W6, 3)}
HL = {p: sorted(i for i in HIGGS if SET[i] == p) for p in pairs}
RES['inv'] = {}
for nm_a, M in actions.items():
    P = perm(M)
    # image of each pair's four Higgs roots
    img = {}
    for p in pairs:
        ims = [int(P[i]) for i in HL[p]]
        kinds = sorted(KIND[j] for j in ims); sets = sorted(set(SET[j] for j in ims))
        img[p] = (kinds, sets, sorted(ims) == sorted(HL[sets[0]]) if len(sets) == 1 else False)
    perm_pairs = all(img[p][2] for p in pairs)
    # places action on tens: where Q at place q goes
    plc = {}
    for q in range(5):
        ims = collections.Counter(tuple(SET[int(P[i])]) for i in range(N) if KIND[i] == 'Q' and SET[i] == (q,))
        plc[q] = dict(ims)
    say(f"  {nm_a}: Higgs-pair sets permuted as sets: {perm_pairs}; images of the 4 Higgs roots of each pair (kinds; places):")
    for p in pairs: say("       ", p, "->", img[p][0], img[p][1])
    say(f"      Q at place q goes to places: {plc}")
    RES['inv'][nm_a] = dict(permutes_pair_sets=bool(perm_pairs), pair_images={str(p): [img[p][0], [str(s) for s in img[p][1]]] for p in pairs}, Q_places={str(q): {str(k): v for k, v in d.items()} for q, d in plc.items()})
# place permutations of interest on the ring (from the ring action as in run 1866: W -> (0 1 2 3 4); W7^4 -> (0 1 2); W6^3 -> (1 2); E7 order-2 clock -> (1 4)); reflections of the pentagon
GENS = {'tick W: (0 1 2 3 4)': [(1, 2, 3, 4, 0)], 'W^5, W^6 etc: rotations of the same group': [(1, 2, 3, 4, 0)],
        "E7's clock of three (0 1 2)": [(1, 2, 0, 3, 4)], "E6's clock of two (1 2)": [(0, 2, 1, 3, 4)], "E7's clock of two (1 4)": [(0, 4, 2, 3, 1)],
        'pentagon reflection a->-a': [(0, 4, 3, 2, 1)], 'D5 (tick + reflection)': [(1, 2, 3, 4, 0), (0, 4, 3, 2, 1)],
        "(0 1 2) and (1 2)  [full S3 on the triple]": [(1, 2, 0, 3, 4), (0, 2, 1, 3, 4)],
        "(0 1 2) and (3 4)": [(1, 2, 0, 3, 4), (0, 1, 2, 4, 3)]}
def gen_group(gens):
    idg = tuple(range(5)); G = {idg}; fr = [idg]
    while fr:
        n = []
        for g in fr:
            for h in gens:
                k = tuple(h[g[a]] for a in range(5))
                if k not in G: G.add(k); n.append(k)
        fr = n
    return G
gm = [i for i in range(N) if (W8 @ R[i] == -R[i]).all()]
say("  gamma (W gamma = -gamma, the half-day root):", [(KIND[i], SET[i], str(Qch[i]), LA[i]['col'], LA[i]['wk'], str(LA[i]['Y'])) for i in gm])
RES['gamma'] = [(KIND[i], str(SET[i])) for i in gm]
say("\n  link orbits and invariant link sets under place permutations (links = pairs of places):")
INVSETS = {}
for nm_g, gens in GENS.items():
    G = gen_group(gens)
    orbs = []; seen = set()
    for p in pairs:
        if p in seen: continue
        o = set(tuple(sorted((g[p[0]], g[p[1]]))) for g in G); seen |= o; orbs.append(sorted(o))
    say(f"   {nm_g}: group order {len(G)}; orbits of links: {orbs}")
    INVSETS[nm_g] = orbs
    spec_rows = []
    for k in range(1, len(orbs) + 1):
        for comb in itertools.combinations(orbs, k):
            L_ = [p for o in comb for p in o]
            r = spectra_for(L_, signed=False)
            row = dict(links=L_, up=r['up'][0][0], down=r['down'][0][0], lept=r['lept'][0][0], nu=r['nu'][0][0],
                       rank=tuple(int(np.linalg.matrix_rank(r[t][2][2].astype(float))) for t in ('up', 'down', 'lept', 'nu')))
            spec_rows.append(row)
            say(f"      invariant set {L_}: ranks(up,down,lept,nu) {row['rank']}; up sv {row['up']}; down sv {row['down']}")
    RES.setdefault('invariant_sets', {})[nm_g] = dict(orbits=orbs, rows=[{k: (v if k != 'links' else [list(p) for p in v]) for k, v in r.items()} for r in spec_rows])
say("\n  ring (E7 clock of three) acts as a permutation of the 5 places on the mass terms: check that the up rule is covariant under every S5 place permutation (labels still: turning S5 commutes with the still labels): the rule 'Higgs on the pair {p,q}' is symmetric, so every link set maps to its image: true by the rule of section 2.")
say(f"\ntime {time.time():.0f} done")
(D / 'out.txt').write_text("\n".join(OUT) + "\n")
(D / 'results.json').write_text(json.dumps(RES, indent=1, default=str))
