import sys, json, itertools, collections, time
sys.dont_write_bytecode = True
sys.path.insert(0, '<local-path>')
sys.path.insert(0, '<local-path>')
from lib_batch9 import *
import lib_batch8 as ln8
import lib_hinge as lh
import numpy as np
from fractions import Fraction as F
RES = {}; OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s, flush=True); OUT.append(s)
R = np.array(ROOTS, dtype=np.int64); PR = R @ C8 @ R.T
IDX = {tuple(r): i for i, r in enumerate(ROOTS)}
NEG = np.array(NEG_IDX)
def perm_of(M): return np.array([IDX[tuple(int(x) for x in (M @ r))] for r in R])
def refl_perm(i):
    new = R - PR[:, i][:, None] * R[i][None, :]
    return np.array([IDX[tuple(int(x) for x in v)] for v in new])
def mpow(M, k):
    o = np.eye(M.shape[0], dtype=np.int64)
    for _ in range(k): o = M @ o
    return o
th = THETA8; thI = IDX[tuple(int(x) for x in th)]
a2 = IDX[tuple(int(x) for x in I8[1])]
a5 = IDX[tuple(int(x) for x in I8[4])]
W15 = mpow(W_MAT, 15)
gams = [i for i in range(240) if (W15 @ R[i] == -R[i]).all()]
gI = gams[0]
say("gamma (simple-root coords of E8):", R[gI].tolist(), "(+-)", "; theta", th.tolist(), "; alpha_2 = node 2, alpha_5 = node 5")
named = {'a2': a2, 'gam': gI, 'th': thI, 'a5': a5}
# E12 vectors
th12 = np.zeros(12, dtype=np.int64); th12[:8] = th
Ln = [LINKS_INT[j] for j in range(4)]
beta = [-Ln[j] - th12 for j in range(4)]
def e12(i): v = np.zeros(12, dtype=np.int64); v[:8] = R[i]; return v
V = {'a2': e12(a2), 'gam': e12(gI), 'th': th12, 'a5': e12(a5)}
for j in range(4): V['b%d' % (j + 1)] = beta[j]
V['s12'] = Ln[0] - Ln[1]; V['s13'] = Ln[0] - Ln[2]; V['s34'] = Ln[2] - Ln[3]
names = list(V)
say("\n== 1. pairings (E12 form; E8 roots embed with zero link part)")
G = {(a, b): ip12(V[a], V[b]) for a in names for b in names}
say("      " + " ".join("%5s" % b for b in names))
for a in names: say("%5s " % a + " ".join("%5d" % G[(a, b)] for b in names))
RES['pairings'] = {a + '|' + b: int(G[(a, b)]) for a in names for b in names if a < b}
say("norms all 2:", all(G[(a, a)] == 2 for a in names))
say("beta_2 - beta_1 = n_1 - n_2:", (beta[1] - beta[0] == Ln[0] - Ln[1]).all(), "; theta + beta_j = -n_j (null):", all(((th12 + beta[j]) == -Ln[j]).all() for j in range(4)))
# groups of pairs: orthogonal / +-1 / +-2
cls = collections.defaultdict(list)
for a, b in itertools.combinations(names, 2):
    cls[abs(G[(a, b)])].append(a + "," + b)
for k in sorted(cls): say("  |pairing| =", k, ":", cls[k])
RES['pairs_by_abs'] = {str(k): v for k, v in cls.items()}
# generated algebras: |p|=1 -> A2 (su3); 0 -> commute; 2 -> affine A1^(1)
# ---- connecting reflections
say("\n  connecting root (reflection s_c exchanges +-a and +-b when |<a,b>| = 1: c = a -+ b):")
def kindB(i): return lh.classify_root(ROOTS[i])
RA_ = RA['labels']
for a, b in itertools.combinations(['a2', 'gam', 'th', 'a5'], 2):
    p = G[(a, b)]
    if abs(p) == 1:
        c = V[a] - p * V[b]
        ci = IDX[tuple(int(x) for x in c[:8])]
        say("   ", a, b, "pairing", p, ": c =", R[ci].tolist(), "old kind", kindB(ci), "; tick kind", RA_[ci]['kind'], "; c = +-theta?", ci in (thI, NEG[thI]), "; = +-gamma?", ci in (gI, NEG[gI]), "; =+-alpha_2?", ci in (a2, NEG[a2]))
    else: say("   ", a, b, "pairing", p, "(not +-1)")
# ---- orbits in E8
say("\n== 1b. orbits of E8 roots under the natural groups")
PW = perm_of(W_MAT); PH = perm_of(H0_MAT)
def orbit(start, gens):
    seen = {start}; fr = [start]
    while fr:
        nf = []
        for x in fr:
            for g in gens:
                y = int(g[x])
                if y not in seen: seen.add(y); nf.append(y)
        fr = nf
    return seen
def pm(S): # up to sign
    return {min(x, int(NEG[x])) for x in S}
inv = lambda p: np.argsort(p)
gensets = {'<W>': [PW], '<H>': [PH], '<W,H>': [PW, PH], '<W,H,s_gamma>': [PW, PH, refl_perm(gI)]}
tab = {}
for gname, gens in gensets.items():
    row = {}
    for nm, i in named.items():
        o = orbit(i, gens)
        row[nm] = dict(size=len(o), contains={n2: (j in o) for n2, j in named.items()}, contains_neg={n2: (int(NEG[j]) in o) for n2, j in named.items()})
    tab[gname] = row
    say(gname, ": orbit sizes", {nm: row[nm]['size'] for nm in named})
    for nm in named:
        say("    orbit of", nm, "contains (+-):", [n2 for n2 in named if n2 != nm and (row[nm]['contains'][n2] or row[nm]['contains_neg'][n2])], "; contains -itself:", row[nm]['contains_neg'][nm])
RES['orbits_E8'] = tab
# W(E8): 240 one orbit; 
say("W(E8) acts transitively on the 240 roots (all four named roots one orbit): by hand / classical; reflection distances below")
# all Coxeter-type orbits of W on 240
orbs = []; seen = set()
for i in range(240):
    if i in seen: continue
    o = orbit(i, [PW]); seen |= o; orbs.append(o)
say("orbits of <W> on the 240 roots: sizes", sorted(len(o) for o in orbs), "; of <H>:", sorted(len(orbit(i, [PH])) for i in {min(o) for o in orbs}) if False else "")
orbsH = []; seen = set()
for i in range(240):
    if i in seen: continue
    o = orbit(i, [PH]); seen |= o; orbsH.append(o)
say("orbits of <H>: sizes", sorted(len(o) for o in orbsH))
RES['W_orbit_sizes'] = sorted(len(o) for o in orbs); RES['H_orbit_sizes'] = sorted(len(o) for o in orbsH)
def which(orbl, i): return [k for k, o in enumerate(orbl) if i in o][0]
say("W-orbit index of theta, gamma, alpha_2, alpha_5:", [which(orbs, named[n]) for n in named], "(if equal: same orbit)")
say("H-orbit index of theta, gamma, alpha_2, alpha_5:", [which(orbsH, named[n]) for n in named])
# kinds of the W-orbit of theta (tick frame) and of the H-orbit of alpha_2 (old)
oth = sorted(orbs[which(orbs, thI)])
say("W-orbit of theta: tick-frame kinds", dict(collections.Counter(RA_[i]['kind'] for i in oth)), "; old kinds", dict(collections.Counter(kindB(i).split('(')[0] for i in oth)))
og = sorted(orbs[which(orbs, gI)])
say("W-orbit of gamma: tick-frame kinds", dict(collections.Counter(RA_[i]['kind'] for i in og)), "; old kinds", dict(collections.Counter(kindB(i).split('(')[0] for i in og)))
say("   <alpha, b> over the W-orbit of theta (the f-values, W-invariant? b = day's vector):", sorted({int(R[i] @ C8 @ B_1815) for i in oth}), "; over gamma's orbit:", sorted({int(R[i] @ C8 @ B_1815) for i in og}))
# g conjugation check
g8 = RB['g8']
say("g8 gamma = -alpha_2:", (g8 @ R[gI] == -R[a2]).all() or (g8 @ R[gI] == R[a2]).all(), "(sign:", "-" if (g8 @ R[gI] == -R[a2]).all() else "+", "); g8 W g8^-1 = H:", (g8 @ W_MAT == H0_MAT @ g8).all())
say("g8 theta =", (g8 @ th).tolist(), "= root:", tuple(int(x) for x in g8 @ th) in IDX, "; g8(theta) in the H-orbit of +-alpha_2:", IDX[tuple(int(x) for x in g8 @ th)] in orbsH[which(orbsH, a2)] if True else '')
# ---- reflection distances (up to sign) in E12 among all named
say("\n== 1c. reflection distance between the SU(2)s (up to sign): 0 same, 1 one reflection (|pairing| = 1), 2 via a third root (witness searched in a pool of E12 roots)")
pool = []
E8r = [np.zeros(8, dtype=np.int64)] + [R[i] for i in range(240)]
for e in E8r:
    for m in itertools.product(range(-2, 3), repeat=4):
        x = np.zeros(12, dtype=np.int64); x[:8] = e
        for j in range(4): x = x + m[j] * Ln[j]
        if ip12(x, x) == 2: pool.append(x)
say("pool of E12 real roots e + sum m_j n_j, |m| <= 2:", len(pool))
P = np.array(pool); GP = P @ C12
dist = {}
for a, b in itertools.combinations(names, 2):
    p = abs(G[(a, b)])
    if p == 1: dist[(a, b)] = 1; continue
    ca = np.abs(GP @ V[a]) == 1; cb = np.abs(GP @ V[b]) == 1
    both = np.nonzero(ca & cb)[0]
    dist[(a, b)] = 2 if len(both) else None
    if len(both): dist[(a, b, 'w')] = P[both[0]].tolist()
dd = collections.Counter(v for k, v in dist.items() if len(k) == 2)
say("distances over", len(names) * (len(names) - 1) // 2, "pairs:", dict(dd), "; pairs without a witness in the pool:", [k for k, v in dist.items() if len(k) == 2 and v is None])
RES['dist_counts'] = {str(k): v for k, v in dd.items()}
json.dump(dict(RES=RES, OUT=OUT), open('<local-path>', 'w'), default=str)
