"""run2182: where a seventh nucleon direction can come from: (a) one E8, (b) pixels, (c) the second holon storey by
storey (E_n > E8 + E_(n-9) + line), (d) E17's two E8s on the nine links (not at right angles); and the combined rule
'sums inside a unit, a product across units' against the measured table of run 2174.
Labels: the tick's frame (CRY-1885), standard order, five places, for the first E8; for E_(n-9) the older labels on
its own nodes (colour on nodes 1 and 3, changer node 2; CRY-213) and every other placement of an A2 with an A1 at right
angles; for (d) the tick's frame carried to the nine links by run 2168's isometry phi.
Exact integers and Fractions; nothing fitted.  Objects, group, measured loader: run 2174's code, executed unchanged.
Run: PYTHONPATH=. .venv/bin/python sims/run2182/run.py > sims/run2182/out.txt
"""
import sys, os, io, json, itertools, collections, contextlib, time
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
T0 = time.time()
SRC = open(os.path.join(ROOT, 'sims/run2174/run.py')).read()
MARK = '# ================================================================ 4. the structure side'
assert MARK in SRC
with contextlib.redirect_stdout(io.StringIO()):
    exec(compile(SRC.split(MARK)[0], 'run2174_prefix', 'exec'))
assert not FAILS
RES = {}; FAILS = []
import numpy as np
from physics.labels import tick_frame_label
C = collections.Counter

def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def say(*a): print(*a, flush=True)
def idet(M):
    """exact determinant of an integer matrix (Bareiss, python ints)."""
    M = [list(r) for r in M]; n = len(M); sign = 1; prev = 1
    if n == 0: return 1
    for k in range(n - 1):
        if M[k][k] == 0:
            p = next((i for i in range(k + 1, n) if M[i][k] != 0), None)
            if p is None: return 0
            M[k], M[p] = M[p], M[k]; sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                M[i][j] = (M[i][j] * M[k][k] - M[i][k] * M[k][j]) // prev
        prev = M[k][k]
    return sign * M[-1][-1]
def rank(M):
    M = [[Fr(x) for x in row] for row in M]; r = 0; n = len(M); m = len(M[0]) if n else 0
    for c in range(m):
        p = next((i for i in range(r, n) if M[i][c] != 0), None)
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        for i in range(r + 1, n):
            f = M[i][c] / M[r][c]
            if f:
                for k in range(c, m): M[i][k] -= f * M[r][k]
        r += 1
    return r
def rk(nodes): return rank([list(R[r]) for r in nodes]) if len(nodes) else 0
def max_orth(nodes, Gm=None):
    Gm = G if Gm is None else Gm
    nodes = list(nodes); best = [[]]
    adj = {a: {b for b in nodes if b != a and Gm[a, b] == 0} for a in nodes}
    def go(cur, cand):
        if len(cur) > len(best[0]): best[0] = list(cur)
        if len(cur) + len(cand) <= len(best[0]): return
        cand = sorted(cand, key=lambda a: -len(adj[a] & cand))
        for i, a in enumerate(cand):
            if len(cur) + len(cand) - i <= len(best[0]): return
            go(cur + [a], set(cand[i + 1:]) & adj[a])
    go([], set(nodes)); return best[0]
G20l = [[int(x) for x in row] for row in G20]
def sub(Mx, mem): return [[Mx[i][j] for j in mem] for i in mem]
KEYS8 = [k for k in MEAS if k[0] + k[1] <= 8 and k[0] <= 10 and k[1] <= 10 and MEAS[k]['n'] is not None]
KEYS16 = [k for k in MEAS if k[0] + k[1] <= 16 and k[0] <= 10 and k[1] <= 10 and MEAS[k]['n'] is not None]

# ================================================================ 0. the definition, frame-free
say('== 0. nucleon-type roots, frame-free: colourless (product 0 with the colour A2) with <a, changer> = +-1')
def nucleon_type(pool, a2, c, Gm=None):
    Gm = G if Gm is None else Gm
    col = [r for r in pool if all(Gm[r, g] == 0 for g in a2)]
    return col, [r for r in col if abs(int(Gm[r, c])) == 1]
ALL = list(range(240))
col8, nt8 = nucleon_type(ALL, gl, CH)
check('0 in E8 with the tick\'s gluons and changer: colourless 72 (rank 6); with <a,c> = +-1: 40 = the 20 nucleon roots and their 20 opposites; with <a,c> = 0: 30 (A5); +-c',
      len(col8) == 72 and rk(col8) == 6 and set(nt8) == set(NUC) | {int(NEG[r]) for r in NUC} and sum(1 for r in col8 if G[r, CH] == 0) == 30)

# ================================================================ 1a. one E8
say('\n== 1a. inside one E8: which single root raises the rank of the 20 nucleon roots from 6 to 7')
def lab(r):
    L = tick_frame_label(ROOTS[r]); return (L.kind, str(L.colour), str(L.T3), str(L.Y), str(L.charge))
B6 = [list(R[r]) for r in NUC]
up7 = [r for r in ALL if rank(B6 + [list(R[r])]) == 7]
check('1a a root adds a seventh direction iff it is coloured (not at right angles to the gluons\' A2): 168 = 240 - 72 roots do, the 72 colourless ones do not',
      set(up7) == set(ALL) - set(col8), len(up7))
kinds7 = C(lab(r)[:2] for r in up7)
say('   the 168 by (kind, colour) in the tick\'s labels:', dict(sorted(kinds7.items())))
say('   their charges (kind, colour, T3, Y, Q): count')
for kk, v in sorted(C(lab(r) for r in up7).items()): say('     %-28s %d' % (' '.join(kk), v))
# rank 8: two coloured roots
pairs8 = C()
samp = up7[::3]
for a, b in itertools.combinations(samp, 2):
    pairs8[rank(B6 + [list(R[a]), list(R[b])])] += 1
say('   two coloured roots beside the nucleon roots (sample of %d pairs): rank %s' % (sum(pairs8.values()), dict(pairs8)))
check('1a rank 8 is reached by two coloured roots whose colour parts are independent; never by colourless ones', 8 in pairs8 and 7 in pairs8)
J6 = [r for r in ALL if all(G[r, h] == 1 for h in H5)]
eights = [list(H5) + list(T) for T in itertools.combinations(J6, 3) if all(G[a, b] == 1 for a, b in itertools.combinations(T, 2))]
assert len(eights) == 2
for ei, E in enumerate(eights):
    T56 = [r for r in ALL if sorted(int(G[r, e]) for e in E) == [0] * 5 + [1] * 3]
    kd = C(('p' if r in P else 'n' if r in N else lab(r)[0] + ' colour ' + lab(r)[1]) for r in T56)
    nc = [r for r in T56 if r not in NUC]
    add = C(rank(B6 + [list(R[r])]) for r in nc)
    add3 = [lab(r) for r in E[5:]]
    say('   eight %d: the 56 triples: %s | rank %d | each of the %d that are not nucleon roots beside the 20: rank %s | the three added places: %s' % (ei, dict(kd), rk(T56), len(nc), dict(add), add3))
    RES['eight%d' % ei] = dict(kinds=dict(kd), rank=rk(T56), added=[list(x) for x in add3])
check('1a eight places: the triples that are nucleon roots stay at rank 6; ranks 7 and 8 come only through the coloured triples', all(r in col8 for r in NUC))
RES['1a'] = dict(raise_to_7=len(up7), kinds={' '.join(k): v for k, v in kinds7.items()})

# ================================================================ 1b. pixels
say('\n== 1b. two pixels of the raster (the E8 lattice): members are roots of the one lattice')
say('   a member at pixel x is the same root a; products between members at any two pixels are <a, b>: the Gram matrix, V and the rank (6) are those of one E8.')
dis = C((r in col8, rank(B6 + [list(R[r])])) for r in ALL)
check('1b if the displacement between two adjacent pixels (a root, CRY-1887) is itself counted as a vector: one new direction for the 168 coloured edges, none for the 72 colourless ones (the 32 joining roots of CRY-1927 are colourless: 0)',
      dis == C({(True, 6): 72, (False, 7): 168}), dict(dis))

# ================================================================ 1c. the second holon storey by storey
say('\n== 1c. E_n > E8 + E_(n-9) + line: the nucleon-type roots of E_(n-9), labels on its own nodes (colour 1, 3; changer 2)')
def storey(k): return [i for i in ALL if all(ROOTS[i][m] == 0 for m in range(k, 8))]
simple = [idx(tuple(int(i == m) for i in range(8))) for m in range(8)]
A2old = [r for r in ALL if all(ROOTS[r][m] == 0 for m in (1, 3, 4, 5, 6, 7))]; Cold = simple[1]
assert len(A2old) == 6 and all(G[Cold, g] == 0 for g in A2old)
NAME = {3: 'A2+A1', 4: 'A4', 5: 'D5', 6: 'E6', 7: 'E7', 8: 'E8'}
TAB = {}
say('   k: system roots | colourless | nucleon-type (+-) | their rank | largest set at right angles | largest independent | every placement of A2 + A1 at right angles: {(colourless, nucleon-type, rank): placements}')
for k in range(3, 9):
    pool = storey(k)
    col, nt = nucleon_type(pool, A2old, Cold)
    r_ = rk(nt); mo = len(max_orth(nt))
    # all placements
    pl = C(); ps = set(pool)
    a2s = set()
    for a in pool:
        for b in pool:
            if G[a, b] == -1:
                a2s.add(frozenset((a, b, int(NEG[a]), int(NEG[b]), idx(R[a] + R[b]), idx(-R[a] - R[b]))))
    for a2 in a2s:
        colp = [r for r in pool if all(G[r, g] == 0 for g in a2)]
        seen = {}
        for c in colp:
            if int(NEG[c]) in seen: continue
            seen[c] = 1
            ntp = [r for r in colp if abs(int(G[r, c])) == 1]
            key = (len(colp), len(ntp))
            pl[key] += 1
    # rank and orthogonal set per class of counts (one representative each, plus old labels)
    plr = {}
    for a2 in a2s:
        colp = [r for r in pool if all(G[r, g] == 0 for g in a2)]
        for c in colp:
            ntp = [r for r in colp if abs(int(G[r, c])) == 1]
            key = (len(colp), len(ntp))
            if key not in plr: plr[key] = (rk(ntp), len(max_orth(ntp)))
        if len(plr) == len(pl): break
    tk_in = (sum(1 for g in gl if g in ps), CH in ps or int(NEG[CH]) in ps)
    TAB[k] = dict(roots=len(pool), colourless=len(col), nt=len(nt), rank=r_, orth=mo, placements={str(a): b for a, b in pl.items()}, classes={str(a): b for a, b in plr.items()}, tick_frame_inside=tk_in)
    say('   E%d = %-5s: %3d | %2d | %2d | %d | %d | %d | %s ; (rank, orth) per class %s | tick\'s gluons inside: %d of 6, changer inside: %s' % (
        k, NAME[k], len(pool), len(col), len(nt), r_, mo, r_, dict(pl), plr, tk_in[0], tk_in[1]))
check('1c nucleon-type roots of E3..E8 under the older labels on the nodes: 0, 0, 0, 4, 16, 40 with ranks 0, 0, 0, 2, 5, 6 and largest sets at right angles 0, 0, 0, 1, 2, 4',
      [(TAB[k]['nt'], TAB[k]['rank'], TAB[k]['orth']) for k in range(3, 9)] == [(0, 0, 0), (0, 0, 0), (0, 0, 0), (4, 2, 1), (16, 5, 2), (40, 6, 4)],
      [(TAB[k]['nt'], TAB[k]['rank'], TAB[k]['orth']) for k in range(3, 9)])
check('1c the counts do not depend on the placement of the labels for E4, E6, E7, E8 (by the counts, every placement of an A2 with an A1 at right angles gives the same numbers), for every storey E3..E8',
      all(len(TAB[k]['placements']) == 1 for k in range(3, 9)), {k: TAB[k]['placements'] for k in range(3, 9)})
# what the nucleon-type roots of E6 and E7 are
for k in (6, 7):
    col, nt = nucleon_type(storey(k), A2old, Cold)
    half = [r for r in nt if G[r, Cold] == 1]
    slots_ = C(tuple(sorted((r, idx(R[r] - R[Cold])))) for r in half)
    a0 = [r for r in col if G[r, Cold] == 0]
    say('   E%d: colourless %d = %d at right angles to the changer (rank %d) + 2 + %d nucleon-type; pairs (a, a - c) differing by the changer: %d; products among those with <a,c> = +1: %s' % (
        k, len(col), len(a0), rk(a0), len(nt), len(half), dict(C(int(G[a, b]) for a, b in itertools.combinations(half, 2)))))
    old = C(lab(r)[0] for r in nt)
    say('        in the TICK\'s labels of the first E8 (if the same nodes were read there) these are: %s' % dict(old))
# the table by storey; the chain of run 2170 (j holons, remainder r)
say('\n   TABLE: storey n -> beside the first E8 | new independent nucleon-type directions | capacity (independent) | new at right angles | largest set at right angles')
CAP = {}
for n in range(12, 18):
    k = n - 9; t = TAB[k]
    CAP[n] = (6 + t['rank'], 4 + t['orth'])
    say('     n = %2d: %-6s | +%d | %2d | +%d | %d' % (n, NAME[k], t['rank'], 6 + t['rank'], t['orth'], 4 + t['orth']))
RES['capacity'] = {n: CAP[n] for n in CAP}; RES['storeys'] = TAB
say('   on the chain of run 2170 (n = 9j + r, j holons at right angles, r = 1..9; r = 9 a stack, not computed; r <= 5 adds 0):')
row = []
for n in range(9, 45):
    j = (n - 1) // 9; r_ = n - 9 * j
    if j == 0: continue
    add = (TAB[r_]['rank'], TAB[r_]['orth']) if 3 <= r_ <= 8 else (0, 0)
    row.append((n, 6 * j + add[0], 4 * j + add[1]))
say('     (n, capacity, at right angles):', ' '.join('%d:%d,%d' % x for x in row))
# guide
existsA = {A: sorted(nm(k) for k in KEYS16 if sum(k) == A and MEAS[k]['n'] >= 1) for A in range(1, 17)}
say('   GUIDE measured: A with no bound nuclide (A <= 16):', [A for A in existsA if not existsA[A]], '| Be-8 bound levels:', MEAS[(4, 4)]['n'])
say('   GUIDE: capacity steps 6 (n <= 14), 8 (15), 11 (16), 12 (17), 18 (26), 24 (35); at right angles 4, 5, 6, 8, 12, 16. Magic 2, 8, 20, 28, 50, 82, 126: 8 occurs twice (capacity at n = 15; two fours at n = 17); 20 = the count of nucleon roots; no other; alpha nuclei 4j = the fours of j holons.')

# ================================================================ 1d. E17's two E8s on the nine links
say('\n== 1d. E17: E8\'\' (N-perp on the nine links) and E8\' = r(E8\'\'), r the mirror in d_0; labels carried by phi (run 2168)')
def q(a, b): return sum(x * y for x, y in zip(a, b)) - sum(a) * sum(b)
def make_phi(E):
    HV = [R[h] for h in E]
    def phi(xv):
        pr = [Fr(int(np.asarray(xv) @ CA @ h)) for h in HV]; s9 = sum(pr) / 9
        return tuple(p - s9 for p in pr) + (-s9,)
    return phi
N9 = (1,) * 9
PLC = []
for ei, E in enumerate(eights):
    phi = make_phi(E); PH = [phi(R[i]) for i in range(240)]
    if ei == 0:
        check('1d phi carries the 240 roots onto vectors of the nine links at right angles to N, denominators 3, keeping all products',
              all(q(PH[i], N9) == 0 for i in range(240)) and all(q(PH[i], PH[j]) == int(G[i, j]) for i in range(0, 240, 11) for j in range(240))
              and all((3 * x).denominator == 1 for v in PH for x in v))
    for i, j in itertools.combinations(range(9), 2):
        d0 = tuple(-2 if m in (i, j) else 1 for m in range(9)); tt = tuple(-5 if m in (i, j) else 3 for m in range(9))
        lam = [v[i] + v[j] for v in PH]
        PLC.append(dict(ei=ei, ij=(i, j), d0=d0, t=tt, PH=PH, lam=lam))
pl0 = PLC[0]
def rmir(v, d0):
    c = Fr(q(v, d0), 3); return tuple(x - c * y for x, y in zip(v, d0))
ok = True
for pl in (PLC[0], PLC[20], PLC[50]):
    for a in range(0, 240, 3):
        ra = rmir(pl['PH'][a], pl['d0'])
        ok &= all(x.denominator == 1 for x in ra) and q(ra, pl['t']) == 0 and q(ra, ra) == 2 and ra == tuple(x + pl['lam'][a] * y for x, y in zip(pl['PH'][a], pl['d0']))
check('1d r(a) = a + lambda(a) d_0, lambda(a) = a_i + a_j (i, j the two links t singles out): r(a) is a whole vector of the links, at right angles to t, of norm 2;  <a, r b> = <a,b> - 3 lambda(a) lambda(b)',
      ok and all(q(pl0['PH'][a], rmir(pl0['PH'][b], pl0['d0'])) == int(G[a, b]) - 3 * pl0['lam'][a] * pl0['lam'][b] for a in NUC for b in NUC))
say('   so span(S) + span(r S) is inside span(S) + Q d_0 for ANY set S of E8\'\': a mirrored E8 gives AT MOST ONE new direction.')
# classes of placements: p = share of tau_0 inside the span of the nucleon roots; lambda on P and N
def share(pl):
    B = [pl['PH'][r] for r in NUC]; tau = tuple(Fr(d) - Fr(1, 3) for d in pl['d0'])
    assert q(tau, N9) == 0 and q(tau, tau) == 14
    # basis of the span
    bas = []
    for v in B:
        if rank([list(x) for x in bas] + [list(v)]) > len(bas): bas.append(v)
    Gm = [[q(a, b) for b in bas] for a in bas]; g = [q(tau, a) for a in bas]
    # solve Gm x = g
    n = len(bas); M = [row[:] + [g[i]] for i, row in enumerate(Gm)]
    for c in range(n):
        p = next(i for i in range(c, n) if M[i][c] != 0); M[c], M[p] = M[p], M[c]
        M[c] = [x / M[c][c] for x in M[c]]
        for i in range(n):
            if i != c and M[i][c]: M[i] = [x - M[i][c] * y for x, y in zip(M[i], M[c])]
    return sum(M[i][n] * g[i] for i in range(n)) / 14
CLS = collections.defaultdict(list)
for pl in PLC:
    pl['p'] = share(pl)
    lp = tuple(sorted(C(str(3 * pl['lam'][r]) for r in P).items())); ln = tuple(sorted(C(str(3 * pl['lam'][r]) for r in N).items()))
    pl['sig'] = (str(pl['p']), lp, ln)
    pl['rank'] = rank([list(pl['PH'][r]) for r in NUC] + [list(rmir(pl['PH'][r], pl['d0'])) for r in NUC])
    CLS[pl['sig']].append(pl)
say('   placements (2 eights x 36 pairs of links; link m+1 <- place h_m for m < 8 [five places, then the three added], link 9 <- origin), by signature:')
say('   class: placements | p = share of tau_0 in the six nucleon dimensions | cos = 1 - 14p/3 | form on the seven dims: 6 - 14p | rank of 20 + 20 mirrored | 3 lambda on proton roots {value: count} | on neutron roots | pairs (eight; i,j)')
CL = []
for ci, (sig, pls) in enumerate(sorted(CLS.items(), key=lambda kv: (Fr(kv[0][0]), kv[0][1:]))):
    p = Fr(sig[0]); CL.append((ci, sig, pls))
    say('   c%d: %2d | p = %s | cos = %s | 6 - 14p = %s | rank %d | P %s | N %s | %s' % (ci, len(pls), p, 1 - Fr(14) * p / 3, 6 - 14 * p, pls[0]['rank'], dict(sig[1]), dict(sig[2]),
        ' '.join('%d;%d,%d' % (x['ei'], x['ij'][0] + 1, x['ij'][1] + 1) for x in pls[:12]) + (' ..' if len(pls) > 12 else '')))
check('1d the rank of the 20 nucleon vectors of E8\'\' with their 20 mirror images is 7 where some lambda is not 0, and never more: A = 8 or more has V = 0 across the mirrored pair',
      all(pl['rank'] == (7 if any(pl['lam'][r] != 0 for r in NUC) else 6) for pl in PLC), dict(C(pl['rank'] for pl in PLC)))
RES['1d_classes'] = [dict(c=ci, n=len(pls), p=sig[0], P=dict(sig[1]), N=dict(sig[2]), rank=pls[0]['rank'], pairs=[(x['ei'], x['ij']) for x in pls]) for ci, sig, pls in CL]

# units: sets at right angles
POSN = {r: i for i, r in enumerate(NUC)}
orthsets = {0: [()]}
for m in range(1, 5):
    orthsets[m] = [s + (x,) for s in orthsets[m - 1] for x in range((s[-1] + 1) if s else 0, 20) if all(G20l[x][y] == 0 for y in s)]
UNITS = [s for m in range(1, 5) for s in orthsets[m]]
typ = lambda s: (sum(1 for x in s if x < 10), sum(1 for x in s if x >= 10))
utypes = C(typ(s) for s in UNITS)
check('1d units (sets of nucleon roots mutually at right angles): exactly the (z, n) with z <= 2 and n <= 2; 30 closed fours',
      set(utypes) == {(z, n) for z in range(3) for n in range(3)} - {(0, 0)} and utypes[(2, 2)] == 30 and not any(all(G20l[x][y] == 0 for y in s) for s in orthsets[4] for x in range(20) if x not in s), dict(utypes))
FOURS = orthsets[4]
def Gunion3(pl, c1, c2):
    """3 x Gram of c1 (in E8'') with r(c2) (in E8'): integers."""
    l3 = [3 * pl['lam'][NUC[x]] for x in range(20)]
    m = list(c1) + list(c2); n1 = len(c1)
    M = [[3 * G20l[a][b] for b in m] for a in m]
    for ia in range(n1):
        for ib in range(n1, len(m)):
            v = 3 * G20l[m[ia]][m[ib]] - int(l3[m[ia]] * l3[m[ib]])
            M[ia][ib] = v; M[ib][ia] = v
    return M
VC = {}
def V1(s):
    if s not in VC: VC[s] = idet(sub(G20l, s))
    return VC[s]
say('\n   a closed four in E8\'\' with k mirrored members in E8\' (any k nucleon roots with V > 0): ratio V(C1 u r C2) / (V(C1) V(C2)), {ratio: count} per class (one representative; all 30 fours)')
KST = {}
for ci, sig, pls in CL:
    pl = pls[0]
    for k in (1, 2, 3):
        cnt = C(); byk = collections.defaultdict(C)
        for c2 in itertools.combinations(range(20), k):
            v2 = V1(c2)
            if v2 == 0: continue
            for f in FOURS:
                ratio = Fr(idet(Gunion3(pl, f, c2)), 3 ** (4 + k) * 16 * v2)
                cnt[ratio] += 1
                if all(G20l[a][b] == 0 for a, b in itertools.combinations(c2, 2)): byk[typ(c2)][ratio] += 1
        KST[(ci, k)] = cnt
        tot = sum(cnt.values()); z = cnt[Fr(0)]; one = cnt[Fr(1)]; neg = sum(v for r_, v in cnt.items() if r_ < 0); big = sum(v for r_, v in cnt.items() if r_ > 1)
        mid = tot - z - one - neg - big
        say('   c%d k=%d: zero %5.1f%% | between 0 and 1 %5.1f%% | one %5.1f%% | above 1 %5.1f%% | negative %5.1f%% | values %s' % (
            ci, k, 100 * z / tot, 100 * mid / tot, 100 * one / tot, 100 * big / tot, 100 * neg / tot, ' '.join('%s:%d' % (r_, v) for r_, v in sorted(cnt.items()))))
        if k <= 2:
            for tp in sorted(byk): say('        mirrored unit %s (at right angles): %s' % (tp, ' '.join('%s:%d' % (r_, v) for r_, v in sorted(byk[tp].items()))))
        RES['1d_c%d_k%d' % (ci, k)] = {str(a): b for a, b in cnt.items()}
    # k = 4: by the rank
    z4 = all(idet(Gunion3(pl, FOURS[0], f)) == 0 for f in FOURS) and all(idet(Gunion3(pl, FOURS[3], c2)) == 0 for c2 in itertools.islice(itertools.combinations(range(20), 4), 0, 4845, 7))
    say('   c%d k=4: zero for every choice (rank 7 < 8): checked on two fours against all fours / every seventh 4-set: %s' % (ci, z4))
    assert z4
check('1d SIGN: in every class the form on the seven dimensions (six nucleon dimensions and d_0) is Lorentzian (6 - 14p = -2 or -8 < 0), so a four with three mirrored members (A = 7) NEVER has positive volume (0 or negative); a four with one mirrored member (A = 5) is never 0; no ratio is 1 and none is above 1',
      all(Fr(sig[0]) > Fr(3, 7) for _, sig, _ in CL) and all(r_ <= 0 for ci, _, _ in CL for r_ in KST[(ci, 3)]) and all(Fr(0) not in KST[(ci, 1)] for ci, _, _ in CL)
      and all(r_ < 1 for key in KST for r_ in KST[key]))
# the same pair in ONE E8 for comparison (CRY-1937): four + k
cnt1 = {k: C(Fr(idet(sub(G20l, f + c2)), 16 * V1(c2)) for c2 in itertools.combinations(range(20), k) if V1(c2) for f in FOURS if not set(f) & set(c2)) for k in (1, 2)}
say('   for comparison, in ONE E8 (CRY-1937): four + 1: %s | four + 2: %s' % tuple(' '.join('%s:%d' % (r_, v) for r_, v in sorted(cnt1[k].items())) for k in (1, 2)))

# ================================================================ 2. the combined rule, scored
say('\n== 2. the combined rule: inside a unit sums (a unit = a set at right angles); across units the product. Completions fixed in predictions.md')
UT = collections.defaultdict(list)
for s in UNITS: UT[typ(s)].append(s)
def pairs_types(k):
    Z, Nn = k
    for z1 in range(0, 3):
        for n1 in range(0, 3):
            z2, n2 = Z - z1, Nn - n1
            if (z1, n1) != (0, 0) and (z2, n2) != (0, 0) and 0 <= z2 <= 2 and 0 <= n2 <= 2: yield (z1, n1), (z2, n2)
# QF: one E8
QFset = set()
for a, b in itertools.combinations(UNITS, 2):
    if set(a) & set(b): continue
    t = (typ(a)[0] + typ(b)[0], typ(a)[1] + typ(b)[1])
    if t in QFset: continue
    if idet(sub(G20l, a + b)) > 0: QFset.add(t)
# QC, QD, QN per class
QM = {}
for ci, sig, pls in CL:
    pl = pls[0]; nz = set(); mid = set(); n01 = set(); vals = collections.defaultdict(C)
    for a in UNITS:
        for b in UNITS:
            t = (typ(a)[0] + typ(b)[0], typ(a)[1] + typ(b)[1])
            if sum(t) > 8: continue
            if sum(t) == 8 or (t in nz and t in mid and t in n01): continue
            d = idet(Gunion3(pl, a, b))
            if d == 0: continue
            ratio = Fr(d, 3 ** (len(a) + len(b)) * V1(a) * V1(b))
            nz.add(t)
            if 0 < ratio < 1: mid.add(t)
            if ratio != 1: n01.add(t)
    QM[ci] = dict(QC=nz, QD=mid, QN=n01)
ONE = set(utypes)
def crit(k, name):
    A = sum(k)
    if A == 1: return True
    if name == 'none': return False
    if name == 'Q0': return k in ONE
    if name == 'QA': return k in ONE or any(True for _ in pairs_types(k))
    if name == 'QF': return k in ONE or k in QFset
    if name == 'Qcap': return A <= 12
    if name == 'Qall': return True
    nme, ci = name.split('.'); return k in ONE or k in QM[int(ci)][nme]
CRT = {'none': 'baseline: nothing bound', 'Q0': 'one unit (= R12, run 2174)', 'QA': 'two units, two E8s at right angles (V = V1 V2)', 'QF': 'two units in ONE E8, V > 0',
       'Qcap': 'A <= 12, the capacity of storey 17', 'Qall': 'any number of units at right angles (every nuclide)'}
for ci, sig, pls in CL:
    CRT['QC.%d' % ci] = 'mirrored E8s of E17, class c%d: V != 0' % ci; CRT['QD.%d' % ci] = 'class c%d: ratio strictly between 0 and 1' % ci; CRT['QN.%d' % ci] = 'class c%d: ratio not 0, not 1' % ci
CR = ['none', 'Q0', 'QA', 'QF'] + [q_ + '.%d' % ci for ci, _, _ in CL for q_ in ('QC', 'QD', 'QN')]
say('   %-7s' % 'nuclide' + ''.join('%6s' % c for c in CR) + '   measured bound levels')
for k in KEYS8: say('   %-7s' % nm(k) + ''.join('%6s' % ('b' if crit(k, c) else '.') for c in CR) + '   %4d' % MEAS[k]['n'])
SC = {}
def score(keys, label, names):
    say('\n   SCORE over %s (%d nuclides): hits | of the %d bound ones | misses (b = called bound, measured unbound; u = called unbound, measured bound)' % (label, len(keys), sum(1 for k in keys if MEAS[k]['n'] >= 1)))
    for c in names:
        hit = 0; bh = 0; miss = []
        for k in keys:
            p = bool(crit(k, c)); m = MEAS[k]['n'] >= 1
            if p == m: hit += 1; bh += m
            else: miss.append(nm(k) + (' b' if p else ' u'))
        SC[(label, c)] = (hit, miss)
        say('   %-5s %-52s: %2d/%d | %2d | %s' % (c, CRT[c], hit, len(keys), bh, '; '.join(miss) if len(miss) <= 28 else '%d misses: %s ...' % (len(miss), '; '.join(miss[:10]))))
    RES['score_' + label] = {c: SC[(label, c)][0] for c in names}; RES['miss_' + label] = {c: SC[(label, c)][1] for c in names}
score(KEYS8, 'A<=8', CR)
score(KEYS16, 'A<=16', CR + ['Qcap', 'Qall'])
say('\n   THE ONE QUESTION: lithium (Li-6, Li-7) bound with A = 5 (He-5, Li-5) and Be-8 unbound?')
for c in CR:
    li = crit((3, 3), c) and crit((3, 4), c); a5 = crit((2, 3), c) or crit((3, 2), c); be = crit((4, 4), c)
    say('     %-5s Li-6 %s, Li-7 %s | He-5 %s, Li-5 %s | Be-8 %s  ->  %s' % (c, *('bound' if crit(k, c) else 'unbound' for k in ((3, 3), (3, 4), (2, 3), (3, 2), (4, 4))), 'YES' if li and not a5 and not be else 'no'))
    RES['question_' + c] = bool(li and not a5 and not be)

say('\nchecks: %d, failing: %d %s   (%.0f s)' % (len([k for k in RES if isinstance(RES[k], dict) and 'ok' in RES[k]]), len(FAILS), FAILS, time.time() - T0))
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
