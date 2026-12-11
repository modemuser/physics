# run 2162: which counted quantities of a cluster of pixels does the measured binding follow? (9 Dec 2026)
# PYTHONPATH=. .venv/bin/python sims/run2162/run.py > sims/run2162/out.txt
# Counts are exact integers. Everything set against the measured table is floats: a GUIDE, never a result.
import sys
sys.dont_write_bytecode = True
import csv, json, math, os, itertools, time
from math import comb
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import lil_matrix

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
CSV = os.path.join(ROOT, 'registry', 'data', 'iaea_ground_states.csv')
HERE = os.path.dirname(os.path.abspath(__file__))
OUT = {}
SYM = {}


def head(s):
    print('\n' + '=' * 112 + '\n' + s + '\n' + '=' * 112)


# ------------------------------------------------------------------------------------------------ the table
# run 2158's loader, widened to Z >= 0, N >= 0, A >= 2 (the deuteron, triton and helium-3 are needed); no rounding.
B = {}
for r in csv.DictReader(open(CSV)):
    try:
        Z, N = int(r['z']), int(r['n'])
    except ValueError:
        continue
    if Z + N < 2 or Z < 1 or N < 1 or not r['binding'].strip() or r['me_systematics'].strip() == 'Y':
        continue
    B[(Z, N)] = float(r['binding']) / 1000 * (Z + N)
    SYM[(Z, N)] = r['symbol'].strip()
Bd, Bt, Bh, Ba = B[(1, 1)], B[(1, 2)], B[(2, 1)], B[(2, 2)]
PUSH1 = Bt - Bh
head('0. THE TABLE AND THE UNITS (all from A <= 4)')
print(f'measured bindings loaded (A >= 2, Z, N >= 1, no systematics): {len(B)}; with Z, N >= 2 (run 2158 set): '
      f'{sum(1 for (z, n) in B if z >= 2 and n >= 2)}')
print(f'B(d) = {Bd:.4f}  B(t) = {Bt:.4f}  B(He-3) = {Bh:.4f}  B(He-4) = {Ba:.4f} MeV')
print(f'ratios to B(d): t {Bt/Bd:.3f}  He-3 {Bh/Bd:.3f}  He-4 {Ba/Bd:.3f};   B(t) - B(He-3) = {PUSH1:.4f} MeV (the push of one pair of protons)')
print(f'B(He-4)/6 = {Ba/6:.4f}   B(t)/3 = {Bt/3:.4f}   10 B(d) = {10*Bd:.3f}')
OUT['units'] = dict(Bd=Bd, Bt=Bt, Bh=Bh, Ba=Ba, push1=PUSH1)

# ------------------------------------------------------------------------------------------------ the net of twelve
R = 2
SITES = [(x, y, z) for x in range(-R, R + 1) for y in range(-R, R + 1) for z in range(-R, R + 1) if (x + y + z) % 2 == 0]
IDX = {s: i for i, s in enumerate(SITES)}
NB = [v for v in itertools.product((-1, 0, 1), repeat=3) if sum(abs(c) for c in v) == 2]
assert len(NB) == 12


def adj(a, b):
    d = tuple(abs(a[i] - b[i]) for i in range(3))
    return sorted(d) == [0, 1, 1]


EDG = [(i, j) for i, a in enumerate(SITES) for j, b in enumerate(SITES) if i < j and adj(a, b)]
ES = set(EDG)
NBR = {i: set() for i in range(len(SITES))}
for i, j in EDG:
    NBR[i].add(j); NBR[j].add(i)
TRI = [(i, j, k) for (i, j) in EDG for k in NBR[i] & NBR[j] if k > j]
TET = [(i, j, k, l) for (i, j, k) in TRI for l in NBR[i] & NBR[j] & NBR[k] if l > k]


def counts(cl):
    """edges, triangles, tetrahedra of a set of sites (tuples) on the net of twelve"""
    cl = list(cl); S = set(cl)
    nb = {a: [tuple(a[i] + v[i] for i in range(3)) for v in NB] for a in cl}
    nb = {a: set(b for b in nb[a] if b in S) for a in cl}
    e = sum(len(nb[a]) for a in cl) // 2
    t = sum(len(nb[a] & nb[b]) for a in cl for b in nb[a]) // 6
    q = sum(len(nb[a] & nb[b] & nb[c]) for a in cl for b in nb[a] for c in nb[a] & nb[b]) // 24
    return e, t, q


def densest(n, tl=240):
    """most edges, then most triangles, then most tetrahedra, among n sites of the box |x|,|y|,|z| <= 2 (63 sites)"""
    ns, ne, nt, nq = len(SITES), len(EDG), len(TRI), len(TET)
    nv = ns + ne + nt + nq
    c = np.zeros(nv); c[ns:ns + ne] = -10000; c[ns + ne:ns + ne + nt] = -100; c[ns + ne + nt:] = -1
    rows = sum(len(g) for G in (EDG, TRI, TET) for g in G) + 1
    A = lil_matrix((rows, nv)); r = 0
    for off, G in ((ns, EDG), (ns + ne, TRI), (ns + ne + nt, TET)):
        for m, g in enumerate(G):
            for i in g:
                A[r, off + m] = 1; A[r, i] = -1; r += 1
    A[r, :ns] = 1
    lo = np.full(rows, -np.inf); hi = np.zeros(rows); lo[r] = hi[r] = n
    integ = np.zeros(nv); integ[:ns] = 1
    res = milp(c, constraints=LinearConstraint(A.tocsr(), lo, hi), integrality=integ, bounds=Bounds(0, 1),
               options=dict(time_limit=tl))
    if res.x is None:
        return None, 'no solution'
    cl = [SITES[i] for i in range(ns) if res.x[i] > 0.5]
    return cl, ('exact in the box' if res.status == 0 else 'a bound (time limit)')


def animals(nmax):
    """every connected cluster through the origin region, by brute force, as a cross-check (to 6 sites)"""
    best = {1: (0, 0, 0)}
    cur = {frozenset([(0, 0, 0)])}
    for n in range(2, nmax + 1):
        nxt = set()
        for cl in cur:
            for a in cl:
                for v in NB:
                    b = tuple(a[i] + v[i] for i in range(3))
                    if b not in cl:
                        s = cl | {b}
                        m = tuple(min(p[i] for p in s) for i in range(3))
                        nxt.add(frozenset(tuple(p[i] - m[i] for i in range(3)) for p in s))
        cur = nxt
        best[n] = max((10000 * e + 100 * t + q, (e, t, q)) for e, t, q in (counts(cl) for cl in cur))[1]
        best[('n', n)] = len(cur)
    return best


head('1. COUNTS OF THE DENSEST CLUSTERS ON THE NET OF TWELVE NEIGHBOURS (x + y + z even)')
t0 = time.time()
AN = animals(6)
FCC = {1: (0, 0, 0)}; FCCSTAT = {1: 'exact'}
NEX = 16
for n in range(2, NEX + 1):
    cl, st = densest(n)
    FCC[n] = counts(cl); FCCSTAT[n] = st
print('brute force over every connected cluster (translation classes: ' +
      ', '.join(f'{n}: {AN[("n", n)]}' for n in range(2, 7)) + ') agrees with the integer programme: ',
      all(AN[n] == FCC[n] for n in range(2, 7)))
assert all(AN[n] == FCC[n] for n in range(2, 7))
print(f'integer programme (most edges, then triangles, then fours; box of 63 sites), {time.time()-t0:.0f} s')
print('  n   edges E  triangles T  fours Q   status          simplex C(n,2), C(n,3), C(n,4)')
for n in range(1, NEX + 1):
    e, t, q = FCC[n]
    sx = f'{comb(n,2):3d} {comb(n,3):3d} {comb(n,4):3d}' if n <= 9 else '   (no simplex above nine)'
    print(f' {n:2d}   {e:4d}     {t:4d}        {q:3d}      {FCCSTAT[n]:<16s} {sx}')
OUT['fcc_counts'] = {n: dict(E=FCC[n][0], T=FCC[n][1], Q=FCC[n][2], status=FCCSTAT[n]) for n in FCC}


# greedy clusters beyond the exact ones: a lower bound on the most edges; also the mean of 1/distance over pairs
def greedy(nmax):
    best = None
    seeds = [[(0, 0, 0)], [(0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1)], [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)]]
    outs = []
    for seed in seeds:
        cl = list(seed); S = set(cl)
        gain = {}
        def touch(a):
            for v in NB:
                b = tuple(a[i] + v[i] for i in range(3))
                if b not in S:
                    gain[b] = gain.get(b, 0) + 1
        for a in cl:
            touch(a)
        E = {len(cl): counts(cl)[0]}
        order = list(cl)
        cen = np.mean(np.array(cl, float), 0)
        while len(cl) < nmax:
            g = max(gain.values())
            cand = [b for b in gain if gain[b] == g]
            c0 = np.mean(np.array(cl, float), 0)
            b = min(cand, key=lambda p: (sum((p[i] - c0[i]) ** 2 for i in range(3)), p))
            del gain[b]; cl.append(b); S.add(b); touch(b)
            E[len(cl)] = E[len(cl) - 1] + g
        outs.append((cl, E))
    return outs


NMAX = 280
GR = greedy(NMAX)
EG = {n: max(E.get(n, 0) for _, E in GR) for n in range(1, NMAX + 1)}
EG[1] = 0; EG[2] = 1; EG[3] = 3
print('\ngreedy growth (three seeds; a lower bound on the most edges) against the exact counts: ' +
      ', '.join(f'{n}: {EG[n]}/{FCC[n][0]}' for n in range(4, NEX + 1)))
EDGES = {n: (FCC[n][0] if n <= NEX else EG[n]) for n in range(1, NMAX + 1)}
print('edges used from 17 on are the greedy bound; e.g. ' + ', '.join(f'{n}: {EDGES[n]} (6n - {6*n-EDGES[n]} = 6n - {(6*n-EDGES[n])/n**(2/3):.2f} n^(2/3))' for n in (19, 38, 55, 79, 140, 208, 270)))
# mean inverse distance over the pairs of a cluster, in units of one link (coordinate distance sqrt 2)
GC = GR[1][0]                                   # the pile grown from a tetrahedron
P = np.array(GC, float)
S1 = {1: 0.0}
D = np.sqrt(((P[:, None, :] - P[None, :, :]) ** 2).sum(-1) / 2)
with np.errstate(divide='ignore'):
    INV = np.where(D > 0, 1 / D, 0)
for n in range(2, NMAX + 1):
    S1[n] = INV[:n, :n].sum() / (n * (n - 1))
print('mean of 1/distance over the pairs of n pixels (links), S1(n): ' + ', '.join(f'{n}: {S1[n]:.4f}' for n in (2, 3, 4, 8, 16, 40, 100, 208)) +
      f';  S1 n^(1/3) at 208: {S1[208]*208**(1/3):.3f} (uniform ball on this net: 2.171)')


def Efr(u):
    """edges of the densest cluster at a fractional number of units: straight between whole numbers (a choice)"""
    f = int(math.floor(u)); w = u - f
    return EDGES[max(f, 1)] * (1 - w) + EDGES[f + 1] * w if f >= 1 else 0.0


# ------------------------------------------------------------------------------------------------ 1. light nuclei
head('1a. LIGHT NUCLEI: the most bound measured nucleus of each A against exact counts (STRUCTURE: the counts; GUIDE: every ratio)')
light = {}
for A in range(2, 17):
    c = [(B[k], k) for k in B if sum(k) == A]
    light[A] = max(c)
print('simplex (s): E = C(A,2), T = C(A,3), Q = C(A,4), one set of mutually adjacent pixels, A <= 9;  net of twelve (f): densest cluster')
print('  A  nucl    B MeV   B/B(d)   step    | Es  Ts  Qs   B/Es   B/(Es+Ts) | Ef  Tf  Qf   B/Ef   B/(Ef+Tf)  step/new links')
prev = 0
for A in range(2, 17):
    b, (z, n) = light[A]
    e, t, q = FCC[A]
    if A <= 9:
        es, ts, qs = comb(A, 2), comb(A, 3), comb(A, 4)
        sx = f'{es:3d} {ts:3d} {qs:3d}  {b/es:6.3f}  {b/(es+ts):6.3f}  '
    else:
        sx = ' ' * 30
    de = e - FCC[A - 1][0]
    print(f' {A:2d}  {SYM[(z,n)]+"-"+str(A):6s} {b:8.3f}  {b/Bd:6.2f}  {b-prev:6.2f}   |{sx}|{e:3d} {t:3d} {q:3d}  {b/e:6.3f}  {b/(e+t):6.3f}     {(b-prev)/de:6.2f} ({de})')
    prev = b
OUT['light'] = {A: dict(Z=light[A][1][0], N=light[A][1][1], B=light[A][0]) for A in light}
print(f'unbound steps in the table: He-5 against He-4 + n: {B[(2,3)]-Ba:+.3f} MeV; Li-5 against He-4 + p: {B[(3,2)]-Ba:+.3f}; '
      f'Be-8 against two He-4: {B[(4,4)]-2*Ba:+.3f}')

head('1b. THE FIRST THREE: d : t : He-4 (and He-3) against the natural exact candidates; no fit, unit = B(d)')
cands = [
    ('edges C(A,2)', (1, 3, 6)),
    ('triangles C(A,3)  [unit B(t)]', (0, 1, 4)),
    ('edges + triangles = C(k,2)+C(k,3), closed threes on k places (CRY-1872)', (1, 4, 10)),
    ('closed threes, most over slots (run 2156)', (1, 4, 16)),
    ('edges + triangles + fours = 2^A - A - 1', (1, 4, 11)),
    ('edges x (A - 1)', (1, 6, 18)),
    ('edges of unlike kind (p-n links only)', (1, 2, 4)),
    ('A x edges / 2', (1, 4.5, 12)),
    ('3^(A-2)', (1, 3, 9)),
    ('geometric mean of 1,4,10 and 1,4,16 (not a count; shown because the data sit there)', (1, 4, math.sqrt(160))),
]
meas = (1, Bt / Bd, Ba / Bd)
meas_nc = (1, (Bt + Bh) / 2 / Bd, Ba / Bd)
print(f'measured:  d : t : He-4 = 1 : {meas[1]:.3f} : {meas[2]:.3f}     with (t + He-3)/2: 1 : {meas_nc[1]:.3f} : {meas[2]:.3f};   He-4 / t = {Ba/Bt:.3f}')
print('candidate                                                                             counts        t: meas/count   He-4: meas/count   He-4/t: meas/count')
rowsb = []
for name, c in cands:
    if c[0] == 0:
        r4 = (Ba / Bt) / (c[2] / c[1])
        print(f'{name:84s} {str(c):14s}      (unit)          {Ba/Bt/c[2]*c[1]:6.3f}              {r4:6.3f}')
        rowsb.append((name, None, r4, r4))
    else:
        rt = meas[1] / c[1]; r4 = meas[2] / c[2]
        print(f'{name:84s} {str(tuple(round(x,2) for x in c)):14s}   {rt:6.3f}          {r4:6.3f}              {r4/rt:6.3f}')
        rowsb.append((name, rt, r4, r4 / rt))
OUT['first_three'] = [dict(name=a, t=b, he4=c, he4_over_t=d) for a, b, c, d in rowsb]
print(f'\nthe two candidates of the algebra at He-4: measured {meas[2]:.3f}; 16 is {100*(16/meas[2]-1):+.1f} per cent, 10 is {100*(10/meas[2]-1):+.1f} per cent; '
      f'in logs {math.log(16/meas[2]):+.3f} and {math.log(10/meas[2]):+.3f}')
print(f'with the push of the proton pair added back to He-4 (B + {PUSH1:.3f}, one pair one link apart: a reading): {(Ba+PUSH1)/Bd:.3f}; '
      f'16: {100*(16*Bd/(Ba+PUSH1)-1):+.1f} per cent, 10: {100*(10*Bd/(Ba+PUSH1)-1):+.1f} per cent')

head('1c. UNITS FOR A LINK, A TRIANGLE AND A FOUR FIXED AT A <= 4 (three units, three nuclei, no freedom), then A = 5..16 with no fit')
a_ = Bd; b_ = Bt - 3 * Bd; q_ = Ba - 6 * Bd - 4 * b_
print(f'B = a E + b T + q Q with a = B(d) = {a_:.4f}, b = B(t) - 3 B(d) = {b_:.4f} ({b_/Bd:.3f} B(d)), q = B(He-4) - 6a - 4b = {q_:.4f} ({q_/Bd:.3f} B(d))')
print(f'  (the four has {q_:.2f} MeV that pairs and triangles at the deuteron and triton rates do not give: {100*q_/Ba:.0f} per cent of it)')
print('  A  nucl     B      | simplex: aE+bT+qQ  ratio | net of twelve: aE  ratio   aE+bT  ratio   aE+bT+qQ  ratio   (Ba/6) E  ratio')
rowc = {}
for A in range(2, 17):
    b, (z, n) = light[A]
    e, t, q = FCC[A]
    if A <= 9:
        ps = a_ * comb(A, 2) + b_ * comb(A, 3) + q_ * comb(A, 4)
        sx = f'{ps:9.1f}   {ps/b:6.2f}'
    else:
        ps = None; sx = ' ' * 18
    p1 = a_ * e; p2 = p1 + b_ * t; p3 = p2 + q_ * q; p4 = Ba / 6 * e
    print(f' {A:2d}  {SYM[(z,n)]+"-"+str(A):6s} {b:8.2f} |      {sx}  |       {p1:7.1f} {p1/b:5.2f}  {p2:7.1f} {p2/b:5.2f}   {p3:7.1f}  {p3/b:5.2f}    {p4:7.1f} {p4/b:5.2f}')
    rowc[A] = dict(B=b, simplex=ps, fE=p1, fET=p2, fETQ=p3, fE_alpha_rate=p4)
OUT['light_three_units'] = rowc

head('1d. FOURS AS UNITS: N = Z even-even nuclei, u = A/4 helium-4 units on the net of twelve; links P(u), triangles, fours of units')
print('excess = B - u B(He-4);  push = [B(t)-B(He-3)] C(Z,2) S1(A) with a nucleon a pixel (a reading, no adjusted number)')
print('  u   nucl      B        excess   step   P  T  Q   excess/P   /B(d)   excess/(P+T)   (excess+push)/P   /B(d)   /(B(He-4)/6)')
rowd = {}
u = 1
prev = 0
while (2 * u, 2 * u) in B:
    b = B[(2 * u, 2 * u)]
    ex = b - u * Ba
    if u <= NEX:
        e, t, q = FCC[u]
    else:
        e, t, q = EDGES[u], None, None
    push = PUSH1 * comb(2 * u, 2) * S1[4 * u]
    if u == 1:
        print(f' {u:2d}  {SYM[(2*u,2*u)]+"-"+str(4*u):6s} {b:9.3f}  {ex:8.3f}')
    else:
        tq = f'{t:2d} {q:2d}' if t is not None else ' .  .'
        ept = f'{ex/(e+t):7.3f}' if t is not None else '      .'
        print(f' {u:2d}  {SYM[(2*u,2*u)]+"-"+str(4*u):6s} {b:9.3f}  {ex:8.3f}  {ex-prev:6.2f}  {e:2d} {tq}   {ex/e:7.3f}   {ex/e/Bd:5.3f}    {ept}        {(ex+push)/e:7.3f}        {(ex+push)/e/Bd:5.3f}    {(ex+push)/e/(Ba/6):5.3f}')
    rowd[u] = dict(B=b, excess=ex, P=e, T=t, Q=q, per_link=(ex / e if e else None), gross_per_link=((ex + push) / e if e else None))
    prev = ex; u += 1
OUT['alpha_nuclei'] = rowd
v = [rowd[u]['per_link'] for u in range(3, 11)]
print(f'u = 3..10: excess per link {min(v):.3f} to {max(v):.3f}, mean {np.mean(v):.3f} MeV = {np.mean(v)/Bd:.3f} B(d)')
v2 = [rowd[u]['per_link'] for u in range(3, min(15, max(rowd) + 1))]
print(f'u = 3..14: {min(v2):.3f} to {max(v2):.3f}, mean {np.mean(v2):.3f} = {np.mean(v2)/Bd:.3f} B(d);  behind u = 14: ' +
      ', '.join(f'{u}: {rowd[u]["per_link"]:.2f}' for u in sorted(rowd) if u > 14))

# ------------------------------------------------------------------------------------------------ 2. what depends on kind
head('2a. MIRROR NUCLEI: B(neutron-rich) - B(proton-rich) against a count with NO adjusted number')
print('count: [C(Z>,2) - C(Z<,2)] proton pairs more, each worth [B(t) - B(He-3)] x S1(k), S1 = mean 1/distance over the pairs of k pixels (links)')
print('reading N: a nucleon a pixel, k = A.  reading D: a pair a pixel, k = ceil(A/2).  ball: uniform ball formula 2.171 / A^(1/3)')
rows2 = []
for (z, n) in sorted(B, key=lambda k: (sum(k), k)):
    if z > n and (n, z) in B and z - n in (1, 2):
        A = z + n
        d = B[(n, z)] - B[(z, n)]
        dp = comb(z, 2) - comb(n, 2)
        mN = PUSH1 * dp * S1[A]; mD = PUSH1 * dp * S1[(A + 1) // 2] if A >= 3 else float('nan')
        rows2.append((A, z, n, d, dp, mN, mD))
print('  A   pair            measured   pairs   reading N   meas/N   reading D   meas/D')
for A, z, n, d, dp, mN, mD in rows2:
    if z - n == 1 and (A <= 21 or A % 8 == 7 or A > 63):
        print(f' {A:3d}  {SYM[(n,z)]:2s}-{SYM[(z,n)]:2s} (T=1/2)   {d:8.3f}   {dp:4d}   {mN:8.3f}   {d/mN:6.3f}   {mD:8.3f}   {d/mD:6.3f}')


def band(sel, lab):
    r = [x for x in rows2 if sel(x)]
    if not r:
        return
    rn = np.array([x[3] / x[5] for x in r]); rd = np.array([x[3] / x[6] for x in r])
    print(f'{lab:34s} n = {len(r):3d}   meas/N: mean {rn.mean():.3f}, spread {rn.std():.3f}, range {rn.min():.3f} to {rn.max():.3f}   '
          f'meas/D: mean {rd.mean():.3f}, spread {rd.std():.3f}')
    OUT.setdefault('mirror', {})[lab] = dict(n=len(r), N_mean=float(rn.mean()), N_sd=float(rn.std()), D_mean=float(rd.mean()), D_sd=float(rd.std()))


band(lambda x: x[1] - x[2] == 1, 'T = 1/2, all')
band(lambda x: x[1] - x[2] == 1 and x[0] <= 15, 'T = 1/2, A 3..15')
band(lambda x: x[1] - x[2] == 1 and 16 <= x[0] <= 39, 'T = 1/2, A 17..39')
band(lambda x: x[1] - x[2] == 1 and x[0] >= 40, 'T = 1/2, A 41 up')
band(lambda x: x[1] - x[2] == 2, 'T = 1, all')
band(lambda x: x[1] - x[2] == 2 and x[0] >= 16, 'T = 1, A 16 up')
r = [x for x in rows2 if x[1] - x[2] == 1 and x[0] >= 5]
rb = np.array([x[3] / (PUSH1 * x[4] * 2.171 / x[0] ** (1 / 3)) for x in r])
print(f'T = 1/2 against the uniform ball (A >= 5): mean {rb.mean():.3f}, spread {rb.std():.3f}')
# one adjusted number: the unit
k1 = np.array([x[3] for x in r]); c1 = np.array([x[4] * S1[x[0]] for x in r])
un = (k1 * c1).sum() / (c1 * c1).sum()
print(f'GUIDE (one adjusted number): the unit the mirror pairs A >= 5 would take with reading N: {un:.4f} MeV = {un/PUSH1:.3f} [B(t)-B(He-3)]; '
      f'left over mean size {np.abs(k1 - un*c1).mean():.3f} MeV of mean {k1.mean():.2f}')
OUT['mirror_unit_fit'] = float(un)

head('2b. THE PAIRING STAIRCASE: odd-even step against a count per pair')
print('step_n(Z,N) = (-1)^N [2 B(Z,N) - B(Z,N-1) - B(Z,N+1)] / 2, likewise step_p; medians by size')
dn, dp_ = [], []
for (z, n) in B:
    if (z, n - 1) in B and (z, n + 1) in B and z >= 2 and n >= 3:
        dn.append((z + n, (-1) ** n * (2 * B[(z, n)] - B[(z, n - 1)] - B[(z, n + 1)]) / 2, z % 2))
    if (z - 1, n) in B and (z + 1, n) in B and n >= 2 and z >= 3:
        dp_.append((z + n, (-1) ** z * (2 * B[(z, n)] - B[(z - 1, n)] - B[(z + 1, n)]) / 2, n % 2))
print('  A range     n      step_n   step_p   mean/B(d)   mean x A^(1/3)/B(d)   mean x A^(1/2)/B(d)   step_n: other kind even / odd')
pr = {}
for lo, hi in [(4, 8), (9, 15), (16, 27), (28, 39), (40, 59), (60, 99), (100, 149), (150, 208), (209, 400)]:
    a = [x for x in dn if lo <= x[0] <= hi]; b = [x for x in dp_ if lo <= x[0] <= hi]
    if not a or not b:
        continue
    mn = np.median([x[1] for x in a]); mp = np.median([x[1] for x in b]); m = (mn + mp) / 2
    Am = np.median([x[0] for x in a + b])
    ev = np.median([x[1] for x in a if x[2] == 0]); od = np.median([x[1] for x in a if x[2] == 1])
    print(f'  {lo:3d}-{hi:3d}  {len(a)+len(b):5d}    {mn:6.3f}   {mp:6.3f}    {m/Bd:6.3f}        {m*Am**(1/3)/Bd:6.3f}                {m*Am**0.5/Bd:6.3f}              {ev:6.3f} / {od:6.3f}')
    pr[f'{lo}-{hi}'] = dict(step_n=float(mn), step_p=float(mp), over_Bd=float(m / Bd), xA13=float(m * Am ** (1 / 3) / Bd), xA12=float(m * Am ** 0.5 / Bd))
OUT['pairing'] = pr
print(f'for scale: B(d) = {Bd:.3f}; B(d)/2 = {Bd/2:.3f}; the step in He-4 to He-6 region is dominated by the four itself: '
      f'B(He-4) - B(t) = {Ba-Bt:.2f}, B(t) - B(d) = {Bt-Bd:.2f}, B(d) = {Bd:.2f}')

head('2c. THE COST OF UNEQUAL KINDS: the coefficient of (N - Z)^2 / A read from odd-A isobars, no fit')
print('for odd A:  -[B(Z+1) + B(Z-1) - 2 B(Z)] = 8 a / A + (push of one more pair);  a = A (-D2 - push'') / 8')
print("push'' = [B(t)-B(He-3)] S1(A) (reading N, no adjusted number); also with no push taken off, and with the mirror-fitted unit (GUIDE)")
sy = []
for (z, n) in B:
    A = z + n
    if A % 2 == 1 and (z - 1, n + 1) in B and (z + 1, n - 1) in B and A >= 5:
        d2 = B[(z + 1, n - 1)] + B[(z - 1, n + 1)] - 2 * B[(z, n)]
        sy.append((A, A * (-d2 - PUSH1 * S1[A]) / 8, A * (-d2) / 8, A * (-d2 - un * S1[A]) / 8))
print('  A range      n     a (push off, reading N)  median, quartiles     a / 10 B(d)    a (no push off)   a (mirror-fitted unit)')
sr = {}
for lo, hi in [(5, 15), (17, 39), (41, 59), (61, 99), (101, 149), (151, 207), (209, 400), (5, 400), (61, 400)]:
    a = np.array([x[1:] for x in sy if lo <= x[0] <= hi])
    if len(a) == 0:
        continue
    q1, md, q3 = np.percentile(a[:, 0], [25, 50, 75])
    print(f'  {lo:3d}-{hi:3d}   {len(a):5d}        {md:7.2f}   ({q1:6.2f} to {q3:6.2f})                  {md/(10*Bd):6.3f}         {np.median(a[:,1]):7.2f}          {np.median(a[:,2]):7.2f}')
    sr[f'{lo}-{hi}'] = dict(n=len(a), a_med=float(md), ratio=float(md / (10 * Bd)), a_nopush=float(np.median(a[:, 1])), a_fitunit=float(np.median(a[:, 2])))
OUT['symmetry'] = sr
print(f'candidates on file: 10 B(d) = {10*Bd:.2f} (CRY-1870); 20 ln 2 B(d) = {20*math.log(2)*Bd:.2f} is the weight of the bit form, whose second order is (2/ln 2)(N-Z)^2/A: {20*math.log(2)*Bd/(2*math.log(2)):.2f}')

# ------------------------------------------------------------------------------------------------ 3. heavier nuclei, a guide
head('3. HEAVIER NUCLEI (A GUIDE ONLY): units from A <= 4, nothing adjusted on the rest; miss by region against five fitted terms')
KS = sorted(k for k in B if k[0] >= 2 and k[1] >= 2)
Zs = np.array([k[0] for k in KS]); Ns = np.array([k[1] for k in KS]); As = Zs + Ns
Y = np.array([B[k] for k in KS])
# the yardstick: run 2158's five terms, least squares on the same nuclei
dl = np.where((Zs % 2 == 0) & (Ns % 2 == 0), 1, np.where((Zs % 2 == 1) & (Ns % 2 == 1), -1, 0))
X5 = np.stack([As, -As ** (2 / 3), -Zs * (Zs - 1) / As ** (1 / 3), -(Ns - Zs) ** 2 / As, dl / np.sqrt(As)], 1).astype(float)
c5, *_ = np.linalg.lstsq(X5, Y, rcond=None)
F5 = X5 @ c5
print(f'yardstick: five terms fitted on the {len(KS)}: a_V {c5[0]:.3f}, a_S {c5[1]:.3f}, a_C {c5[2]:.4f}, a_A {c5[3]:.3f}, a_P {c5[4]:.3f}; mean miss {np.abs(F5-Y).mean():.3f} MeV (run 2158: 2.506)')
S1a = np.array([S1[a] for a in As])
PUSH = PUSH1 * Zs * (Zs - 1) / 2 * S1a                         # reading N
SYMC = 10 * Bd * (Ns - Zs) ** 2 / As
EN = np.array([EDGES[a] for a in As], float)                    # links between nucleon pixels
EU = np.array([Efr(a / 4) for a in As])                         # links between fours
U = As / 4
MOD = {
    'X1  B(d) x links, a nucleon a pixel':                             Bd * EN,
    'X1c X1 - push - 10 B(d)(N-Z)^2/A':                                Bd * EN - PUSH - SYMC,
    'X2  fours + B(d) x links between fours':                          U * Ba + Bd * EU,
    'X2c X2 - push - symmetry':                                        U * Ba + Bd * EU - PUSH - SYMC,
    'X3  every link at B(He-4)/6: fours + links between fours':        Ba / 6 * (6 * U + EU),
    'X3c X3 - push - symmetry':                                        Ba / 6 * (6 * U + EU) - PUSH - SYMC,
    'X4c nucleon pixels, links at B(He-4)/6, - push - symmetry':       Ba / 6 * EN - PUSH - SYMC,
}
BINS = [(4, 15), (16, 39), (40, 99), (100, 149), (150, 208), (209, 400)]
print('\nmean signed miss (expression - measured), MeV, and in brackets the mean size of the miss; five terms last')
print(f'{"expression":62s}' + ''.join(f'{f"A {lo}-{hi}":>18s}' for lo, hi in BINS) + f'{"all":>16s}')
res3 = {}
for name, pred in list(MOD.items()) + [('five fitted terms (yardstick)', F5)]:
    line = f'{name:62s}'
    res3[name] = {}
    for lo, hi in BINS + [(4, 400)]:
        s = (As >= lo) & (As <= hi)
        d = pred[s] - Y[s]
        line += f'{d.mean():+9.1f} ({np.abs(d).mean():6.1f})'
        res3[name][f'{lo}-{hi}'] = dict(signed=float(d.mean()), size=float(np.abs(d).mean()))
    print(line)
OUT['heavy'] = res3
print('\nN = Z even-even only (no cost of kind), expression - measured:')
print('  A    nucl      B       X2      X2c      X3c     X1c    five')
for i, k in enumerate(KS):
    if k[0] == k[1] and k[0] % 2 == 0:
        print(f' {As[i]:3d}  {SYM[k]+"-"+str(As[i]):7s} {Y[i]:8.2f} ' + ' '.join(f'{MOD[m][i]-Y[i]:+7.1f}' for m in list(MOD)[2:3] + list(MOD)[3:4] + list(MOD)[5:6] + list(MOD)[1:2]) + f' {F5[i]-Y[i]:+7.1f}')

print('\nWhat a link would have to be worth (GUIDE; one adjusted number each): (B + push + symmetry [- u B(He-4)]) / links, medians by region')
print(f'{"reading":64s}' + ''.join(f'{f"A {lo}-{hi}":>12s}' for lo, hi in BINS))
G = Y + PUSH + SYMC
need = {
    'a nucleon a pixel: (B + push + sym) / links':                                  G / EN,
    'fours with their own binding: (B + push + sym - u B(He-4)) / links between fours': np.where(EU > 0, (G - U * Ba) / np.where(EU > 0, EU, 1), np.nan),
    'fours, one worth for all links: (B + push + sym) / (6u + links between)':      G / (6 * U + EU),
    'a nucleon a pixel, no push or sym taken off: B / links':                       Y / EN,
}
res4 = {}
for name, vv in need.items():
    line = f'{name:64s}'[:84].ljust(84) if len(name) > 64 else f'{name:64s}'
    res4[name] = {}
    for lo, hi in BINS:
        s = (As >= lo) & (As <= hi) & np.isfinite(vv)
        m = np.median(vv[s]); line += f'{m:12.3f}'
        res4[name][f'{lo}-{hi}'] = float(m)
    print(line)
print(f'for scale: B(d) = {Bd:.3f}, B(t)/3 = {Bt/3:.3f}, B(He-4)/6 = {Ba/6:.3f}, [B(He-4) - 2 B(d)]/4 = {(Ba-2*Bd)/4:.3f}, B(t) - B(d) = {Bt-Bd:.3f}')
OUT['link_needed'] = res4
# the same with the push at the unit the mirror pairs take (one adjusted number), to see what the push reading costs
PUSHg = un * Zs * (Zs - 1) / 2 * S1a
Gg = Y + PUSHg + SYMC
line = f'{"a nucleon a pixel, push at the mirror-fitted unit (GUIDE)":64s}'
for lo, hi in BINS:
    s = (As >= lo) & (As <= hi)
    line += f'{np.median((Gg / EN)[s]):12.3f}'
print(line)
# surface: pixels with fewer neighbours. 6A - links = the missing links at the surface
print('\nthe surface as missing links: links = 6 n - m(n); with a link at v the surface term is v m(A). m(A)/A^(2/3) of the clusters used: ' +
      ', '.join(f'{a}: {(6*a-EDGES[a])/a**(2/3):.2f}' for a in (16, 40, 100, 208)))
print(f'  five terms: a_V / 6 = {c5[0]/6:.3f} MeV a link in the bulk; a_S / (m/A^(2/3) at 208) = {c5[1]/((6*208-EDGES[208])/208**(2/3)):.3f} MeV a missing link; '
      f'a_C / (push unit x 2.171 / 2) = {c5[2]/(PUSH1*2.171/2):.3f}')
OUT['five_terms'] = [float(x) for x in c5]

head('3b. ADDED AFTER SEEING 3 (POST HOC, not predicted; a GUIDE): a link between nucleon pixels at B(t)/3, the triton\'s worth a link')
X5 = Bt / 3 * EN - PUSH - SYMC
X5g = Bt / 3 * EN - PUSHg - SYMC
print('X5 = [B(t)/3] x links(A) - [B(t)-B(He-3)] C(Z,2) S1(A) - 10 B(d) (N-Z)^2/A : three units from A <= 4, nothing adjusted; expression - measured')
print(f'{"":50s}' + ''.join(f'{f"A {lo}-{hi}":>18s}' for lo, hi in BINS) + f'{"all":>16s}')
for name, pred in (('X5', X5), ('X5 with the push at the mirror-fitted unit (1 adj.)', X5g), ('five fitted terms', F5)):
    line = f'{name:50s}'
    OUT.setdefault('x5', {})[name] = {}
    for lo, hi in BINS + [(4, 400)]:
        s = (As >= lo) & (As <= hi); d = pred[s] - Y[s]
        line += f'{d.mean():+9.1f} ({np.abs(d).mean():6.1f})'
        OUT['x5'][name][f'{lo}-{hi}'] = dict(signed=float(d.mean()), size=float(np.abs(d).mean()))
    print(line)
vv = G / EN
print('the link needed, a nucleon a pixel, quartiles by region: ' + '; '.join(
    f'{lo}-{hi}: {np.percentile(vv[(As>=lo)&(As<=hi)],25):.3f} / {np.median(vv[(As>=lo)&(As<=hi)]):.3f} / {np.percentile(vv[(As>=lo)&(As<=hi)],75):.3f}' for lo, hi in BINS))
s16 = As >= 16
print(f'A >= 16: median {np.median(vv[s16]):.4f}, mean {vv[s16].mean():.4f}, spread {vv[s16].std():.4f}; B(t)/3 = {Bt/3:.4f}; relative miss of X5 at A >= 16: mean {((X5-Y)/Y)[s16].mean()*100:+.2f} per cent, size {np.abs((X5-Y)/Y)[s16].mean()*100:.2f} per cent')
print('light end with X5 (nothing taken off below; expression - measured): ' + ', '.join(
    f'{SYM[k]}-{sum(k)}: {Bt/3*EDGES[sum(k)] - PUSH1*comb(k[0],2)*S1[sum(k)] - 10*Bd*(k[1]-k[0])**2/sum(k) - B[k]:+.1f}' for k in [(1,1),(1,2),(2,1),(2,2),(3,3),(3,4),(4,4),(6,6),(8,8)]))

json.dump(OUT, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
print('\ndone')
