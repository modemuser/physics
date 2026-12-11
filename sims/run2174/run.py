"""run2174: which sets of nucleon roots are states?  Orbits of sets under the symmetry an observer does not see
(the stabiliser of the five places in W(E8), the tick), candidate state rules, against the measured adopted levels.
Labels: the tick's frame (CRY-1885), standard order, five places.  Exact integers; nothing fitted.
Run: PYTHONPATH=. .venv/bin/python sims/run2174/run.py > sims/run2174/out.txt
"""
import sys, os, json, itertools, collections, csv, re, random
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np
from physics import e8, tick

C = collections.Counter
RES = {}; FAILS = []
def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def say(*a): print(*a, flush=True)

# ================================================================ 0. objects (as run 2172)
R = np.array(e8.ROOTS, dtype=np.int64); CA = np.array(e8.CARTAN, dtype=np.int64)
G = R @ CA @ R.T
ROOTS = [tuple(int(x) for x in r) for r in R]; IDX = {r: i for i, r in enumerate(ROOTS)}
idx = lambda v: IDX.get(tuple(int(t) for t in v), -1)
WT = np.array(tick.tick_matrix(), dtype=np.int64)
W = np.array([idx(WT @ R[i]) for i in range(240)]); NEG = np.array([idx(-R[i]) for i in range(240)])
F = np.array([tick.day_sum(ROOTS[i]) for i in range(240)])
def orbit(r):
    o = [int(r)]
    while W[o[-1]] != r: o.append(int(W[o[-1]]))
    return o
cyc5 = [r for r in range(240) if len(orbit(r)) == 5 and F[r] == -6 and all(G[r, s] == 1 for s in orbit(r)[1:])]
H5 = orbit(min(cyc5)); assert set(cyc5) == set(H5)
f3 = [r for r in range(240) if sorted(int(x) for x in G[r, H5]) == [0, 0, 1, 1, 1]]
def EO(r):
    s, e, o = r, 0, 0
    for t in range(30):
        s = W[s]; b = int(R[s] @ CA @ np.array(e8.THETA, dtype=np.int64))
        if t % 2 == 0: e += b
        else: o += b
    return (e, o)
P = [r for r in f3 if EO(r) == (-9, 6)]; N = [r for r in f3 if EO(r) == (6, -9)]
slot = {r: frozenset(k for k, h in enumerate(H5) if G[r, h] == 0) for r in f3}
cset = {idx(R[p] - R[n]) for p in P for n in N if slot[p] == slot[n]}
assert len(P) == 10 and len(N) == 10 and len(cset) == 1
CH = next(iter(cset)); cv = R[CH]; s5 = R[H5].sum(axis=0)
NUC = P + N; POS = {r: i for i, r in enumerate(NUC)}
G20 = G[np.ix_(NUC, NUC)].astype(np.int64)
L20 = (G20 == -1).astype(np.int64); E20 = (G20 == 1).astype(np.int64); np.fill_diagonal(E20, 0)
V20 = R[NUC]

# ================================================================ 1. the group an observer does not see
say('== 1. the stabiliser of the five places in W(E8), and the tick, on the 20 nucleon roots')
def refl_perm(a):          # permutation of the 240 roots by the reflection in root a
    return np.array([idx(R[r] - G[r, a] * R[a]) for r in range(240)])
perp = [r for r in range(240) if all(G[r, h] == 0 for h in H5)]
gl = [r for r in perp if r not in (CH, NEG[CH])]
check('1 roots perpendicular to all five places: 8 = +-c and six (the gluons, an A2: products among them)', len(perp) == 8 and CH in perp and len(gl) == 6,
      dict(C(int(G[a, b]) for a in gl for b in gl if a != b)))
# Weyl group of the perpendicular system: generate, on all 240 roots
def generate(gens):
    seen = {tuple(range(len(gens[0])))}; front = list(seen)
    while front:
        new = []
        for g in front:
            for h in gens:
                k = tuple(int(h[x]) for x in g)
                if k not in seen: seen.add(k); new.append(k)
        front = new
    return seen
PW = generate([refl_perm(a) for a in perp])
movref = [refl_perm(idx(R[H5[i]] - R[H5[i + 1]])) for i in range(4)]
FULL = generate(movref + [refl_perm(a) for a in perp])
check('1 pointwise stabiliser (reflections in the 8 perpendicular roots; Steinberg, by hand) has order 12 = S_3 x Z_2; with the movers\' reflections: order 1440 = S_5 x S_3 x Z_2; every element permutes the five places',
      len(PW) == 12 and len(FULL) == 1440 and all({g[h] for h in H5} == set(H5) for g in FULL), (len(PW), len(FULL)))
place_perms = {tuple(H5.index(g[h]) for h in H5) for g in FULL}
check('1 the action on the places is all of S_5 (120 permutations)', len(place_perms) == 120)
check('1 every element carries the 20 nucleon roots to nucleon roots; the gluons\' reflections fix each of them; the changer\'s swaps p and n in one slot',
      all({g[r] for r in NUC} == set(NUC) for g in FULL) and all(refl_perm(a)[r] == r for a in gl for r in NUC)
      and all(refl_perm(CH)[p] in N and slot[int(refl_perm(CH)[p])] == slot[p] for p in P))
# action on NUC with the induced place permutation
ACT = {}
for g in FULL:
    a = tuple(POS[g[r]] for r in NUC); pp = tuple(H5.index(g[h]) for h in H5); ACT[a] = pp
G240 = sorted(ACT); G120 = [a for a in G240 if all(a[i] < 10 for i in range(10))]
check('1 on the 20 nucleon roots the group is S_5 x Z_2, order 240; the part that keeps the kinds is S_5, order 120', len(G240) == 240 and len(G120) == 120)
tk = tuple(POS.get(int(W[r]), -1) for r in NUC)
tk_ok = -1 not in tk
say('   the tick on nucleon roots: carries them to nucleon roots:', tk_ok, '| in the group:', tk in ACT, '| swaps the kinds:', tk_ok and all(tk[i] >= 10 for i in range(10)),
    '| on places:', tuple(H5.index(int(W[h])) for h in H5))
tk2 = tuple(tk[tk[i]] for i in range(20)) if tk_ok else None
check('1 the tick acts on the nucleon roots as an element of S_5 x Z_2: a 5-cycle of the places TIMES the kind exchange; its square is a pure 5-cycle; so the ring of five is inside the group',
      tk_ok and tk in ACT and all(tk[i] >= 10 for i in range(10)) and tk2 in G120)
RES['group'] = dict(pointwise=len(PW), full=len(FULL), on_nucleons=len(G240), kind_keeping=len(G120), tick_swaps_kinds=bool(tk_ok and all(tk[i] >= 10 for i in range(10))))
C5 = [tuple(range(20))]
for _ in range(4): C5.append(tuple(tk2[x] for x in C5[-1]))
Tall = V20.sum(axis=0)
check('1 the sum of all 20 nucleon roots is 2 s5: so (Z, N) and (10 - Z, 10 - N) are the same sets read as holes', (Tall * 1 == 2 * s5).all() or (Tall * 5 == s5 * int(Tall @ CA @ s5) // 6).all(), int(Tall @ CA @ Tall))
# S_5 class of each kind-keeping element (cycle type on places), for characters
def ctype(pp):
    seen = set(); t = []
    for i in range(5):
        if i in seen: continue
        n = 0; j = i
        while j not in seen: seen.add(j); j = pp[j]; n += 1
        t.append(n)
    return tuple(sorted(t, reverse=True))
CLS = [(1, 1, 1, 1, 1), (2, 1, 1, 1), (2, 2, 1), (3, 1, 1), (3, 2), (4, 1), (5,)]
CSIZE = [1, 10, 15, 20, 20, 30, 24]
CHARS = {'1': [1, 1, 1, 1, 1, 1, 1], "1'": [1, -1, 1, 1, -1, -1, 1], '4': [4, 2, 0, 1, -1, 0, -1], "4'": [4, -2, 0, 1, 1, 0, -1],
         '5': [5, 1, 1, -1, 1, -1, 0], "5'": [5, -1, 1, -1, -1, 1, 0], '6': [6, 0, -2, 0, 0, 0, 1]}
G120c = [CLS.index(ctype(ACT[a])) for a in G120]

# ================================================================ 2. sets, invariants, orbits
POW = np.array([1 << i for i in range(20)], dtype=np.int64)
GM120 = np.array([[1 << a[i] for i in range(20)] for a in G120], dtype=np.int64)
GM240 = np.array([[1 << a[i] for i in range(20)] for a in G240], dtype=np.int64)
GM5 = np.array([[1 << a[i] for i in range(20)] for a in C5], dtype=np.int64)
Hm = R[H5]
def in_place_lattice(S):
    pr = [int(S @ CA @ R[h]) for h in H5]; t = sum(pr)
    if t % 6: return False
    a = [x - t // 6 for x in pr]
    return bool((sum(a[i] * Hm[i] for i in range(5)) == S).all())
def r4(S, s2):
    if s2 == 2: return 'root'
    if s2 == 8 and all(int(x) % 2 == 0 for x in S) and idx(S // 2) >= 0: return '2root'
    if in_place_lattice(S): return 'places'
    return ''
def min_blocks(mem):
    """least number of blocks with all products 0 inside (exact, by backtracking)."""
    mem = list(mem); n = len(mem)
    bad = [[G20[mem[i], mem[j]] != 0 for j in range(n)] for i in range(n)]
    for k in range(1, n + 1):
        col = [-1] * n
        def go(i, used):
            if i == n: return True
            for c in range(min(used + 1, k)):
                if all(not (col[j] == c and bad[i][j]) for j in range(i)):
                    col[i] = c
                    if go(i + 1, max(used, c + 1)): return True
            col[i] = -1; return False
        if go(0, 0): return k
ANA = {}
def analyse(Z, Nn):
    if (Z, Nn) in ANA: return ANA[(Z, Nn)]
    sets = [pp + nn for pp in itertools.combinations(range(10), Z) for nn in itertools.combinations(range(10, 20), Nn)]
    X = np.zeros((len(sets), 20), dtype=np.int64)
    for k, s in enumerate(sets): X[k, list(s)] = 1
    S2 = np.einsum('ki,ij,kj->k', X, G20, X); LK = np.einsum('ki,ij,kj->k', X, L20, X) // 2; EX = np.einsum('ki,ij,kj->k', X, E20, X) // 2
    A = Z + Nn
    assert (S2 == 2 * A + 2 * (EX - LK)).all()
    mindeg = np.where(X == 1, X @ L20, 99).min(axis=1) if A else np.zeros(len(sets), dtype=np.int64)
    GM = GM240 if Z == Nn else GM120
    can = (X @ GM.T).min(axis=1); can5 = (X @ GM5.T).min(axis=1)
    SV = X @ V20
    mult = C(map(bytes, SV));
    orbs = {}
    for k in range(len(sets)):
        o = orbs.setdefault(int(can[k]), dict(rep=k, size=0, ring=set()))
        o['size'] += 1; o['ring'].add(int(can5[k]))
    out = []
    for key, o in orbs.items():
        k = o['rep']; S = SV[k]; s2 = int(S2[k])
        # ring orbits inside: sizes
        d = dict(size=o['size'], rep=sets[k], S2=s2, LK=int(LK[k]), EX=int(EX[k]), mindeg=int(mindeg[k]), r4=r4(S, s2),
                 blocks=min_blocks(sets[k]), mult=mult[bytes(S)], ring_orbits=len(o['ring']),
                 G2=Fr(6 * s2) - Fr(3, 2) * A * A + Fr(9, 2) * (Nn - Z) ** 2, key=key)
        out.append(d)
    out.sort(key=lambda d: (d['S2'], d['LK'], d['EX'], d['size']))
    r = dict(Z=Z, N=Nn, A=A, nsets=len(sets), levels=dict(sorted(C(int(x) for x in S2).items())), orbits=out, X=X, can=can)
    ANA[(Z, Nn)] = r; return r

def rule_orbits(r, rule, isobar_min=None):
    o = r['orbits']
    if not o: return []
    if rule == 'R0': return o
    if rule == 'R1': return [d for d in o if d['EX'] == 0]
    if rule == 'R2': return [d for d in o if d['mindeg'] >= 1] if r['A'] > 1 else o
    if rule == 'R3': m = min(d['S2'] for d in o); return [d for d in o if d['S2'] == m]
    if rule == 'R4': return [d for d in o if d['r4']]
    if rule == 'R5':
        m = min(d['G2'] for d in o)
        return [d for d in o if d['G2'] == m] if m == isobar_min else []
    if rule == 'R7': m = max(d['LK'] for d in o); return [d for d in o if d['LK'] == m]
    if rule == 'R8':
        m = max(d['LK'] for d in o); q = [d for d in o if d['LK'] == m]; e = min(d['EX'] for d in q); return [d for d in q if d['EX'] == e]
    if rule == 'R10':
        q = rule_orbits(r, 'R2')
        if not q: return []
        m = min(d['S2'] for d in q); return [d for d in q if d['S2'] == m]
    if rule == 'R12': return [d for d in o if d['blocks'] == 1]
    if rule == 'R13': m = min(d['blocks'] for d in o); return [d for d in o if d['blocks'] == m]
    if rule == 'R14':
        q = rule_orbits(r, 'R13')
        return [d for d in q if d['blocks'] == 1 or d['EX'] - d['LK'] < 0]
    if rule == 'one': return o[:1]
RULES = ['R0', 'R1', 'R2', 'R3', 'R4', 'R5', 'R7', 'R8', 'R10', 'R12', 'R13', 'R14', 'one']
RULETXT = {'R0': 'every set', 'R1': 'no exchange pair', 'R2': 'every member linked', 'R3': 'lowest |S|^2', 'R4': 'S root, 2 root or in the places\' lattice',
           'R5': 'least sum G^2 of the isobars', 'R7': 'most links', 'R8': 'most links, then fewest exchange pairs', 'R10': 'R2, then lowest |S|^2',
           'R12': 'one orthogonal block', 'R13': 'fewest orthogonal blocks', 'R14': 'R13 with exchange - links < 0', 'one': 'baseline: exactly one state'}

# ================================================================ 3. the measured side
say('\n== 2. the measured side (IAEA adopted levels; thresholds from the ground-state table)')
GS = {}
for row in csv.DictReader(open(os.path.join(ROOT, 'registry/data/iaea_ground_states.csv'))):
    GS[(int(row['z']), int(row['n']))] = row
LV = collections.defaultdict(list)
zs_present = set()
for row in csv.DictReader(open(os.path.join(ROOT, 'registry/data/iaea_levels.csv'))):
    z = int(row['z']); zs_present.add(z)
    if z <= 20: LV[(z, int(row['n']))].append(row)
check('2 the levels file holds element 21 and beyond, so Z <= 20 is complete; every nuclide of the ground-state table with Z <= 20 has rows',
      21 in zs_present and all(k in LV for k in GS if k[0] <= 20), sorted(k for k in GS if k[0] <= 20 and k not in LV))
SYM = {k: v['symbol'] for k, v in GS.items()}
def nm(k): return '%s-%d' % (SYM.get(k, '?'), k[0] + k[1])
def fl(x):
    try: return float(x)
    except Exception: return None
def Btot(k):
    if k[0] == 0 or k[1] == 0: return 0.0           # bare neutrons or protons: no binding
    g = GS.get(k)
    if g is None or fl(g['binding']) is None: return None
    return fl(g['binding']) * (k[0] + k[1])
def thresholds(k):
    """(brief's threshold, which), (full two-fragment threshold from the binding column, which)."""
    g = GS[k]; c = []
    if fl(g['sn']) is not None and k[1] > 0: c.append((fl(g['sn']), 'n'))
    if fl(g['sp']) is not None and k[0] > 0: c.append((fl(g['sp']), 'p'))
    if fl(g['qa']) is not None and k != (2, 2): c.append((-fl(g['qa']), 'a'))
    brief = min(c) if c else (None, '')
    B = Btot(k); full = (None, '')
    if B is not None:
        best = None
        for z1 in range(0, k[0] + 1):
            for n1 in range(0, k[1] + 1):
                a1 = z1 + n1
                if a1 == 0 or a1 == k[0] + k[1] or (z1, n1) > (k[0] - z1, k[1] - n1): continue
                b1, b2 = Btot((z1, n1)), Btot((k[0] - z1, k[1] - n1))
                if b1 is None or b2 is None: continue
                t = B - b1 - b2
                lab = ('%dn' % n1 if z1 == 0 else '%dp' % z1 if n1 == 0 else nm((z1, n1))).replace('1n', 'n').replace('1p', 'p')
                if best is None or t < best[0]: best = (t, lab)
        if best: full = best
    return brief, full
def Jof(jp):
    m = re.match(r'^\(?\s*(\d+)(/2)?\s*\)?\s*\(?([+-])?', jp.strip())
    if not m: return None
    return Fr(int(m.group(1)), 2 if m.group(2) else 1)
def clean(jp): return jp.replace('(', '').replace(')', '').strip()
MEAS = {}
for k in sorted(GS, key=lambda k: (k[0] + k[1], k[0])):
    if k[0] > 20 or k[0] + k[1] < 1: continue
    brief, full = thresholds(k)
    rows = sorted([r for r in LV[k] if r['energy_shift'] == '' and fl(r['energy']) is not None], key=lambda r: fl(r['energy']))
    exc = [r for r in rows if fl(r['energy']) > 0]
    thr = full[0] if full[0] is not None else brief[0]
    if k == (0, 1) or k == (1, 0): thr = float('inf')
    def cnt(t):
        if t is None: return None
        if t <= 0: return 0
        return 1 + sum(1 for r in exc if fl(r['energy']) < t)
    f2 = next((r for r in exc if clean(r['jp']) == '2+'), None); f0 = next((r for r in exc if clean(r['jp']) == '0+'), None)
    MEAS[k] = dict(brief=brief, full=full, thr=thr, n_brief=cnt(brief[0]) if k[0] + k[1] > 1 else 1, n=cnt(thr), exc=[(fl(r['energy']), r['jp']) for r in exc[:3]],
                   e2=fl(f2['energy']) if f2 else None, e0=fl(f0['energy']) if f0 else None, jp=GS[k]['jp'], nlev=len(rows),
                   shifted=sum(1 for r in LV[k] if r['energy_shift'] != ''))
def show(k):
    m = MEAS[k]
    return '%-6s (%2d,%2d) gs %-8s thr %9s %-5s (sn/sp/a: %9s %-2s) bound %s (%s) | first: %s | 2+ %s | 0+ %s' % (
        nm(k), k[0], k[1], m['jp'], '%.0f' % m['thr'] if m['thr'] not in (None, float('inf')) else '-', m['full'][1],
        '%.0f' % m['brief'][0] if m['brief'][0] is not None else '-', m['brief'][1], m['n'], m['n_brief'],
        ', '.join('%g %s' % e for e in m['exc']) or '-', '%g' % m['e2'] if m['e2'] else '-', '%g' % m['e0'] if m['e0'] else '-')
say('   nuclide (Z,N) ground J-parity | lowest break-up threshold in keV from the binding column and its channel (the brief\'s min of sn, sp, alpha) | levels below it incl. ground (by the brief\'s) | first three excited (keV, jp) | first 2+ | first 0+')
say('   -- all nuclides with A <= 16')
for k in MEAS:
    if k[0] + k[1] <= 16: say('   ' + show(k))
say('   -- even-even, Z <= 20, A > 16')
for k in MEAS:
    if k[0] + k[1] > 16 and k[0] % 2 == 0 and k[1] % 2 == 0: say('   ' + show(k))
le8 = [k for k in MEAS if k[0] + k[1] <= 8]
bound8 = [k for k in le8 if MEAS[k]['n'] and MEAS[k]['n'] >= 1]
none8 = [k for k in bound8 if MEAS[k]['n'] == 1]; some8 = [k for k in bound8 if MEAS[k]['n'] > 1]
say('\n   A <= 8: %d nuclides in the table; bound ground state: %d; of these NO bound excited state: %d (%s); some: %s; unbound: %s' % (
    len(le8), len(bound8), len(none8), ', '.join(nm(k) for k in none8), ', '.join('%s %d' % (nm(k), MEAS[k]['n'] - 1) for k in some8), ', '.join(nm(k) for k in le8 if MEAS[k]['n'] == 0)))
diff = [k for k in MEAS if k[0] + k[1] <= 16 and MEAS[k]['n'] != MEAS[k]['n_brief']]
say('   nuclides (A <= 16) where the brief\'s threshold (sn, sp, alpha) and the full two-fragment threshold give different counts:', ', '.join('%s %s vs %s (%s)' % (nm(k), MEAS[k]['n_brief'], MEAS[k]['n'], MEAS[k]['full'][1]) for k in diff))
le16 = [k for k in MEAS if k[0] + k[1] <= 16]
say('   A <= 16: %d nuclides; bound %d; no bound excited %d; A = 5 bound: %s; A = 8 bound: %s' % (len(le16), sum(1 for k in le16 if MEAS[k]['n']), sum(1 for k in le16 if MEAS[k]['n'] == 1),
    [nm(k) for k in le16 if k[0] + k[1] == 5 and MEAS[k]['n']], [nm(k) + ' %d' % MEAS[k]['n'] for k in le16 if k[0] + k[1] == 8 and MEAS[k]['n']]))
RES['measured'] = {nm(k): dict(n=MEAS[k]['n'], n_brief=MEAS[k]['n_brief'], thr=MEAS[k]['thr'] if MEAS[k]['thr'] != float('inf') else None, channel=MEAS[k]['full'][1], exc=MEAS[k]['exc'], e2=MEAS[k]['e2'], e0=MEAS[k]['e0'], jp=MEAS[k]['jp']) for k in MEAS}

# ================================================================ 4. the structure side, A <= 8
say('\n== 3. the structure side: sets, levels, orbits (S_5, with the kind exchange where N = Z), A <= 8')
def get(k):
    Z, Nn = k
    if Z > 10 or Nn > 10: return None
    return analyse(min(Z, Nn), max(Z, Nn))       # mirror nuclei are images under the changer's reflection
say('   (Z,N): sets | levels in |S|^2 | orbits | orbits per level | ring-of-five orbits')
for A in range(1, 9):
    for Z in range(0, A // 2 + 1):
        r = analyse(Z, A - Z)
        per = dict(sorted(C(d['S2'] for d in r['orbits']).items()))
        say('   (%d,%d): %6d | %2d | %4d | %s | %d' % (Z, A - Z, r['nsets'], len(r['levels']), len(r['orbits']), per, sum(d['ring_orbits'] for d in r['orbits'])))
        RES['struct_%d_%d' % (Z, A - Z)] = dict(sets=r['nsets'], levels=len(r['levels']), orbits=len(r['orbits']), per_level=per)
check('3 holes: (Z, N) and (10 - Z, 10 - N) have the same number of sets, levels and orbits (A <= 4 against A >= 16)',
      all(len(analyse(Z, Nn)['orbits']) == len(analyse(10 - Nn, 10 - Z)['orbits']) and len(analyse(Z, Nn)['levels']) == len(analyse(10 - Nn, 10 - Z)['levels']) for Z, Nn in ((1, 1), (1, 2), (2, 2), (0, 2))))
say('\n   orbits of d, t, He-4 (size, |S|^2, links, exchange pairs, least links of a member, R4, blocks):')
for k in ((1, 1), (1, 2), (2, 2)):
    for d in analyse(*k)['orbits']: say('     ', k, d['size'], d['S2'], d['LK'], d['EX'], d['mindeg'], d['r4'] or '-', d['blocks'])

# isobar minimum of G^2 for R5
ISO = {}
for A in range(1, 21):
    vals = [min(d['G2'] for d in analyse(Z, A - Z)['orbits']) for Z in range(max(0, A - 10), A // 2 + 1)]
    ISO[A] = min(vals)
def pred(k, rule):
    r = get(k)
    if r is None: return None
    return len(rule_orbits(r, rule, ISO[r['A']]))

def score(keys, label):
    say('\n   SCORE over %s (%d nuclides). class = unbound (0) / ground only (1) / some bound excited (>1); count = exact number' % (label, len(keys)))
    say('   rule: class hits | count hits | of the bound ones: none-vs-some hits | misses (nuclide predicted/measured)')
    tab = {}
    for rule in RULES:
        ch = cn = bh = bt = 0; miss = []
        for k in keys:
            p = pred(k, rule); m = MEAS[k]['n']
            cl = lambda x: 0 if x == 0 else 1 if x == 1 else 2
            if cl(p) == cl(m): ch += 1
            else: miss.append('%s %d/%d' % (nm(k), p, m))
            if p == m: cn += 1
            if m >= 1:
                bt += 1
                if cl(p) == cl(m): bh += 1
        tab[rule] = (ch, cn, bh, bt)
        say('   %-4s %-42s: %2d/%d | %2d/%d | %2d/%d | %s' % (rule, RULETXT[rule], ch, len(keys), cn, len(keys), bh, bt, '; '.join(miss) if len(miss) <= 40 else '%d misses' % len(miss)))
    RES['score_' + label] = {r: dict(cls=v[0], count=v[1], bound_hits=v[2], bound_total=v[3], n=len(keys)) for r, v in tab.items()}
    return tab
say('\n== 4. the rules against the measured count, A <= 8')
keys8 = [k for k in le8 if k[0] <= 10 and k[1] <= 10 and MEAS[k]['n'] is not None]
say('   predicted orbits per rule | measured bound levels')
say('   %-7s' % 'nuclide' + ''.join('%5s' % r for r in RULES) + '   meas')
for k in keys8:
    say('   %-7s' % nm(k) + ''.join('%5d' % pred(k, r) for r in RULES) + '   %4d' % MEAS[k]['n'])
T8 = score(keys8, 'A<=8')
kb = [k for k in keys8 if MEAS[k]['n'] >= 1]
T8b = score(kb, 'A<=8 bound only')

# item 3: details
say('\n== 5. is there one rule?  d, t, He-3, He-4 one state; A = 5 none; Li-6, Li-7, Be-7 a few; Be-8 two fours')
for k in ((2, 3), (3, 3), (3, 4), (4, 4), (2, 4), (3, 5)):
    r = get(k); q13 = rule_orbits(r, 'R13')
    say('   %s: fewest blocks k = %d; orbits with it %d; their (exchange - links: orbits) %s; R14 survivors on |S|^2 %s' % (
        nm(k), q13[0]['blocks'], len(q13), dict(sorted(C(d['EX'] - d['LK'] for d in q13).items())), dict(sorted(C(d['S2'] for d in rule_orbits(r, 'R14')).items()))))
r = get((4, 4))
two4 = [d for d in r['orbits'] if d['blocks'] == 2]
check('5 beryllium-8: every set of two orthogonal blocks (two closed fours) has exchange - links = 4 or 8 > 0 (CRY-1900): no state under R14, as measured (unbound by 92 keV)',
      all(d['EX'] - d['LK'] in (4, 8) for d in two4) and pred((4, 4), 'R14') == 0, dict(C((d['EX'] - d['LK'], d['size']) for d in two4)))
_r = analyse(2, 2); _S2 = np.einsum('ki,ij,kj->k', _r['X'], G20, _r['X']); _nz = np.einsum('ki,ij,kj->k', _r['X'], (G20 != 0).astype(np.int64), _r['X'])
FOURS = [frozenset(np.nonzero(_r['X'][k])[0].tolist()) for k in range(_r['nsets']) if _nz[k] == 4]     # only the diagonal is non-zero
assert len(FOURS) == 30
say('   fewest-block orbits holding a closed four (a four plus the rest), and not: least exchange - links')
for k in ((2, 3), (2, 4), (3, 3), (3, 4), (3, 5), (4, 4)):
    q13 = rule_orbits(get(k), 'R13'); w = [d for d in q13 if any(f <= set(d['rep']) for f in FOURS)]; wo = [d for d in q13 if d not in w]
    say('     %s: with a four %d orbits, exchange - links %s | without %d orbits, %s' % (nm(k), len(w), dict(sorted(C(d['EX'] - d['LK'] for d in w).items())), len(wo), dict(sorted(C(d['EX'] - d['LK'] for d in wo).items()))))
    RES['four_plus_%d_%d' % k] = dict(with_four=dict(C(d['EX'] - d['LK'] for d in w)), without=dict(C(d['EX'] - d['LK'] for d in wo)))
r5 = get((2, 3)); q = rule_orbits(r5, 'R13')
say('   A = 5 (2,3): two-block orbits (size, |S|^2, links, exchange):', [(d['size'], d['S2'], d['LK'], d['EX']) for d in q])
# apply to A = 9..16
say('\n== 6. the same rules, unchanged, on A = 9..16 (Z, N <= 10)')
keys16 = [k for k in le16 if k[0] + k[1] >= 9 and k[0] <= 10 and k[1] <= 10 and MEAS[k]['n'] is not None]
say('   %-7s' % 'nuclide' + ''.join('%6s' % r for r in RULES) + '   meas')
for k in keys16:
    say('   %-7s' % nm(k) + ''.join('%6d' % pred(k, r) for r in RULES) + '   %4d' % MEAS[k]['n'])
T16 = score(keys16, 'A=9..16')
Tall_ = score(keys8 + keys16, 'A<=16')

# ================================================================ 7. spacings as a guide
say('\n== 7. GUIDE: first excited energy of even-even nuclei against the structure\'s Delta|S|^2 (Z, N <= 10; one unit only)')
def ranks(v):
    o = sorted(range(len(v)), key=lambda i: v[i]); rk = [0.0] * len(v); i = 0
    while i < len(o):
        j = i
        while j + 1 < len(o) and v[o[j + 1]] == v[o[i]]: j += 1
        for t in range(i, j + 1): rk[o[t]] = (i + j) / 2 + 1
        i = j + 1
    return rk
def spearman(x, y):
    if len(x) < 3 or len(set(x)) < 2 or len(set(y)) < 2: return None
    rx, ry = np.array(ranks(x)), np.array(ranks(y))
    return float(np.corrcoef(rx, ry)[0, 1])
ee = [k for k in MEAS if k[0] % 2 == 0 and k[1] % 2 == 0 and 0 < k[0] <= 10 and 0 < k[1] <= 10 and MEAS[k]['exc']]
for rule in ('R0', 'R2', 'R4', 'R13', 'R14'):
    xs, ys, y2, rows_ = [], [], [], []
    for k in ee:
        q = rule_orbits(get(k), rule, ISO[k[0] + k[1]]); lv = sorted({d['S2'] for d in q})
        if len(lv) < 2: continue
        xs.append(lv[1] - lv[0]); ys.append(MEAS[k]['exc'][0][0]); rows_.append((nm(k), lv[1] - lv[0], MEAS[k]['exc'][0][0]))
    rho = spearman(xs, ys)
    per = [y / x for x, y in zip(xs, ys)]
    say('   %-4s: %2d nuclides with two levels; Delta values %s; rank correlation %s; keV per unit of |S|^2: min %s median %s max %s' % (
        rule, len(xs), dict(sorted(C(xs).items())), 'undefined (Delta is constant)' if rho is None else '%.2f' % rho,
        *(('%.0f' % min(per), '%.0f' % float(np.median(per)), '%.0f' % max(per)) if per else ('-', '-', '-'))))
    if rule in ('R0', 'R13'): say('        ', rows_)
    RES['spacing_' + rule] = dict(n=len(xs), deltas=dict(C(xs)), rho=rho, kev_per_unit=[min(per), float(np.median(per)), max(per)] if per else None)
# number of levels of the structure as a second handle: does E(first excited) fall with the number of R0 orbits in the lowest two levels? (not asked; skipped)
e2all = [(nm(k), MEAS[k]['exc'][0][0]) for k in MEAS if k[0] % 2 == 0 and k[1] % 2 == 0 and 0 < k[0] <= 20 and k[1] > 0 and MEAS[k]['exc'] and MEAS[k]['n']]
say('   measured first excited energy over all bound even-even nuclei with Z <= 20: %d nuclides, min %.0f, median %.0f, max %.0f keV (a factor %.0f)' % (
    len(e2all), min(e for _, e in e2all), float(np.median([e for _, e in e2all])), max(e for _, e in e2all), max(e for _, e in e2all) / min(e for _, e in e2all)))

# ================================================================ 8. spin as a guide
say('\n== 8. GUIDE: ground-state spin against dimensions carried by the surviving orbit (A <= 16, Z, N <= 10)')
def perm_char(r, d):
    """S_5 content of the permutation representation on the orbit of d (kind-keeping group only)."""
    X = r['X']; rep = np.zeros(20, dtype=np.int64); rep[list(d['rep'])] = 1
    keys = set(int(x) for x in (GM120 @ rep))
    fix = [0] * 7
    orb = [np.array([(key >> i) & 1 for i in range(20)], dtype=np.int64) for key in keys]
    O = np.array(orb)
    for a, c in zip(G120, G120c):
        img = O @ np.array([1 << a[i] for i in range(20)], dtype=np.int64)
        fix[c] += int((img == O @ POW).sum())
    chi = [Fr(fix[c], CSIZE[c]) for c in range(7)]
    return {nme: int(sum(CSIZE[c] * chi[c] * ch[c] for c in range(7)) / 120) for nme, ch in CHARS.items()}
DIM = {'1': 1, "1'": 1, '4': 4, "4'": 4, '5': 5, "5'": 5, '6': 6}
spin_keys = [k for k in le16 if k[0] <= 10 and k[1] <= 10 and MEAS[k]['n'] and Jof(MEAS[k]['jp']) is not None and k[0] + k[1] >= 2]
random.seed(2174)
for rule in ('R3', 'R14', 'R12'):
    cand = collections.defaultdict(list); tw = []
    for k in spin_keys:
        q = rule_orbits(get(k), rule, ISO[k[0] + k[1]])
        if not q: continue
        m = min(d['S2'] for d in q); q = [d for d in q if d['S2'] == m]
        tw.append(int(2 * Jof(MEAS[k]['jp']) + 1))
        cand['orbit size'].append({d['size'] for d in q})
        cand['multiplicity of S'].append({d['mult'] for d in q})
        cand['ring orbit (5 or 1)'].append({d['size'] // d['ring_orbits'] if d['size'] % d['ring_orbits'] == 0 else -1 for d in q} | {5})
        irr = set()
        for d in q[:6]:
            irr |= {DIM[n_] for n_, mlt in perm_char(get(k), d).items() if mlt > 0}
        cand['an S_5 part of that dimension'].append(irr)
        cand['parity of orbit size = parity of 2J+1'].append({'par%d' % (d['size'] % 2) for d in q})
    say('   ground orbit(s) by %s (%s): %d nuclides with a bound ground state, a spin and a surviving orbit' % (rule, RULETXT[rule], len(tw)))
    for nme, sets_ in cand.items():
        if nme.startswith('parity'): hit = sum(1 for s, t in zip(sets_, tw) if 'par%d' % (t % 2) in s); null = sum(sum(1 for t in tw if 'par%d' % (t % 2) in s) for s in sets_) / len(tw)
        else: hit = sum(1 for s, t in zip(sets_, tw) if t in s); null = sum(sum(1 for t in tw if t in s) for s in sets_) / len(tw)
        say('      %-40s hits %2d of %d | shuffled null %.1f' % (nme, hit, len(tw), null))
        RES['spin_%s_%s' % (rule, nme)] = dict(hits=hit, n=len(tw), null=null)
say('   measured 2J+1 of those ground states:', dict(sorted(C(int(2 * Jof(MEAS[k]['jp']) + 1) for k in spin_keys).items())))

say('\nchecks: %d, failing: %d %s' % (len([k for k in RES if isinstance(RES[k], dict) and 'ok' in RES[k]]), len(FAILS), FAILS))
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
