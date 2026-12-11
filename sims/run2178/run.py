"""run2178: a chain up the stack wound by the tick.  The member on level m is W^m of the member on level 0
(W = the finite part of the tick), so a chain read on one level is a segment of a tick orbit.
Orbits, wound chains as clusters of nucleon roots, the closed form of |sum_{m<k} W^m a|^2 over the clocks 2, 3, 5,
the fold at E12, and the measured table of run 2174 as a GUIDE.  Labels: the tick's frame (CRY-1885); both orders.
Exact: integers, Fractions, pairs x + y sqrt5.  Floats only in the GUIDE (measured values, rank correlations).
Run: PYTHONPATH=. .venv/bin/python sims/run2178/run.py > sims/run2178/out.txt
"""
import sys, os, json, itertools, collections, csv, math
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np
from physics import e8, tick, frame as Fm

C = collections.Counter
RES = {}; FAILS = []
def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def say(*a): print(*a, flush=True)

# ---------------------------------------------------------------- Q(sqrt5): pairs (x, y) = x + y sqrt5
class Q5:
    __slots__ = ('x', 'y')
    def __init__(s, x=0, y=0): s.x = Fr(x); s.y = Fr(y)
    def __add__(s, o): o = o if isinstance(o, Q5) else Q5(o); return Q5(s.x + o.x, s.y + o.y)
    __radd__ = __add__
    def __sub__(s, o): o = o if isinstance(o, Q5) else Q5(o); return Q5(s.x - o.x, s.y - o.y)
    def __mul__(s, o): o = o if isinstance(o, Q5) else Q5(o); return Q5(s.x * o.x + 5 * s.y * o.y, s.x * o.y + s.y * o.x)
    __rmul__ = __mul__
    def __eq__(s, o): o = o if isinstance(o, Q5) else Q5(o); return s.x == o.x and s.y == o.y
    def __repr__(s): return str(s.x) if s.y == 0 else '%s%s%s sqrt5' % (s.x if s.x else '', '+' if s.y > 0 and s.x else '', s.y)
    def fl(s): return float(s.x) + float(s.y) * 5 ** 0.5
C5a = Q5(Fr(-1, 4), Fr(1, 4)); C5b = Q5(Fr(-1, 4), Fr(-1, 4))          # cos 72, cos 144
def cos5(j, m): r = (j * m) % 5; return Q5(1) if r == 0 else (C5a if r in (1, 4) else C5b)
def cos3(m): return Fr(1) if m % 3 == 0 else Fr(-1, 2)
PHI2 = Q5(Fr(3, 2), Fr(1, 2)); PHIm2 = Q5(Fr(3, 2), Fr(-1, 2))          # phi^2, phi^-2
def D2(k): return k % 2
def D3(k): return 0 if k % 3 == 0 else 1
def D5(j, k):                                                         # sin^2(pi j k/5)/sin^2(pi j/5)
    r = k % 5
    if r == 0: return Q5(0)
    if r in (1, 4): return Q5(1)
    return PHI2 if j == 1 else PHIm2

# ---------------------------------------------------------------- the measured side (GUIDE), as run 2174 left it
GS = {}
for row in csv.DictReader(open(os.path.join(ROOT, 'registry/data/iaea_ground_states.csv'))):
    GS[(int(row['z']), int(row['n']))] = row
def nm(k): return '%s-%d' % (GS[k]['symbol'] if k in GS else '?', k[0] + k[1])
M74 = json.load(open(os.path.join(ROOT, 'sims/run2174/results.json')))['measured']
def keys_upto(A): return sorted([k for k in GS if 1 <= k[0] + k[1] <= A and k[0] <= 10 and k[1] <= 10 and nm(k) in M74 and M74[nm(k)]['n'] is not None], key=lambda k: (k[0] + k[1], k[0]))
KEYS8 = keys_upto(8); KEYS16 = keys_upto(16)
MEAS = {k: M74[nm(k)]['n'] for k in KEYS16}
def fl(x):
    try: return float(x)
    except Exception: return None
def Btot(k):
    if k[0] + k[1] == 1: return 0.0
    g = GS.get(k)
    if g is None or fl(g['binding']) is None: return None
    return fl(g['binding']) * (k[0] + k[1]) / 1000.0                   # MeV
def radius(k):
    g = GS.get(k); return fl(g['radius']) if g else None
def cls(n): return 0 if n == 0 else 1 if n == 1 else 2
def spearman(x, y):
    def rk(v):
        o = sorted(range(len(v)), key=lambda i: v[i]); r = [0.0] * len(v); i = 0
        while i < len(o):
            j = i
            while j + 1 < len(o) and v[o[j + 1]] == v[o[i]]: j += 1
            for t in range(i, j + 1): r[o[t]] = (i + j) / 2.0
            i = j + 1
        return r
    a, b = rk(x), rk(y); ma, mb = sum(a) / len(a), sum(b) / len(b)
    va = sum((u - ma) ** 2 for u in a); vb = sum((u - mb) ** 2 for u in b)
    return None if va == 0 or vb == 0 else sum((u - ma) * (v - mb) for u, v in zip(a, b)) / math.sqrt(va * vb)

R = np.array(e8.ROOTS, dtype=np.int64); CA = np.array(e8.CARTAN, dtype=np.int64)
G = R @ CA @ R.T
ROOTS = [tuple(int(x) for x in r) for r in R]; IDX = {r: i for i, r in enumerate(ROOTS)}
idx = lambda v: IDX.get(tuple(int(t) for t in v), -1)
NEG = np.array([idx(-R[i]) for i in range(240)])
TH = np.array(e8.THETA, dtype=np.int64); BIT0 = R @ CA @ TH
CLOCKS = (1, 2, 3, 5, 6, 10, 15)

def run(order, name):
    say('\n' + '#' * 110 + '\n# ORDER: %s %s\n' % (name, order) + '#' * 110)
    T_ = lambda s: '[%s] %s' % (name, s)
    OUT = {}
    WT = np.array(tick.tick_matrix(order), dtype=np.int64)
    W = np.array([idx(WT @ R[i]) for i in range(240)]); assert (W >= 0).all()
    Wp = [np.arange(240)]
    for _ in range(30): Wp.append(W[Wp[-1]])
    check(T_('0 W permutes the 240 roots, W^30 = 1, and no smaller power is 1'), (Wp[30] == Wp[0]).all() and all((Wp[j] != Wp[0]).any() for j in range(1, 30)))
    F = np.array([tick.day_sum(ROOTS[i], order) for i in range(240)])
    BITS = np.array([tick.bits(ROOTS[i], order) for i in range(240)], dtype=np.int64)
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
            s = W[s]; b = int(BIT0[s])
            if t % 2 == 0: e += b
            else: o += b
        return (e, o)
    eo = {r: EO(r) for r in f3}
    P = [r for r in f3 if eo[r] == (-9, 6)]; N = [r for r in f3 if eo[r] == (6, -9)]
    slot = {r: frozenset(k for k, h in enumerate(H5) if G[r, h] == 0) for r in f3}
    cset = {idx(R[p] - R[n]) for p in P for n in N if slot[p] == slot[n]}
    check(T_('0 labels: five places, 10 proton and 10 neutron roots, one changer (CRY-1885)'), len(P) == 10 and len(N) == 10 and len(cset) == 1, C(eo.values()))
    CH = next(iter(cset)); NUC = P + N; NUCS = set(NUC); KIND = {r: 'p' for r in P}; KIND.update({r: 'n' for r in N})
    MOV = sorted({idx(R[a] - R[b]) for a in H5 for b in H5 if a != b}); assert len(MOV) == 20 and -1 not in MOV
    def sl(r): return ''.join(str(k) for k in sorted(slot[r]))
    def lab(r):
        if r in NUCS: return KIND[r] + sl(r)
        if r in H5: return 'h%d' % H5.index(r)
        return '#%d' % r

    # ============================================================ 1. orbits
    say('\n== 1. the tick\'s orbits (W = finite part of the tick, order 30)')
    orbs = {}
    for r in range(240): orbs.setdefault(min(orbit(r)), orbit(min(orbit(r))))
    say('   all 240 roots: orbit lengths', dict(sorted(C(len(o) for o in orbs.values()).items())))
    nuc_orbs = [o for o in orbs.values() if o[0] in NUCS]
    for o in nuc_orbs: say('   nucleon orbit:', ' -> '.join(lab(r) for r in o))
    say('   places:', ' -> '.join(lab(r) for r in orbit(H5[0])), '| movers: orbit lengths', dict(C(len(orbit(m)) for m in MOV)), 'in', len({min(orbit(m)) for m in MOV}), 'orbits',
        '| changer: W c = -c:', int(W[CH]) == int(NEG[CH]))
    ok1 = (sorted(len(o) for o in nuc_orbs) == [10, 10] and all(set(o) <= NUCS for o in nuc_orbs) and all(KIND[o[i]] != KIND[o[(i + 1) % 10]] for o in nuc_orbs for i in range(10))
           and all(slot[int(Wp[5][r])] == slot[r] and KIND[int(Wp[5][r])] != KIND[r] for r in NUC) and len(orbit(H5[0])) == 5
           and all(len(orbit(m)) == 5 for m in MOV) and int(W[CH]) == int(NEG[CH]))
    check(T_('1 nucleon roots: two orbits of 10, kinds alternate every tick, W^5 = the slot twin (kind changed, slot kept); places one orbit of 5; movers 4 orbits of 5; W c = -c'), ok1)
    # per tick: slot moves with the places' 5-cycle
    pl = {k: H5.index(int(W[h])) for k, h in enumerate(H5)}
    check(T_('1 per tick: kind exchanged and the slot carried by the places\' 5-cycle (slot(W a) = W slot(a))'), all(slot[int(W[r])] == frozenset(pl[k] for k in slot[r]) for r in NUC), pl)
    # autocorrelation and the clocks' parts
    AUT = np.array([[int(G[Wp[m][r], r]) for m in range(30)] for r in range(240)])
    def parts(c):       # squared lengths of the parts on the rings 1, 2, 3, 5+, 5-  from the autocorrelation c(m), m = 0..29
        a1 = Fr(int(sum(c)), 30); a2 = Fr(int(sum((-1) ** m * c[m] for m in range(30))), 30)
        a3 = sum(cos3(m) * int(c[m]) for m in range(30)) / 15
        a5p = sum((cos5(1, m) * int(c[m]) for m in range(30)), Q5(0)) * Fr(1, 15); a5m = sum((cos5(2, m) * int(c[m]) for m in range(30)), Q5(0)) * Fr(1, 15)
        return a1, a2, a3, a5p, a5m
    PARTS = [parts(AUT[r]) for r in range(240)]
    okc = all(Q5(pa[0] + (-1) ** m * pa[1] + cos3(m) * pa[2]) + cos5(1, m) * pa[3] + cos5(2, m) * pa[4] == int(AUT[r][m]) for r, pa in enumerate(PARTS) for m in range(30))
    check(T_('1 autocorrelation, all 240 roots, m = 0..29, exact:  <W^m a, a> = |a_1|^2 + (-1)^m |a_2|^2 + cos(2 pi m/3) |a_3|^2 + cos(2 pi m/5) |a_5+|^2 + cos(4 pi m/5) |a_5-|^2'), okc)
    say('   squared parts (|a_1|^2, |a_2|^2, |a_3|^2, |a_5+|^2, |a_5-|^2) and the autocorrelation m = 0..9 (10..29 repeat unless a colour part):')
    for nm_, rs in (('nucleon orbit 1', nuc_orbs[0][:1]), ('nucleon orbit 2', nuc_orbs[1][:1]), ('place', H5[:1]), ('changer', [CH]), ('mover', MOV[:1])):
        r = rs[0]; say('   %-16s %s | %s' % (nm_, tuple(str(x) for x in PARTS[r]), [int(x) for x in AUT[r][:10]]))
    for o in nuc_orbs: assert len({tuple(AUT[r]) for r in o}) == 1 and len({str(PARTS[r]) for r in o}) == 1
    acs = sorted(tuple(int(x) for x in AUT[o[0]][:10]) for o in nuc_orbs)
    check(T_('1 nucleon roots: parts 3/10, 1/2, 0, 3/5 +- 1/sqrt5; autocorrelations (2,-1,1,0,0,1,0,0,1,-1) on one orbit and (2,0,0,-1,1,1,1,-1,0,0) on the other; period 10; no colour part'),
          acs == [(2, -1, 1, 0, 0, 1, 0, 0, 1, -1), (2, 0, 0, -1, 1, 1, 1, -1, 0, 0)] and all(PARTS[r][:3] == (Fr(3, 10), Fr(1, 2), 0) and PARTS[r][3] + PARTS[r][4] == Fr(6, 5) for r in NUC)
          and all((AUT[r][:10] == AUT[r][10:20]).all() for r in NUC), acs)
    OB = next(o for o in nuc_orbs if AUT[o[0]][1] == -1); OA = next(o for o in nuc_orbs if AUT[o[0]][1] == 0)
    check(T_('1 on orbit B consecutive members are a linked deuteron at a place: a + W a = h; on orbit A members three ticks apart are: a + W^3 a = h'),
          all(idx(R[r] + R[int(W[r])]) in H5 for r in OB) and all(idx(R[r] + R[int(Wp[3][r])]) in H5 for r in OA),
          'B: ' + ' '.join(lab(idx(R[r] + R[int(W[r])])) for r in OB) + ' | A: ' + ' '.join(lab(idx(R[r] + R[int(Wp[3][r])])) for r in OA))
    say('   parts of all 240 roots: {(|a_1|^2, |a_2|^2, |a_3|^2, |a_5|^2 total): roots}', dict(sorted(C((str(p[0]), str(p[1]), str(p[2]), str(p[3] + p[4])) for p in PARTS).items())))
    say('   roots with a colour part (period 3 present): %d; with all three clocks: %d' % (sum(1 for p in PARTS if p[2] != 0), sum(1 for p in PARTS if p[1] != 0 and p[2] != 0 and not (p[3] + p[4] == 0))))
    # linked deuterons
    LD = [(p, n) for p in P for n in N if G[p, n] == -1]
    drow = C()
    for p, n in LD:
        seq = [frozenset((int(Wp[m][p]), int(Wp[m][n]))) for m in range(30)]
        per = next(m for m in range(1, 31) if seq[m % 30] == seq[0])
        hs = [H5.index(idx(R[int(Wp[m][p])] + R[int(Wp[m][n])])) for m in range(per)]
        where = ('B+B' if p in OB and n in OB else 'A+A' if p in OA and n in OA else 'A+B')
        shares = len(seq[0] & seq[1]); disjoint_all = len(set().union(*seq[:per])) == 2 * per
        drow[(where, per, tuple((h - hs[0]) % 5 for h in hs[:5]), 'D_1 shares %d with D_0' % shares, 'orbit covers %d roots' % len(set().union(*seq[:per])))] += 1
    say('   linked deuterons {p, n}, p + n = h (%d): (orbits of p and n, period of the set D_m, places h_m - h_0 for m = 0..4, overlap, cover): count' % len(LD))
    for k_, v in sorted(drow.items()): say('      ', k_, v)
    OUT['deuteron_orbits'] = {str(k_): v for k_, v in drow.items()}

    # ============================================================ 3. addition to multiplication: closed form
    say('\n== 3. from an addition to a multiplication: m -> (m mod 2, m mod 3, m mod 5)')
    CM = np.stack([G[Wp[d]] for d in range(30)])                     # CM[d, a, b] = <W^d a, b>
    U2 = np.stack([CM[i::2].sum(axis=0) for i in range(2)]); U3 = np.stack([CM[i::3].sum(axis=0) for i in range(3)]); U5 = np.stack([CM[i::5].sum(axis=0) for i in range(5)])
    Tt = CM.sum(axis=0)
    sep = all((30 * CM[d] == 2 * U2[d % 2] + 3 * U3[d % 3] + 5 * U5[d % 5] - 2 * Tt).all() for d in range(30))
    check(T_('3 all 240 x 240 pairs: <W^m a, W^m\' b> depends on d = m - m\' only and is a SUM of one function of d mod 2, one of d mod 3, one of d mod 5 (additively separable on Z/2 x Z/3 x Z/5)'), sep)
    def S2direct(r, k, step=1):
        v = sum((R[int(Wp[(step * m) % 30][r])] for m in range(k)), np.zeros(8, dtype=np.int64)); return int(v @ CA @ v)
    def S2closed(pa, k):
        return Q5(k * k * pa[0] + D2(k) * pa[1] + D3(k) * pa[2]) + D5(1, k) * pa[3] + D5(2, k) * pa[4]
    okf = all(S2closed(PARTS[r], k) == S2direct(r, k) for r in range(240) for k in range(0, 31))
    check(T_('3 closed form, all 240 roots, k = 0..30, exact:  |sum_{m<k} W^m a|^2 = k^2 |a_1|^2 + [k odd] |a_2|^2 + D_3(k) |a_3|^2 + D_5,1(k) |a_5+|^2 + D_5,2(k) |a_5-|^2,  D_p,j(k) = sin^2(pi j k/p)/sin^2(pi j/p)'), okf)
    def O5(pa, k): return D5(1, k) * pa[3] + D5(2, k) * pa[4]
    for nm_, r in (('orbit B', OB[0]), ('orbit A', OA[0]), ('place', H5[0])):
        say('   %-8s k^2 x %s + [k odd] x %s + O_5(k mod 5) = %s ;  |S_k|^2, k = 1..10: %s' % (nm_, PARTS[r][0], PARTS[r][1], [str(O5(PARTS[r], k)) for k in range(5)], [S2direct(r, k) for k in range(1, 11)]))
    okn = all([O5(PARTS[r], k) for k in range(5)] == [Q5(0), Q5(Fr(6, 5)), Q5(Fr(4, 5)), Q5(Fr(4, 5)), Q5(Fr(6, 5))] for r in OB) and \
          all([O5(PARTS[r], k) for k in range(5)] == [Q5(0), Q5(Fr(6, 5)), Q5(Fr(14, 5)), Q5(Fr(14, 5)), Q5(Fr(6, 5))] for r in OA)
    check(T_('3 nucleon roots: |S_k|^2 = (3/10) k^2 + (1/2)[k odd] + O_5(k), O_5 = 0, 6/5, 4/5, 4/5, 6/5 on orbit B and 0, 6/5, 14/5, 14/5, 6/5 on orbit A: rational, period 10, no period-3 term'), okn)
    exlkB = [Fr(S2direct(OB[0], k) - 2 * k, 2) for k in range(1, 11)]; exlkA = [Fr(S2direct(OA[0], k) - 2 * k, 2) for k in range(1, 11)]
    say('   EX - LK = (|S_k|^2 - 2k)/2 = (3/20) k^2 - k + (1/4)[k odd] + O_5(k)/2, k = 1..10:  orbit B %s | orbit A %s' % ([str(x) for x in exlkB], [str(x) for x in exlkA]))
    say('   steps W^j on orbit B (sequence of |S_k|^2 to the closure): ' + ' ; '.join('j=%d: %s' % (j, [S2direct(OB[0], k, j) for k in range(1, 30 // math.gcd(30, j) + 1) if k <= 10 // math.gcd(10, j)]) for j in CLOCKS))
    say('   steps W^j on orbit A: ' + ' ; '.join('j=%d: %s' % (j, [S2direct(OA[0], k, j) for k in range(1, 10 // math.gcd(10, j) + 1)]) for j in CLOCKS))
    # the chain's own closures: where the oscillating part vanishes
    def osc_zero(pa, k): return (D2(k) * pa[1] + D3(k) * pa[2] == 0) and O5(pa, k) == Q5(0)
    zs = {}
    for nm_, r in (('nucleon root', OB[0]), ('place', H5[0]), ('mover', MOV[0]), ('changer', CH)): zs[nm_] = [k for k in range(1, 31) if osc_zero(PARTS[r], k)]
    full = [r for r in range(240) if PARTS[r][1] != 0 and PARTS[r][2] != 0 and not (PARTS[r][3] + PARTS[r][4] == 0)]
    if full: zs['a root with all three clocks'] = [k for k in range(1, 31) if osc_zero(PARTS[full[0]], k)]
    say('   k <= 30 where the oscillating part of |S_k|^2 is zero (the chain is the fixed part alone, S_k = k a_1):', zs)
    kz = {p: [k for k in range(1, 31) if k % p == 0] for p in (2, 3, 5)}
    say('   zeros of each kernel: clock 2 at even k; clock 3 at k = 3, 6, ..; clock 5 at k = 5, 10, ..; all three at 30; nucleon root (clocks 2 and 5 only) at k = 10, 20, 30')
    OUT['closed'] = dict(B=[str(x) for x in exlkB], A=[str(x) for x in exlkA], zeros=zs)

    # ============================================================ 2. wound chains as clusters
    say('\n== 2. wound chains as clusters of nucleon roots (sets of finite roots; a chain stops when the next image meets it)')
    PI = {r: i for i, r in enumerate(NUC)}
    FOURS = [frozenset(q) for q in itertools.combinations(NUC, 4) if sum(1 for r in q if r in P) == 2 and all(G[x, y] == 0 for x, y in itertools.combinations(q, 2))]
    assert all(any((R[sorted(q)].sum(axis=0) == 2 * R[h]).all() for h in H5) for q in FOURS)
    TRI = [frozenset(q) for q in itertools.combinations(NUC, 3) if sum(1 for r in q if r in P) in (1, 2)
           and sum(1 for a, b in itertools.combinations(q, 2) if G[a, b] == -1) == 2]
    say('   units: nucleon roots 20, linked deuterons %d, tritons and helium-3 with two links (then one exchange pair, |S|^2 = 4) %d, closed fours (2 + 2, all products 0, sum 2h) %d' % (len(LD), len(TRI), len(FOURS)))
    comp4 = C((sum(1 for r in q if r in OA), sum(1 for r in q if r in OB)) for q in FOURS)
    say('   closed fours by tick orbit (members on orbit A, on orbit B):', dict(comp4), '| W carries closed fours to closed fours:', all(frozenset(int(W[r]) for r in q) in set(FOURS) for q in FOURS),
        '| orbits of closed fours under W, lengths:', sorted(C(len({frozenset(int(Wp[m][r]) for r in q) for m in range(30)}) for q in FOURS).items()))
    check(T_('2 no closed four lies on one tick orbit: every closed four has members on both orbits'), all(a_ > 0 and b_ > 0 for a_, b_ in comp4), dict(comp4))
    UNITS = {'root': [frozenset([r]) for r in NUC], 'deuteron': [frozenset(d) for d in LD], 'triton/He-3': TRI, 'four': FOURS}
    SC = {}
    def stats(Cs):
        if Cs in SC: return SC[Cs]
        m = sorted(Cs); Z = sum(1 for r in m if r in P); A = len(m); S = R[m].sum(axis=0); s2 = int(S @ CA @ S)
        LK = sum(1 for a, b in itertools.combinations(m, 2) if G[a, b] == -1); EX = sum(1 for a, b in itertools.combinations(m, 2) if G[a, b] == 1)
        assert s2 == 2 * A + 2 * (EX - LK)
        g2 = int((BITS[m].sum(axis=0) ** 2).sum()); assert 2 * g2 == 12 * s2 - 3 * A * A + 9 * (A - 2 * Z) ** 2
        d = dict(Z=Z, N=A - Z, A=A, S2=s2, LK=LK, EX=EX, v=EX - LK, fours=sum(1 for q in FOURS if q <= Cs), block=int(LK == 0 and EX == 0), G2=g2, X=g2 - 15 * A)
        SC[Cs] = d; return d
    def chain(unit, steps):
        mem = [unit]; Cs = set(unit); cur = unit; i = 0; tot = 0
        while True:
            j = steps[i % len(steps)]; tot += j; cur = frozenset(int(Wp[j % 30][r]) for r in cur)
            if cur & Cs: return mem, ('closed' if cur <= Cs else 'meets (%d of %d)' % (len(cur & Cs), len(cur)))
            Cs |= cur; mem.append(cur); i += 1
    WIND = [(j,) for j in CLOCKS] + [(a, b) for a in CLOCKS for b in CLOCKS if a != b]
    FAM = collections.defaultdict(set)          # family -> set of clusters (every prefix C_k)
    BEST = {}
    for ut, us in UNITS.items():
        say('   -- unit: %s' % ut)
        for w in WIND:
            sig = collections.defaultdict(int)
            for u in us:
                mem, how = chain(u, w); Cs = frozenset(); row = []
                for mm in mem:
                    Cs = Cs | mm; d = stats(Cs); row.append((d['Z'], d['N'], d['S2'], d['LK'], d['EX'], d['v'], d['fours'], d['block'], d['G2']))
                    if w == (1,): FAM[ut + ' step 1'].add(Cs)
                    if len(w) == 1: FAM[ut + ' clocks'].add(Cs)
                    FAM[ut + ' all'].add(Cs); FAM['all'].add(Cs)
                    if len(w) == 1 and (ut != 'root' or w == (1,)): FAM['single steps'].add(Cs)
                sig[(tuple(row), how)] += 1
            if len(w) == 1:
                for (row, how), cnt in sorted(sig.items(), key=lambda t: (len(t[0][0]), t[0])):
                    inc = [row[0][5]] + [row[i][5] - row[i - 1][5] for i in range(1, len(row))]
                    say('      step W^%-2d x%-2d units | capacity %d units, A = %d, then %s | (Z,N) %s | |S|^2 %s | LK %s | EX %s | EX-LK %s | increments %s | fours %s | one block %s | G^2 %s' % (
                        w[0], cnt, len(row), row[-1][0] + row[-1][1], how, [(r_[0], r_[1]) for r_ in row], [r_[2] for r_ in row], [r_[3] for r_ in row], [r_[4] for r_ in row],
                        [r_[5] for r_ in row], inc, [r_[6] for r_ in row], [r_[7] for r_ in row], [r_[8] for r_ in row]))
            else:
                caps = C((len(row), row[-1][0] + row[-1][1], min(r_[5] for r_ in row), row[-1][5]) for (row, how), cnt in sig.items() for _ in range(cnt))
                BEST[(ut, w)] = caps
        alt = collections.defaultdict(C)
        for (u_, w), caps in BEST.items():
            if u_ == ut:
                for k_, v in caps.items(): alt[k_][w] += v
        say('      alternating steps (j1, j2): (units, A at the end, least EX-LK along the chain, EX-LK at the end): number of (winding, unit) | example winding')
        for k_, v in sorted(alt.items()): say('        ', k_, sum(v.values()), '|', next(iter(v)))
    # the longest chain of each unit type and the least value
    for fam in sorted(FAM):
        vals = C((stats(c)['A']) for c in FAM[fam])
        say('   family %-22s clusters %5d | by A: %s | least EX-LK by A: %s' % (fam, len(FAM[fam]), dict(sorted(vals.items())),
            {A: min(stats(c)['v'] for c in FAM[fam] if stats(c)['A'] == A) for A in sorted(vals)}))
    # special checks by hand
    c5 = frozenset(OB[:5]); c10 = frozenset(OB); f5 = [q for q in FOURS]
    okcap = all(len(chain(frozenset([r]), (1,))[0]) == 10 for r in NUC)
    fourcap = C((len(chain(q, (1,))[0]), chain(q, (1,))[1]) for q in FOURS); fourcap2 = C((len(chain(q, (2,))[0]), chain(q, (2,))[1]) for q in FOURS)
    check(T_('2 a chain of single nucleon roots by W closes on itself at k = 10: Z = N = 5, |S|^2 = 30, EX - LK = +5, S = 10 a_1: the fixed part alone'), okcap and stats(c10)['S2'] == 30 and stats(c10)['v'] == 5 and stats(c10)['Z'] == 5,
          dict(four_step1=dict(fourcap), four_step2=dict(fourcap2)))
    OUT['fam_sizes'] = {f: len(v) for f, v in FAM.items()}

    # increments A = 1..20 against the measured steps (GUIDE)
    say('\n   -- increments along the best single winding (orbit B, step W: every neighbouring pair linked), A = 1..10, then (i) the same orbit again on higher levels (copies: null pairs),')
    say('      (ii) the other orbit wound after it (best start).  Measured (GUIDE): the nuclide of C_k (first member a proton / a neutron), step = B(C_k) - B(C_k-1) in MeV, bound = a state below every break-up (run 2174)')
    def seqZN(o, start, k):
        m = [o[(start + i) % 10] for i in range(k)]; Z = sum(1 for r in m if r in P); return (Z, k - Z)
    sB = next(i for i, r in enumerate(OB) if r in P)
    # (ii) second orbit: best start
    best2 = None
    for s in range(10):
        seq = [stats(frozenset(OB) | frozenset(OA[(s + i) % 10] for i in range(k)))['v'] for k in range(1, 11)]
        xs = [stats(frozenset(OB) | frozenset(OA[(s + i) % 10] for i in range(k)))['X'] for k in range(1, 11)]
        if best2 is None or (sum(seq), seq) < (sum(best2[0]), best2[0]): best2 = (seq, xs, s)
    n2 = len({tuple(stats(frozenset(OB) | frozenset(OA[(s + i) % 10] for i in range(k)))['v'] for k in range(1, 11)) for s in range(10)})
    V = [0] + [stats(frozenset(OB[(sB + i) % 10] for i in range(k)))['v'] for k in range(1, 11)] + best2[0]
    X = [0] + [stats(frozenset(OB[(sB + i) % 10] for i in range(k)))['X'] for k in range(1, 11)] + best2[1]
    Vst = [0] + [Fr(S2direct(OB[sB], k) - 2 * k - 4 * max(0, k - 10), 2) for k in range(1, 21)]          # (i) copies, a null pair counted 0
    Vst2 = [0] + [Fr(S2direct(OB[sB], k) - 2 * k, 2) for k in range(1, 21)]                               # (i) a null pair at its product 2
    rows = []
    for k in range(1, 21):
        zn = (k + 1) // 2, k // 2; zm = (zn[1], zn[0])
        def stp(q, k=k):
            prev = ((q[0] - 1, q[1]) if (q[0] > q[1]) else (q[0], q[1] - 1)) if k > 1 else None
            if q[0] == q[1]: prev = (q[0] - 1, q[1]) if zn == q and False else None
            return prev
        # previous nuclide on the chain: alternate kinds, first a proton: k odd adds a proton, k even a neutron
        pv = ((k) // 2, (k - 1) // 2) if k > 1 else None                       # (Z,N) of C_(k-1), first member a proton
        def step(q, p_):
            if p_ is None: return 0.0
            b1, b0 = Btot(q), Btot(p_)
            return None if b1 is None or b0 is None else b1 - b0
        sp = step(zn, pv); sn_ = step(zm, (pv[1], pv[0]) if pv else None)
        rows.append(dict(k=k, zn=zn, d=V[k] - V[k - 1], dX=X[k] - X[k - 1], dst=Vst[k] - Vst[k - 1], dst2=Vst2[k] - Vst2[k - 1], sp=sp, sn=sn_,
                         bp=M74.get(nm(zn), {}).get('n') if zn in GS else None, bn=M74.get(nm(zm), {}).get('n') if zm in GS else None))
        say('      A=%2d  EX-LK %3d  D %+3d | overlap X %5d  D %+4d | copies: null 0: D %+5s, null 2: D %+5s | %-6s step %8s bound %-4s | %-6s step %8s bound %s' % (
            k, V[k], V[k] - V[k - 1], X[k], X[k] - X[k - 1], Vst[k] - Vst[k - 1], Vst2[k] - Vst2[k - 1], nm(zn), '%.2f' % sp if sp is not None else '-', rows[-1]['bp'],
            nm(zm), '%.2f' % sn_ if sn_ is not None else '-', rows[-1]['bn']))
    say('      (second orbit: %d distinct sequences over the 10 starts; shown the least; start %d)' % (n2, best2[2]))
    def signscore(key, lo=2, hi=20):
        rr = [r for r in rows if lo <= r['k'] <= hi and r['sp'] is not None and r['bp'] is not None]
        hit_b = sum(1 for r in rr if (r[key] < 0) == (r['bp'] >= 1)); hit_s = sum(1 for r in rr if (r[key] < 0) == (r['sp'] > 0))
        rho = spearman([-float(r[key]) for r in rr], [r['sp'] for r in rr])
        return len(rr), hit_b, hit_s, rho
    for key, txt in (('d', 'D(EX-LK), second orbit'), ('dX', 'D(overlap X), second orbit'), ('dst', 'D(EX-LK), copies null 0'), ('dst2', 'D(EX-LK), copies null 2')):
        for lo, hi in ((2, 10), (2, 20)):
            n_, hb, hs, rho = signscore(key, lo, hi)
            say('      GUIDE %-28s A = %d..%d: step negative iff nuclide bound: %d of %d | iff measured step > 0: %d of %d | rank correlation of -D with the measured step: %s' % (txt, lo, hi, hb, n_, hs, n_, '%.2f' % rho if rho is not None else 'n/a'))
            OUT['sign %s %d-%d' % (key, lo, hi)] = (n_, hb, hs, rho)
    base = [r for r in rows if 2 <= r['k'] <= 20 and r['bp'] is not None and r['sp'] is not None]
    say('      baselines on the same rows: "every step bound": nuclide bound %d of %d, measured step > 0: %d of %d' % (sum(1 for r in base if r['bp'] >= 1), len(base), sum(1 for r in base if r['sp'] > 0), len(base)))
    OUT['incr'] = dict(V=[int(x) for x in V], X=[int(x) for x in X], Vst=[str(x) for x in Vst])
    # chain of closed fours and of deuterons by places
    for ut, j in (('four', 1), ('four', 2), ('deuteron', 1), ('deuteron', 2)):
        seqs = C()
        for u in UNITS[ut]:
            mem, how = chain(u, (j,)); Cs = frozenset(); row = []
            for mm in mem: Cs = Cs | mm; row.append(stats(Cs)['v'])
            seqs[(tuple(row), how)] += 1
        say('   chain of %ss by W^%d: (EX-LK by units, how it ends): units' % (ut, j), dict(seqs))

    # ============================================================ 5. scores with run 2174's scoring
    say('\n== 5. scores (GUIDE): states = distinct values of a family\'s clusters below the least sum over two fragments (fragments: the family\'s own least values, free nucleons 0)')
    def predict(fam, crit, keys):
        E = collections.defaultdict(set)
        for c in FAM[fam]:
            d = stats(c); E[(d['Z'], d['N'])].add(d[crit])
        eb = {}
        def ebest(z, n):
            if (z, n) in eb: return eb[(z, n)]
            if z + n == 1: eb[(z, n)] = (0, None); return eb[(z, n)]
            thr = None
            for z1 in range(0, z + 1):
                for n1 in range(0, n + 1):
                    if (z1, n1) in ((0, 0), (z, n)) or (z1, n1) > (z - z1, n - n1): continue
                    v = ebest(z1, n1)[0] + ebest(z - z1, n - n1)[0]
                    if thr is None or v < thr: thr = v
            own = min(E[(z, n)]) if (z, n) in E else None
            eb[(z, n)] = (thr if own is None else min(own, thr), thr); return eb[(z, n)]
        pr = {}
        for k in keys:
            if k[0] + k[1] == 1: pr[k] = 1; continue
            thr = ebest(*k)[1]; pr[k] = sum(1 for v in E.get(k, ()) if v < thr)
        return pr
    def score(pr, label, keys):
        ch = cn = bh = 0; miss = []
        for k in keys:
            p, m = pr[k], MEAS[k]
            if cls(p) == cls(m): ch += 1; bh += (m >= 1)
            else: miss.append('%s %d/%d' % (nm(k), p, m))
            cn += (p == m)
        bt = sum(1 for k in keys if MEAS[k] >= 1)
        say('   %-46s class %2d/%d | count %2d/%d | bound ones %2d/%d | misses (predicted/measured): %s' % (label, ch, len(keys), cn, len(keys), bh, bt, '; '.join(miss) or 'none'))
        return dict(cls=ch, count=cn, bound=bh, n=len(keys), misses=miss)
    OUT['scores'] = {}
    for keys, tag in ((KEYS8, 'A<=8 (27)'), (KEYS16, 'A<=16 (%d)' % len(KEYS16))):
        say('   -- %s' % tag)
        for fam in ('root step 1', 'root clocks', 'single steps', 'root all', 'deuteron all', 'four all', 'all'):
            for crit, ct in (('v', 'EX-LK'), ('X', 'overlap X')):
                OUT['scores']['%s | %s | %s' % (tag, fam, ct)] = score(predict(fam, crit, keys), '%s, %s' % (fam, ct), keys)
        OUT['scores']['%s | baseline' % tag] = score({k: 1 for k in keys}, 'baseline: exactly one state', keys)
        OUT['scores']['%s | unbound' % tag] = score({k: (1 if k[0] + k[1] == 1 else 0) for k in keys}, 'baseline: nothing bound', keys)
    # the plain question: least value by A along the wound chains, is 5 or 8 special?
    for fam in ('root step 1', 'single steps', 'all'):
        pr = predict(fam, 'v', KEYS16)
        say('   %-14s bound by EX-LK (A: nuclides): %s' % (fam, {A: [nm(k) for k in KEYS16 if k[0] + k[1] == A and pr[k]] for A in range(2, 17) if any(pr[k] for k in KEYS16 if k[0] + k[1] == A)}))

    # ============================================================ 4. the fold at E12
    say('\n== 4. the fold seen at E12: frames f_i = f(C4^i a) of the members; position x_i = f_i - T/4 (Euclidean on the plane sum x_i = 0); printed 4x = 4f - T')
    FR = {r: np.array(Fm.frame(ROOTS[r], order), dtype=np.int64) for r in set(NUC) | set(H5)}
    X4 = {r: 4 * FR[r] - FR[r].sum() for r in FR}
    for nm_, o in (('orbit B', OB), ('orbit A', OA), ('places', H5)):
        say('   %-8s' % nm_ + ' '.join('%s:T=%d,4x=%s' % (lab(r), int(FR[r].sum()), tuple(int(v) for v in X4[r])) for r in o))
        cen = sum(X4[r] for r in o); n_ = len(o)
        rad = [Fr(int(((n_ * X4[r] - cen) ** 2).sum()), 16 * n_ * n_) for r in o]
        dist = C(Fr(int(((X4[a] - X4[b]) ** 2).sum()), 16) for a, b in itertools.combinations(o, 2))
        stepd = [Fr(int(((X4[o[i]] - X4[o[(i + 1) % n_]]) ** 2).sum()), 16) for i in range(n_)]
        M_ = np.array([X4[r] for r in o], dtype=float); rank = int(np.linalg.matrix_rank(M_ - M_.mean(axis=0)))
        say('            |x - centre|^2: %s | step^2 between neighbours: %s | pair distances^2: %s | dimension spanned: %d' % ([str(v) for v in rad], [str(v) for v in stepd], {str(k_): v for k_, v in sorted(dist.items())}, rank))
        OUT['fold ' + nm_] = dict(rad=[str(v) for v in rad], steps=[str(v) for v in stepd], rank=rank, T=[int(FR[r].sum()) for r in o])
    def rms2(m):
        n_ = len(m); cen = sum(X4[r] for r in m); return Fr(int(sum(((n_ * X4[r] - cen) ** 2).sum() for r in m)), 16 * n_ * n_ * n_)
    say('   rms radius^2 of C_k (about its own centre), k = 1..10, over the 10 starts: least, mean, greatest; measured charge radius (fm) of the nuclide (GUIDE)')
    RR = {}
    for nm_, o in (('orbit B', OB), ('orbit A', OA)):
        for k in range(1, 11):
            v = [rms2([o[(s + i) % 10] for i in range(k)]) for s in range(10)]; RR[(nm_, k)] = (min(v), sum(v) / 10, max(v))
    for k in range(1, 11):
        zn = ((k + 1) // 2, k // 2); zm = (zn[1], zn[0])
        say('      k=%2d  B: %8.3f %8.3f %8.3f | A: %8.3f %8.3f %8.3f | measured r: %s %s, %s %s' % ((k,) + tuple(float(x) for x in RR[('orbit B', k)]) + tuple(float(x) for x in RR[('orbit A', k)]) + (nm(zn), radius(zn), nm(zm), radius(zm))))
    tet = C()
    for o in (OB, OA):
        for s in range(10):
            m = [o[(s + i) % 10] for i in range(4)]; tet[len({int(((X4[a] - X4[b]) ** 2).sum()) for a, b in itertools.combinations(m, 2)})] += 1
    tet4 = C(len({int(((X4[a] - X4[b]) ** 2).sum()) for a, b in itertools.combinations(sorted(q), 2)}) for q in FOURS)
    say('   k = 4: number of distinct pair distances among the four members (1 = a regular tetrahedron): chains %s | closed fours %s' % (dict(tet), dict(tet4)))
    xs, ys = [], []
    for k in range(4, 11):
        r_ = radius(((k + 1) // 2, k // 2)) or radius((k // 2, (k + 1) // 2))
        if r_ and RR[('orbit B', k)][1] > 0: xs.append(math.sqrt(float(RR[('orbit B', k)][1]))); ys.append(r_)
    lg = [(math.log(k), math.log(math.sqrt(float(RR[('orbit B', k)][1])))) for k in range(2, 11)]
    mx = sum(a for a, _ in lg) / len(lg); my = sum(b for _, b in lg) / len(lg); slope = sum((a - mx) * (b - my) for a, b in lg) / sum((a - mx) ** 2 for a, _ in lg)
    say('   GUIDE: log-log slope of the mean rms radius against k (k = 2..10, orbit B): %.3f (A^(1/3) would be 0.333); rank correlation with measured radii, A = 4..10 (%d nuclides): %s' % (slope, len(xs), '%.2f' % spearman(xs, ys) if len(xs) > 2 and spearman(xs, ys) is not None else 'n/a'))
    OUT['fold'] = dict(slope=slope, rmsB=[float(RR[('orbit B', k)][1]) for k in range(1, 11)], rmsA=[float(RR[('orbit A', k)][1]) for k in range(1, 11)], tet=dict(tet), tet4=dict(tet4))
    OUT['aut'] = acs; OUT['orbit_lengths'] = dict(sorted(C(len(o) for o in orbs.values()).items()))
    return OUT

SA = run(tick.STANDARD_ORDER, 'standard')
SB = run(tick.LITERAL_ORDER, 'literal')
say('\n' + '#' * 110 + '\n# the two orders compared\n' + '#' * 110)
for key in ('orbit_lengths', 'aut', 'deuteron_orbits', 'closed', 'incr', 'fam_sizes', 'scores'):
    check('orders: %s the same in both orders' % key, json.dumps(SA[key], sort_keys=True, default=str) == json.dumps(SB[key], sort_keys=True, default=str))
for key in ('fold orbit B', 'fold orbit A', 'fold places', 'fold'):
    say('   %s the same in both orders: %s' % (key, json.dumps(SA[key], sort_keys=True, default=str) == json.dumps(SB[key], sort_keys=True, default=str)))
RES['standard'] = SA; RES['literal'] = SB
say('\nchecks: %d, failing: %d %s' % (sum(1 for v in RES.values() if isinstance(v, dict) and 'ok' in v), len(FAILS), FAILS))
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
