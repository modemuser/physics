"""run2172: gamma as a mover let go, made exact.  What can leave with (A, N - Z) unchanged; clusters joined by movers
as a graph of states and the ladder of |S|^2; the place algebra sl(5) and what behaves (or not) as spin and parity;
the mover's day.  Labels: the tick's frame (CRY-1885), standard order.  Exact integers / Fractions.
Run: PYTHONPATH=. .venv/bin/python sims/run2172/run.py > sims/run2172/out.txt
"""
import sys, os, json, itertools, collections, csv
sys.dont_write_bytecode = True
from fractions import Fraction as Fr
from math import comb
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np
from physics import e8, tick, frame as Fm
from physics.labels import tick_frame_label

C = collections.Counter
RES = {}; FAILS = []
def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def say(*a): print(*a, flush=True)
def fs(x):
    x = Fr(x); return str(x.numerator) if x.denominator == 1 else f'{x.numerator}/{x.denominator}'

R = np.array(e8.ROOTS, dtype=np.int64); CA = np.array(e8.CARTAN, dtype=np.int64)
G = R @ CA @ R.T
ROOTS = [tuple(int(x) for x in r) for r in R]; IDX = {r: i for i, r in enumerate(ROOTS)}
idx = lambda v: IDX.get(tuple(int(t) for t in v), -1)
ip = lambda u, v: int(np.asarray(u) @ CA @ np.asarray(v))
WT = np.array(tick.tick_matrix(), dtype=np.int64)
W = np.array([idx(WT @ R[i]) for i in range(240)]); NEG = np.array([idx(-R[i]) for i in range(240)])
F = np.array([tick.day_sum(ROOTS[i]) for i in range(240)])
BITS = np.array([tick.bits(ROOTS[i]) for i in range(240)], dtype=np.int64)
LAB = [tick_frame_label(ROOTS[i]) for i in range(240)]
FR4 = [tuple(int(x) for x in Fm.frame(ROOTS[r])) for r in range(240)]
def orbit(r):
    o = [int(r)]
    while W[o[-1]] != r: o.append(int(W[o[-1]]))
    return o

# ---------------------------------------------------------------- 0. places, nucleon roots, changer, movers (as runs 2160, 2161)
cyc5 = [r for r in range(240) if len(orbit(r)) == 5 and F[r] == -6 and all(G[r, s] == 1 for s in orbit(r)[1:])]
H5 = orbit(min(cyc5)); assert set(cyc5) == set(H5)
J6 = [r for r in range(240) if all(G[r, h] == 1 for h in H5)]
eights = [H5 + list(T) for T in itertools.combinations(J6, 3) if all(G[a, b] == 1 for a, b in itertools.combinations(T, 2))]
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
assert len(P) == 10 and len(N) == 10 and len(cset) == 1 and len(J6) == 6 and len(eights) == 2
CH = next(iter(cset))
MOV = sorted({idx(R[a] - R[b]) for a in H5 for b in H5 if a != b})
MOVPAIR = {idx(R[H5[i]] - R[H5[j]]): (j, i) for i in range(5) for j in range(5) if i != j}   # mover h_i - h_j: 'from place j to place i'
s5 = R[H5].sum(axis=0); cv = R[CH]
kind = {}
for r in range(240): kind[r] = LAB[r].kind
for h in H5: kind[h] = 'place'; kind[NEG[h]] = '-place'
for p in P: kind[p] = 'p'; kind[NEG[p]] = 'e'
for n in N: kind[n] = 'n'; kind[NEG[n]] = 'nu'
for m in MOV: kind[m] = 'mover'
kind[CH] = 'c'; kind[NEG[CH]] = '-c'
for j in J6: kind[j] = 'joiner'; kind[NEG[j]] = '-joiner'
check('0 five places, 10 + 10 nucleon roots, one changer, 20 movers, six joiners, two eights', len(H5) == 5 and len(MOV) == 20)

# ---------------------------------------------------------------- 1. what can leave with nothing changed
say('\n== 1. what can leave with (A, N - Z) unchanged')
a_of = lambda r: Fr(ip(R[r], s5), 3); nz_of = lambda r: -ip(R[r], cv)
check('1 charges as products: Y = <x, s5>/6, T3 = <x, c>/2, Q = <x, s5/6 + c/2> on all 240 (tick labels); so A = <S, s5>/3, N - Z = -<S, c>, Q(S) = Z',
      all(LAB[r].Y == Fr(ip(R[r], s5), 6) and LAB[r].T3 == Fr(ip(R[r], cv), 2) and LAB[r].charge == Fr(ip(R[r], s5), 6) + Fr(ip(R[r], cv), 2) for r in range(240))
      and all(a_of(r) == 1 and nz_of(r) == (-1 if r in P else 1) for r in P + N))
zero5 = [r for r in range(240) if ip(R[r], s5) == 0 and ip(R[r], cv) == 0]
z5 = C((kind[r], LAB[r].colour, fs(LAB[r].charge), fs(LAB[r].T3), fs(LAB[r].Y)) for r in zero5)
say('   roots with product 0 with s5 and with c (kind, colour, Q, T3, Y):', dict(z5))
six = [r for r in zero5 if r not in MOV]
check('1 of the 240 roots exactly 26 have (A, N - Z) = (0, 0): the 20 movers and SIX others, and the six are the six gluons: colour 8, Q = T3 = Y = 0',
      len(zero5) == 26 and len(six) == 6 and all(LAB[r].kind == 'gluon' and LAB[r].colour == '8' and LAB[r].charge == 0 for r in six))
check('1 all 20 movers: colourless (colour 1), T3 = 0, Y = 0, Q = 0, day sum f = 0',
      all(LAB[m].colour == '1' and LAB[m].T3 == 0 and LAB[m].Y == 0 and LAB[m].charge == 0 and F[m] == 0 for m in MOV), C(LAB[m].kind for m in MOV))
check('1 the six gluons are the movers among the three ADDED places, and the same six for both eights',
      all(set(six) == {idx(R[a] - R[b]) for a in E[5:] for b in E[5:] if a != b} for E in eights))
neutral = [r for r in range(240) if LAB[r].charge == 0 and LAB[r].colour == '1']
say('   all electrically neutral colourless roots (Q = 0, colour 1) by kind:', dict(C(kind[r] for r in neutral)), '| total', len(neutral))
RES['neutral_colourless'] = dict(C(kind[r] for r in neutral))
# eight places
for e_i, E in enumerate(eights):
    s8 = R[E].sum(axis=0)
    g0 = [r for r in range(240) if ip(R[r], s8) == 0]
    mov8 = sorted({idx(R[a] - R[b]) for a in E for b in E if a != b})
    g0c = [r for r in g0 if ip(R[r], cv) == 0]
    tab = C((LAB[r].kind, LAB[r].colour, fs(LAB[r].charge), fs(LAB[r].T3)) for r in mov8)
    say('   eight %d: the 56 movers (kind, colour, Q, T3):' % e_i, dict(tab))
    check('1 eight %d: grade 0 (product 0 with the sum of the eight) = exactly the 56 movers; with product 0 with c also: the same 26 (20 + 6 gluons); neutral AND colourless: the 20 only' % e_i,
          set(g0) == set(mov8) and len(mov8) == 56 and set(g0c) == set(zero5) and {r for r in mov8 if LAB[r].charge == 0 and LAB[r].colour == '1'} == set(MOV))
    RES['eight%d_movers' % e_i] = {str(k): v for k, v in tab.items()}
# Cartan
M2 = np.array([s5, cv]); gram2 = M2 @ CA @ M2.T
say('   Cartan: all eight directions have weight 0 (no charge of any kind). Gram of (s5, c):', gram2.tolist(),
    '| Q-dual = s5/6 + c/2, |Q-dual|^2 =', fs(Fr(int(gram2[0, 0]), 36) + Fr(int(gram2[1, 1]), 4) + Fr(int(gram2[0, 1]), 6)))
check('1 the direction of Q (the textbook photon, a Cartan direction) is s5/6 + c/2: it lies in the plane of s5 and c, to which every mover is perpendicular; <s5, c> = 0',
      int(gram2[0, 1]) == 0 and all(ip(R[m], s5) == 0 and ip(R[m], cv) == 0 for m in MOV))
NUC_ALL = P + N
# frames at E12
def fr_stats(rs): return dict(C((FR4[r], sum(FR4[r]), sum(FR4[r]) ** 2 - sum(x * x for x in FR4[r])) for r in rs))
say('   frames at E12 (four day sums under the turn of four; T; m^2 = T^2 - sum f_i^2):')
for nm, rs in (('mover', MOV), ('gluon', six), ('changer', [CH]), ('place', H5), ('proton root', P), ('neutron root', N)):
    st = fr_stats(rs); say('     %-13s' % nm, {str(k): v for k, v in sorted(st.items())})
    RES['frames_' + nm] = {str(k): v for k, v in st.items()}
zero_frame = [r for r in range(240) if FR4[r] == (0, 0, 0, 0)]
single_link = [r for r in range(240) if sum(1 for x in FR4[r] if x) == 1]
say('   roots with the zero frame:', dict(C(kind[r] for r in zero_frame)), '| roots whose frame is on ONE link only (c n_j):', dict(C((kind[r], tuple(sorted(FR4[r]))) for r in single_link)))
RES['zero_frame'] = dict(C(kind[r] for r in zero_frame)); RES['single_link'] = {str(k): v for k, v in C((kind[r], tuple(sorted(FR4[r]))) for r in single_link).items()}
mov_frames = C(FR4[m] for m in MOV)
RES['mover_frames'] = {str(k): v for k, v in mov_frames.items()}
# sheddings of CRY-1705: frame(a) - frame(b) = c n_j, c != 0
shed = []
for a in range(240):
    for b in range(240):
        if a == b: continue
        d = [x - y for x, y in zip(FR4[a], FR4[b])]
        nzc = [x for x in d if x]
        if len(nzc) == 1: shed.append((a, b, nzc[0]))
sh_tab = C((kind[a], kind[b], c, 'root' if idx(R[a] - R[b]) >= 0 else 'no root', fs(LAB[a].charge - LAB[b].charge), fs(a_of(a) - a_of(b)), nz_of(a) - nz_of(b)) for a, b, c in shed)
say('   pairs of roots whose frames differ on ONE link (a sheds c n_j to become b): %d ordered pairs, c values %s' % (len(shed), dict(C(c for _, _, c in shed))))
nuc = set(P + N + H5)
sh_nuc = {k: v for k, v in sh_tab.items() if k[0] in ('p', 'n', 'place') and k[1] in ('p', 'n', 'place')}
say('   m^2 of the 20 movers\' frames:', dict(sorted(C(sum(FR4[m]) ** 2 - sum(x * x for x in FR4[m]) for m in MOV).items())), '| null and not zero:', sum(1 for m in MOV if FR4[m] != (0, 0, 0, 0) and sum(FR4[m]) ** 2 == sum(x * x for x in FR4[m])))
say('   the two movers with the zero frame (from, to):', [MOVPAIR[m] for m in MOV if FR4[m] == (0, 0, 0, 0)], '| own time T of the 20:', dict(sorted(C(sum(FR4[m]) for m in MOV).items())))
RES['mover_m2'] = dict(C(sum(FR4[m]) ** 2 - sum(x * x for x in FR4[m]) for m in MOV))
say('   among them between nucleus roots (kind a, kind b, c, a - b a root?, dQ, dA, d(N-Z)):', sh_nuc)
sh_same = [(a, b, c) for a, b, c in shed if LAB[a].charge == LAB[b].charge and a_of(a) == a_of(b) and nz_of(a) == nz_of(b)]
say('   sheddings that change neither Q nor A nor N - Z: %d;' % len(sh_same), dict(C((kind[a], kind[b], c, kind.get(idx(R[a] - R[b]), 'no root')) for a, b, c in sh_same)))
RES['sheddings'] = dict(total=len(shed), c=dict(C(c for _, _, c in shed)), neutral=len(sh_same),
                        neutral_kinds={str(k): v for k, v in C((kind[a], kind[b], c, kind.get(idx(R[a] - R[b]), 'no root')) for a, b, c in sh_same).items()},
                        nucleus={str(k): v for k, v in sh_nuc.items()})

# two movers whose frames differ on one link: m - m' has the frame c n_j
mm = [(a, b, c) for a, b, c in shed if a in MOV and b in MOV and c > 0]
say('   pairs of movers (m, m\') with frame(m) - frame(m\') = 4 n_j: %d; (m as from->to, m\', <m, m\'>, link j, frame m, frame m\'):' % len(mm))
two_step = 0; two_nuc = 0
for a, b, c in mm:
    j = [k for k in range(4) if FR4[a][k] != FR4[b][k]][0]
    one_n = sum(1 for x in NUC_ALL if G[x, a] == -1 and G[idx(R[x] + R[a]), NEG[b]] == -1) + sum(1 for x in NUC_ALL if G[x, NEG[b]] == -1 and G[idx(R[x] + R[NEG[b]]), a] == -1)
    pair_n = sum(1 for x in NUC_ALL for y in NUC_ALL if x != y and G[x, a] == -1 and G[y, NEG[b]] == -1)
    two_step += one_n; two_nuc += pair_n
    say('      ', MOVPAIR[a], MOVPAIR[b], int(G[a, b]), j, FR4[a], FR4[b], '| one nucleon root moved by m then -m\' (either order):', one_n, '| two different nucleon roots, one by m, one by -m\':', pair_n)
RES['mover_pairs_one_link'] = dict(pairs=len(mm), products=dict(C(int(G[a, b]) for a, b, c in mm)), links=dict(C([k for k in range(4) if FR4[a][k] != FR4[b][k]][0] for a, b, c in mm)), one_nucleon_two_steps=two_step, two_nucleons=two_nuc)
check('1 no single mover has a frame on one link, but %d pairs of movers have frames that differ by exactly 4 n_j: two slot changes together can shed one link\'s frame' % len(mm), len(mm) > 0 and not any(sum(1 for x in FR4[m] if x) == 1 for m in MOV), RES['mover_pairs_one_link'])

# ---------------------------------------------------------------- 2. clusters joined by movers
say('\n== 2. clusters of nucleon roots joined by movers (five places, A <= 8)')
NUC = P + N; G20 = G[np.ix_(NUC, NUC)].astype(np.int64)
L20 = (G20 == -1).astype(np.int64); E20 = (G20 == 1).astype(np.int64); np.fill_diagonal(E20, 0)
V20 = R[NUC]
# neighbours by one mover: same kind, slots sharing exactly one place
nbr = {i: [j for j in range(20) if j != i and (i < 10) == (j < 10) and len(slot[NUC[i]] & slot[NUC[j]]) == 1] for i in range(20)}
check('2 a mover added to a nucleon root (product -1) gives a root of the same kind whose slot shares one place: 6 a root, 120 in all; the difference of every such pair is a mover',
      all(len(v) == 6 for v in nbr.values()) and all(idx(R[NUC[j]] - R[NUC[i]]) in MOV for i in nbr for j in nbr[i])
      and sum(1 for a in NUC for m in MOV if G[a, m] == -1) == 120 and all(kind[idx(R[a] + R[m])] == kind[a] for a in NUC for m in MOV if G[a, m] == -1))
FOURS = set()
for pp in itertools.combinations(range(10), 2):
    for nn in itertools.combinations(range(10, 20), 2):
        Sx = pp + nn
        if all(G20[a, b] == 0 for a, b in itertools.combinations(Sx, 2)):
            v = V20[list(Sx)].sum(axis=0)
            if any((v == 2 * R[h]).all() for h in H5): FOURS.add(frozenset(Sx))
assert len(FOURS) == 30
NAMES = {(1, 1): 'd', (1, 2): 't', (2, 1): 'He-3', (2, 2): 'He-4', (2, 3): 'He-5', (3, 2): 'Li-5', (3, 3): 'Li-6', (3, 4): 'Li-7', (4, 3): 'Be-7', (4, 4): 'Be-8', (2, 4): 'He-6', (2, 6): 'He-8'}
LEVELS = {}
def analyse(Z, Nn, detail=False):
    sets = [pp + nn for pp in itertools.combinations(range(10), Z) for nn in itertools.combinations(range(10, 20), Nn)]
    X = np.zeros((len(sets), 20), dtype=np.int64)
    for k, s in enumerate(sets): X[k, list(s)] = 1
    S2 = np.einsum('ki,ij,kj->k', X, G20, X); LK = np.einsum('ki,ij,kj->k', X, L20, X) // 2; EX = np.einsum('ki,ij,kj->k', X, E20, X) // 2
    A = Z + Nn
    assert (S2 == 2 * A + 2 * (EX - LK)).all()
    pos = {s: k for k, s in enumerate(sets)}
    parent = list(range(len(sets)))
    def find(x):
        while parent[x] != x: parent[x] = parent[parent[x]]; x = parent[x]
        return x
    dS = C(); deg = C(); perstate = {}
    for k, s in enumerate(sets):
        ss = set(s); out = []
        for a in s:
            for b in nbr[a]:
                if b in ss: continue
                t = tuple(sorted(ss - {a} | {b})); k2 = pos[t]
                d = int(S2[k2] - S2[k]); dS[d] += 1; out.append(d)
                ra, rb = find(k), find(k2)
                if ra != rb: parent[ra] = rb
        deg[len(out)] += 1
        if detail: perstate[k] = tuple(sorted(C(out).items()))
    comps = len({find(k) for k in range(len(sets))})
    lev = dict(sorted(C(int(x) for x in S2).items()))
    sums = len({tuple(int(v) for v in (X[k] @ V20)) for k in range(len(sets))})
    cls = dict(sorted(C((int(S2[k]), int(LK[k]), int(EX[k])) for k in range(len(sets))).items()))
    nf = C(sum(1 for f in FOURS if f <= set(s)) for s in sets) if A >= 4 else {}
    return dict(sets=sets, S2=S2, LK=LK, EX=EX, levels=lev, dS=dict(sorted(dS.items())), comps=comps, sums=sums, classes=cls, deg=dict(deg), perstate=perstate, fours=dict(nf))
say('   |S|^2 = 2A + 2(exchange pairs - links); one mover: a -> a + m, D|S|^2 = 2<S - a, m>; D(sum G^2) = 6 D|S|^2 (CRY-1910)')
say('   (Z, N) name: states | distinct sums S | components of the mover graph | levels {|S|^2: states} | D|S|^2 over all mover steps')
allD = C(); conn = True; parity_ok = True
for A in range(1, 9):
    for Z in range(0, A + 1):
        Nn = A - Z
        if Z > Nn: continue                    # (Z, N) and (N, Z) are mirror images (reflection in the changer)
        r = analyse(Z, Nn, detail=(A <= 4))
        LEVELS[(Z, Nn)] = r
        for d, v in r['dS'].items(): allD[d] += v
        conn = conn and r['comps'] == 1
        say('   (%d,%d) %-5s: %6d | %5d | %d | %s | %s' % (Z, Nn, NAMES.get((Z, Nn), ''), len(r['sets']), r['sums'], r['comps'], r['levels'], r['dS']))
        RES['levels_%d_%d' % (Z, Nn)] = dict(states=len(r['sets']), sums=r['sums'], components=r['comps'], levels=r['levels'], dS=r['dS'], closed_fours=r['fours'])
check('2 the mover graph of every (Z, N) with A <= 8 is connected: every cluster reaches every other with the same counts by movers', conn)
check('2 one mover changes |S|^2 by an even number between -2(A-1) and 2(A-1); over A <= 8 the values met are', all(d % 2 == 0 for d in allD), dict(sorted(allD.items())))
say('\n   classes (|S|^2, links, exchange pairs): states, for A <= 4')
for key in ((1, 1), (0, 2), (1, 2), (0, 3), (2, 2), (1, 3), (0, 4)):
    say('   ', key, NAMES.get(key, ''), LEVELS[key]['classes'])
    RES['classes_%d_%d' % key] = {str(k): v for k, v in LEVELS[key]['classes'].items()}
d = LEVELS[(1, 1)]; t = LEVELS[(1, 2)]; h4 = LEVELS[(2, 2)]
check('2 deuteron: THREE levels |S|^2 = 2 (30 linked), 4 (60), 6 (10 in one slot): the structure has second states', d['levels'] == {2: 30, 4: 60, 6: 10}, d['levels'])
say('   triton levels:', t['levels'], '| helium-4 levels:', h4['levels'])
k4 = [k for k, s in enumerate(h4['sets']) if frozenset(s) in FOURS]
cf_out = C(h4['perstate'][k] for k in k4)
say('   the 30 closed fours: |S|^2 = %s, links 0, exchange 0; steps out of a closed four {D|S|^2: movers}: %s' % (sorted({int(h4['S2'][k]) for k in k4}), dict(cf_out)))
lowest4 = min(h4['levels']);
say('   helium-4: lowest |S|^2 = %d with %d states, highest %d with %d; states at the closed four\'s value 8: %d (30 closed)' % (lowest4, h4['levels'][lowest4], max(h4['levels']), h4['levels'][max(h4['levels'])], h4['levels'][8]))
# which simple rule singles out the closed four among the 2025 fours
rules = {'least |S|^2': lambda k: h4['S2'][k], 'most |S|^2': lambda k: -h4['S2'][k], 'most links': lambda k: -h4['LK'][k], 'fewest exchange pairs': lambda k: h4['EX'][k],
         'fewest links + exchange pairs (no product +-1)': lambda k: h4['LK'][k] + h4['EX'][k]}
for nm, fn in rules.items():
    vals = [int(fn(k)) for k in range(len(h4['sets']))]; mn = min(vals); win = [k for k, v in enumerate(vals) if v == mn]
    say('     rule %-48s picks %4d fours, closed among them: %d' % (nm, len(win), sum(1 for k in win if k in set(k4))))
    RES['rule_' + nm] = dict(picked=len(win), closed=sum(1 for k in win if k in set(k4)))
ortho = [k for k in range(len(h4['sets'])) if h4['LK'][k] == 0 and h4['EX'][k] == 0]
check('2 the closed fours are exactly the fours with no link and no exchange pair (all products 0): 30; and the 24 mover steps out of each are the same list: 8 lower |S|^2 by 2 (to 6), 16 raise it by 2 (to 10), none keeps it', set(ortho) == set(k4) and len(cf_out) == 1, dict(cf_out))
RES['closed_four_steps'] = {str(k): v for k, v in cf_out.items()}
# local minima / maxima of |S|^2 in the mover graph, A <= 4
for key in ((1, 1), (1, 2), (2, 2)):
    r = LEVELS[key]
    lmin = C(int(r['S2'][k]) for k in range(len(r['sets'])) if all(dd >= 0 for dd, _ in r['perstate'][k]))
    lmax = C(int(r['S2'][k]) for k in range(len(r['sets'])) if all(dd <= 0 for dd, _ in r['perstate'][k]))
    smin = C(int(r['S2'][k]) for k in range(len(r['sets'])) if all(dd > 0 for dd, _ in r['perstate'][k]))
    say('   %s: states no mover lowers {|S|^2: n} %s (strictly raised by every mover: %s) | no mover raises: %s' % (NAMES[key], dict(sorted(lmin.items())), dict(sorted(smin.items())), dict(sorted(lmax.items()))))
    RES['local_%d_%d' % key] = dict(no_lower=dict(lmin), strict=dict(smin), no_raise=dict(lmax))
say('   number of distinct levels |S|^2 by nucleus:', {NAMES.get(k, str(k)): len(v['levels']) for k, v in LEVELS.items() if sum(k) >= 2})
RES['n_levels'] = {str(k): len(v['levels']) for k, v in LEVELS.items()}

# ---------------------------------------------------------------- 3. the place algebra, spin and parity
say('\n== 3. the place algebra sl(5) of the movers; spin and parity')
wt = {i: tuple(int(G[NUC[i], h]) for h in H5) for i in range(20)}          # weight of a nucleon root on the five places: (1,1,1,0,0)-type
check('3 a nucleon root has products (1,1,1,0,0) with the five places: the ten slots are the weights of Lambda^3(5) (= dual of Lambda^2(5)) of the movers\' sl(5), the same for both kinds',
      all(sorted(w) == [0, 0, 1, 1, 1] for w in wt.values()) and len({wt[i] for i in range(10)}) == 10 and {wt[i] for i in range(10)} == {wt[i] for i in range(10, 20)})
RHO = (4, 3, 2, 1, 0)
PERMS = []
for perm in itertools.permutations(range(5)):
    sgn = 1
    for i in range(5):
        for j in range(i + 1, 5):
            if perm[i] > perm[j]: sgn = -sgn
    PERMS.append((tuple(RHO[perm[i]] for i in range(5)), sgn))
def gl_dim(lam):
    num = 1; den = 1
    for i in range(5):
        for j in range(i + 1, 5):
            num *= (lam[i] - lam[j] + j - i); den *= (j - i)
    return num // den
def decompose(Z, Nn):
    char = C()
    for pp in itertools.combinations(range(10), Z):
        wp = np.sum([wt[i] for i in pp], axis=0) if Z else np.zeros(5, dtype=np.int64)
        for nn in itertools.combinations(range(10, 20), Nn):
            wn = np.sum([wt[i] for i in nn], axis=0) if Nn else np.zeros(5, dtype=np.int64)
            char[tuple(int(x) for x in wp + wn)] += 1
    out = C()
    for w, m in char.items():
        for sr, sg in PERMS:
            e = tuple(w[i] + sr[i] for i in range(5))
            if all(e[i] > e[i + 1] for i in range(4)):
                out[tuple(e[i] - RHO[i] for i in range(5))] += sg * m
    out = {k: v for k, v in out.items() if v}
    assert all(v > 0 for v in out.values()) and sum(gl_dim(k) * v for k, v in out.items()) == comb(10, Z) * comb(10, Nn)
    return out, char
say('   states of Z proton and N neutron roots as sets = the weights of Lambda^Z(10) x Lambda^N(10); irreducible parts of sl(5) {dimension: how many}; singlets')
singlets = {}
for A in range(1, 9):
    for Z in range(0, A + 1):
        Nn = A - Z
        if Z > Nn: continue
        dec, char = decompose(Z, Nn)
        dims = C();
        for lam, v in dec.items(): dims[gl_dim(lam)] += v
        ns = sum(v for lam, v in dec.items() if len(set(lam)) == 1)
        singlets[(Z, Nn)] = ns
        if A <= 4 or ns: say('   (%d,%d) %-5s: %s | singlets %d' % (Z, Nn, NAMES.get((Z, Nn), ''), dict(sorted(dims.items())), ns))
        RES['sl5_%d_%d' % (Z, Nn)] = dict(dims=dict(dims), singlets=ns)
        # principal so(3): 5 = spin 2, m = (2,1,0,-1,-2); and the sl(2) of one pair of places (1/2,-1/2,0,0,0)
        for nm, hvec in (('principal (5 = spin 2)', (2, 1, 0, -1, -2)), ('one pair of places (5 = 1/2 + 0 + 0 + 0)', (Fr(1, 2), Fr(-1, 2), 0, 0, 0)), ('5 = spin 1 + 0 + 0', (1, 0, -1, 0, 0)), ('5 = 1/2 + 1/2 + 0', (Fr(1, 2), Fr(-1, 2), Fr(1, 2), Fr(-1, 2), 0))):
            mm = C()
            for w, v in char.items(): mm[sum(Fr(a) * b for a, b in zip(hvec, w))] += v
            Jc = {}
            for m in sorted(mm, reverse=True):
                if m < 0: break
                n = mm[m] - mm.get(m + 1, 0)
                if n: Jc[fs(m)] = n
            if A <= 4: say('         J content under %-42s %s' % (nm + ':', Jc))
            RES['J_%d_%d_%s' % (Z, Nn, nm)] = Jc
check('3 NO singlet of the place algebra in any Lambda^Z(10) x Lambda^N(10) with A <= 8 (a singlet needs 5 | A; at A = 5 there is none either): no cluster is a scalar of the movers',
      all(ns == 0 for ns in singlets.values()), {str(k): v for k, v in singlets.items() if v})

# the layers of the series on eight places, decomposed under the principal so(3) of the older places
say('\n   layers of the series n(n^2+5)/3 on the eight places (eight 0; pixel 0 = origin, places 1..8), by the number of places in the name;')
say('   m = <root, rho>, rho = half the sum of the movers p_i - p_j (i < j < n) among the OLDER places: the principal so(3) of their sl(n-1)')
E8p = eights[0]; pix = [np.zeros(8, dtype=np.int64)] + [R[h] for h in E8p]; s3 = sum(pix) // 3
assert (3 * s3 == sum(pix)).all()
def spins(ms):
    mm = C(ms); out = {}
    for m in sorted(mm, reverse=True):
        if m < 0: break
        n = mm[m] - mm.get(m + 1, 0); assert n >= 0
        if n: out[fs(m)] = n
    return out
TEXT = {1: ['1s1/2'], 2: ['1p3/2'], 3: ['1p1/2', '1d5/2'], 4: ['2s1/2', '1d3/2', '1f7/2'], 5: ['2p3/2', '1f5/2', '2p1/2', '1g9/2'],
        6: ['1g7/2', '2d5/2', '2d3/2', '3s1/2', '1h11/2'], 7: ['1h9/2', '2f7/2', '2f5/2', '3p3/2', '3p1/2', '1i13/2'],
        8: ['2g9/2', '1i11/2', '3d5/2', '4s1/2', '2g7/2', '3d3/2', '1j15/2']}        # FROM MEMORY (Mayer and Jensen's order), a GUIDE
LL = 'spdfghij'
def tj(s): return Fr(int(s[2:].split('/')[0]), 2)
def tl(s): return LL.index(s[1])
layer_ok = True; LAYERS = {}
for n in range(1, 9):
    one = [idx(pix[n]), idx(-pix[n])]
    two = [sg * (pix[0] + pix[i] + pix[n] - s3) for i in range(1, n) for sg in (1, -1)]
    three = [sg * (pix[i] + pix[j] + pix[n] - s3) for i in range(1, n) for j in range(i + 1, n) for sg in (1, -1)]
    two = [idx(v) for v in two]; three = [idx(v) for v in three]
    assert all(r >= 0 for r in one + two + three) and len(set(one + two + three)) == 2 + 2 * (n - 1) + 2 * comb(n - 1, 2)
    rho2 = sum((pix[i] - pix[j] for i in range(1, n) for j in range(i + 1, n)), np.zeros(8, dtype=np.int64))   # 2 rho
    m = lambda r: Fr(ip(R[r], rho2), 2)
    sp1, sp2, sp3 = spins([m(r) for r in one]), spins([m(r) for r in two]), spins([m(r) for r in three])
    # prediction: one: J = 0 twice; two: J = (n-2)/2 twice; three: J = n-3, n-5, .. twice
    e2 = {fs(Fr(n - 2, 2)): 2} if n >= 2 else {}
    e3 = {fs(Fr(Jv)): 2 for Jv in range(n - 3, -1, -2)}
    ok = sp1 == {'0': 2} and sp2 == e2 and sp3 == e3
    layer_ok = layer_ok and ok
    # tensor the triple part (ONE copy) with a spin 1/2: j multiset; and the textbook's normal-parity levels of the shell
    jn = sorted([Fr(Jv) + Fr(1, 2) for Jv in range(n - 3, -1, -2)] + [Fr(Jv) - Fr(1, 2) for Jv in range(n - 3, 0, -2)], reverse=True)
    tb = TEXT[n]; par = [(-1) ** tl(s) for s in tb]
    intr = [s for s in tb if tj(s) == Fr(2 * n - 1, 2)]; norm = [s for s in tb if s not in intr]
    match = sorted((tj(s) for s in norm), reverse=True) == jn and len(intr) == 1
    pn = {(-1) ** tl(s) for s in norm}; pi_ = {(-1) ** tl(s) for s in intr}
    LAYERS[n] = dict(size=len(one + two + three), one=sp1, two=sp2, three=sp3, j_normal=[fs(x) for x in jn], textbook=tb, match=match,
                     parity_normal=sorted(pn), parity_intruder=sorted(pi_))
    # candidate signs on the layer's roots
    grade = lambda r: sum(int(G[r, h]) for h in E8p) // 3
    sg = {}
    for nm, fn in (('grade mod 2', lambda r: grade(r) % 2), ('day sum f mod 2', lambda r: int(F[r]) % 2), ('S_e mod 2', lambda r: EO(r)[0] % 2)):
        sg[nm] = (sorted({fn(r) for r in one + two}), sorted({fn(r) for r in three}))
    LAYERS[n]['signs'] = {k: str(v) for k, v in sg.items()}
    say('   n=%d layer %2d = 2 + %2d + %2d | J: one place %s, two %s, three %s | three x spin 1/2 -> j = %s | textbook (memory) %s | normal part matches: %s; 2n = %d = 2j+1 of %s'
        % (n, len(one + two + three), len(two), len(three), sp1, sp2, sp3, [fs(x) for x in jn], tb, match, 2 * n, intr))
    say('          parity (textbook l): normal %s, intruder %s | candidate signs (on one- and two-place names ; on three-place names): %s' % (sorted(pn), sorted(pi_), sg))
RES['layers'] = LAYERS
check('3 STRUCTURE: under the principal so(3) of the older places, layer n of the series is 2 x [J = 0] + 2 x [J = (n-2)/2] + 2 x [J = n-3, n-5, ..]: integer J on the triples, never one multiplet of 2n', layer_ok)
check('3 GUIDE (textbook order from memory): for n = 1..8 the triples\' J = n-3, n-5, .. tensored with ONE spin 1/2 give exactly the j of the shell\'s normal-parity levels, and 2n = 2j + 1 of its one intruder',
      all(LAYERS[n]['match'] for n in range(1, 9)))
check('3 parity by the textbook: normal part (-1)^n, intruder (-1)^(n-1), for n = 1..8', all(LAYERS[n]['parity_intruder'] == [(-1) ** (n - 1)] and (LAYERS[n]['parity_normal'] in ([(-1) ** n], [])) for n in range(1, 9)))

# measured ground-state spins and parities
say('\n   measured (registry/data/iaea_ground_states.csv, column jp):')
rows = []
for r in csv.DictReader(open(os.path.join(ROOT, 'registry', 'data', 'iaea_ground_states.csv'))):
    try: Z, Nn = int(r['z']), int(r['n'])
    except ValueError: continue
    rows.append((Z, Nn, r['symbol'], r['jp'].strip()))
ee = [(Z, Nn, s, jp) for Z, Nn, s, jp in rows if Z % 2 == 0 and Nn % 2 == 0 and Z > 0 and Nn > 0]
ee_given = [x for x in ee if x[3]]; ee_0 = [x for x in ee_given if x[3] == '0+']; ee_other = [x for x in ee_given if x[3] != '0+']
say('   even-even nuclei: %d in the file, %d with jp given, %d of them 0+; others: %s' % (len(ee), len(ee_given), len(ee_0), [(s, Z + Nn, jp) for Z, Nn, s, jp in ee_other][:12]))
RES['even_even'] = dict(total=len(ee), given=len(ee_given), zero_plus=len(ee_0), others=[(s, Z + Nn, jp) for Z, Nn, s, jp in ee_other])
check('3 GUIDE: every even-even nucleus with jp given in the file is 0+ (one of them tentative, written (0+))', all(x[3].strip('()') == '0+' for x in ee_given), '%d firm of %d given' % (len(ee_0), len(ee_given)))
series = [0] + [n * (n * n + 5) // 3 for n in range(1, 9)]
def allowed(k):          # the k-th nucleon of a kind: layer n; normal part first, then the intruder (the order is the textbook's, NOT the structure's)
    n = next(i for i in range(1, 9) if k <= series[i])
    if k <= series[n - 1] + 2 * comb(n - 1, 2):
        return n, 'normal', {(Fr(2 * q + 1, 2), (-1) ** n) for q in range(0, n - 2)}
    return n, 'intruder', {(Fr(2 * n - 1, 2), (-1) ** (n - 1))}
MAG = [2, 8, 20, 28, 50, 82, 126]
def parse(jp):
    firm = not any(ch in jp for ch in '()#[],') and jp[-1:] in '+-'
    s = jp.replace('(', '').replace(')', '').replace('#', '').split(',')[0].strip()
    if not s or s[-1] not in '+-': return None
    try: j = Fr(s[:-1])
    except Exception: return None
    return j, (1 if s[-1] == '+' else -1), firm
hits = C(); tab = []
for Z, Nn, s, jp in rows:
    for odd, other, which in ((Z, Nn, 'Z'), (Nn, Z, 'N')):
        if other in MAG and odd % 2 == 1 and (odd - 1 in MAG or odd + 1 in MAG) and jp:
            k = odd if odd - 1 in MAG else odd + 1            # particle: the (c+1)-th; hole: the c-th
            n, part, al = allowed(k); pr = parse(jp)
            if pr is None: continue
            ok = (pr[0], pr[1]) in al
            key = ('one allowed' if len(al) == 1 else 'several allowed', 'firm' if pr[2] else 'tentative')
            hits[key + (ok,)] += 1
            tab.append((s, Z + Nn, which, 'particle' if odd - 1 in MAG else 'hole', n, part, jp, sorted((fs(a), '+' if b > 0 else '-') for a, b in al), ok))
for row in tab: say('     %-2s-%-3d odd %s %-8s layer %d %-8s measured %-8s allowed %s %s' % (row[:8] + (('hit' if row[8] else 'MISS'),)))
say('   doubly closed +-1 (measured closures 2, 8, 20, 28, 50, 82, 126): (set size, assignment, hit): count', dict(hits))
RES['odd_A'] = dict(hits={str(k): v for k, v in hits.items()}, table=[list(map(str, r)) for r in tab])

# ---------------------------------------------------------------- 4. the mover's day and the place algebra's adjoint
say('\n== 4. selection: the mover\'s day')
ok_bits = all((BITS[m] == BITS[H5[MOVPAIR[m][1]]] - BITS[H5[MOVPAIR[m][0]]]).all() for m in MOV)
tick_of_place = [sorted({t % 5 for t in range(30) if BITS[h][t] != 0}) for h in H5]
say('   ticks (mod 5) on which each place has its bit:', tick_of_place)
check('4 a mover h_i - h_j has the day g(h_i) - g(h_j): -1 on the ticks of place i, +1 on those of place j (each every fifth tick), empty on the other 18; day sum 0, sum g^2 = 12',
      ok_bits and all(len(x) == 1 for x in tick_of_place) and len({x[0] for x in tick_of_place}) == 5 and all(int((BITS[m] ** 2).sum()) == 12 and int(BITS[m].sum()) == 0 for m in MOV))
orbs = {}
for m in MOV:
    j, i = MOVPAIR[m]; orbs.setdefault((i - j) % 5, []).append(m)
check('4 the tick carries movers to movers in four rings of five, by the ring step i - j = 1, 2, 3, 4 of the two places', all(len(v) == 5 and set(orbit(v[0])) == set(v) for v in orbs.values()))
lagtab = {}
for st, v in sorted(orbs.items()):
    m = v[0]; tt = (tick_of_place[MOVPAIR[m][1]][0] - tick_of_place[MOVPAIR[m][0]][0]) % 5
    lagtab[st] = tt
say('   ring step of a mover -> ticks between its -1 and its +1 (mod 5):', lagtab)
RES['mover_lag'] = lagtab
adj = spins([Fr(MOVPAIR[m][0] - MOVPAIR[m][1]) for m in MOV] + [Fr(0)] * 4)       # heights in the linear order of the ring's listing; principal so(3)
say('   adjoint of sl(5) (20 movers + 4 Cartan) under the principal so(3): J content', adj)
check('4 the adjoint of the place algebra is J = 1 + 2 + 3 + 4 under its principal so(3) (3 + 5 + 7 + 9 = 24): a mover is not one multipole', adj == {'4': 1, '3': 1, '2': 1, '1': 1})
# frames: a cluster's frame does not change under a mover iff the mover's frame is zero
fz = all(FR4[m] == (0, 0, 0, 0) for m in MOV)
say('   frame of a mover at E12 zero for all 20:', fz, '| distinct frames:', {str(k): v for k, v in mov_frames.items()})
RES['mover_frame_zero'] = fz
# days moved and period: steady part and period-2 part of a mover
check('4 a mover has no steady part and no period-2 part: sum_t g = 0 and sum_t (-1)^t g = 0; so emitting one changes neither the cluster\'s frames a day nor its odd-even count',
      all(int(BITS[m].sum()) == 0 and int(sum((-1) ** t * BITS[m][t] for t in range(30))) == 0 for m in MOV))

say('\nchecks: %d, failing: %d %s' % (len(RES and [k for k, v in RES.items() if isinstance(v, dict) and 'ok' in v]), len(FAILS), FAILS))
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
