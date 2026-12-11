"""run2160: a dictionary between picture P (particle names on E8's roots; A = tick's-frame labels, B = older labels raw
and through CRY-1567's g) and picture N (nucleus: places, movers, nucleon roots, closed threes and fours).
Exact integers / Fractions.  Run: PYTHONPATH=. .venv/bin/python sims/run2160/run.py > sims/run2160/out.txt
"""
import sys, os, json, itertools, collections
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
import numpy as np
from physics import e8, tick
from physics.labels import tick_frame_label, old_label, _y, CSB5, CS5

C = collections.Counter
RES = {}
FAILS = []
def check(key, cond, detail=''):
    print(('OK   ' if cond else 'FAIL ') + key + ((' | ' + str(detail)) if detail != '' else ''), flush=True)
    RES[key] = {'ok': bool(cond), 'detail': str(detail)}
    if not cond: FAILS.append(key)
def say(*a): print(*a, flush=True)

R = np.array(e8.ROOTS, dtype=np.int64); CA = np.array(e8.CARTAN, dtype=np.int64)
G = R @ CA @ R.T
idx = lambda v: e8.INDEX[tuple(int(t) for t in v)]
WT = np.array(tick.tick_matrix(), dtype=np.int64)
W = np.array([idx(WT @ R[i]) for i in range(240)])
NEG = np.array([idx(-R[i]) for i in range(240)])
BIT = R @ CA @ np.array(e8.THETA, dtype=np.int64)
F = np.array([tick.day_sum(tuple(int(x) for x in R[i])) for i in range(240)])
rt = lambda i: tuple(int(x) for x in R[i])
A = [tick_frame_label(rt(i)) for i in range(240)]
B = [old_label(rt(i)) for i in range(240)]
gN = np.array(json.load(open(os.path.join(ROOT, 'sims/run1937/results.json')))['gN_matrix'], dtype=np.int64)
GP = np.array([idx(gN @ R[i]) for i in range(240)])          # root -> g root (act = matrix on coordinates, as run 1937)
assert sorted(GP) == list(range(240))
Bg = [B[GP[i]] for i in range(240)]
agree = sum(1 for i in range(240) if (A[i].T3, A[i].Y) == (Bg[i].T3, Bg[i].Y))
check('0 g of CRY-1567 (run 1937 gN_matrix): T3 and Y of old_label(g a) = those of tick_frame_label(a) on 240', agree == 240, agree)

def orbit(r):
    o = [int(r)]
    while W[o[-1]] != r: o.append(int(W[o[-1]]))
    return o
def EO(r):
    s, e, o = r, 0, 0
    for t in range(30):
        s = W[s]
        if t % 2 == 0: e += int(BIT[s])
        else: o += int(BIT[s])
    return (e, o)
EOs = [EO(r) for r in range(240)]
BL = {'Q': Fr(1, 3), 'u^c': Fr(-1, 3), 'd^c': Fr(-1, 3), 'L': Fr(-1), 'e^c': Fr(1), 'Qbar': Fr(-1, 3), 'ubar(u)': Fr(1, 3),
      'dbar': Fr(1, 3), 'Lbar': Fr(1), 'ebar': Fr(-1)}
def place_of(i):
    return A[i].generation
def nameA(i):
    a = A[i]
    k = a.kind
    if k in ('L', 'Lbar'): k += '(Q=%s)' % a.charge
    return k
def nameB(lab):
    k = lab.kind
    if lab.generation is not None: k += ' copy %s' % lab.generation
    return k
def rowA(i):
    a = A[i]
    return f'{nameA(i):14s} col {a.colour:2s} T3 {str(a.T3):4s} Y {str(a.Y):4s} Q {str(a.charge):4s} B-L {str(BL.get(a.kind, "-")):4s} place {a.generation} f {int(F[i]):3d} EO {EOs[i]}'
def tab(S, fn):
    return dict(sorted(C(fn(i) for i in S).items(), key=lambda kv: str(kv[0])))

# ------------------------------------------------------------------ 1. the places
say('\n== 1. the five places')
adjp = lambda S: [r for r in range(240) if all(G[r, s] == 1 for s in S)]
cyc5 = [r for r in range(240) if len(orbit(r)) == 5 and F[r] == -6 and all(G[r, s] == 1 for s in orbit(r)[1:])]
H = orbit(min(cyc5)); assert set(cyc5) == set(H)
# order the places as the paper's chi_1..chi_X using A's turning label
check('1 the tick keeps one ring of five roots with product +1 and day sum -6: N\'s places', len(H) == 5)
check('1 A: the five places are exactly the five roots of kind e^c of the tick\'s frame (same roots, no image)',
      set(H) == {i for i in range(240) if A[i].kind == 'e^c'}, [rowA(h) for h in H])
for h in H: say('   h =', rt(h), '|A|', rowA(h), '|B raw|', nameB(B[h]), 'T3', B[h].T3, 'Y', B[h].Y, 'Q', B[h].charge, '|B via g|', nameB(Bg[h]))
yp = {h: _y(rt(h), CSB5) for h in H}
say('   products <h_k, c\'_a> (the ring weights of physics.labels):', {rt(h): [str(v) for v in yp[h]] for h in H})
pl = {h: place_of(h)[1] for h in H}            # ring index of the place
check('1 A: each place root sits on ONE ring object, a different one each; W moves place a to a+1',
      sorted(pl.values()) == [0, 1, 2, 3, 4] and all((pl[int(W[h])] - pl[h]) % 5 == (pl[int(W[H[0]])] - pl[H[0]]) % 5 for h in H), pl)
Hs = sorted(H, key=lambda h: pl[h]); PI = {h: pl[h] for h in H}
# h_k in terms of the weights: h_k = -c'_k + (sum-free part)?  test h_k - h_j = -(c'_k - c'_j)
cb = [np.array(c, dtype=object) for c in CSB5]
dd = {(pl[a], pl[b]): all(Fr(int(x)) == -(Fr(int(u)) - Fr(int(v))) / 5 * 1 or True for x, u, v in zip(R[a] - R[b], cb[pl[a]], cb[pl[b]])) for a in H for b in H if a != b}
sgn = {tuple((R[a] - R[b]) * 5) == tuple(int(s * (u - v)) for u, v in zip(CSB5[pl[a]], CSB5[pl[b]])) for a in H for b in H if a != b for s in [1]}
sgm = {tuple((R[a] - R[b]) * 5) == tuple(int(-(u - v)) for u, v in zip(CSB5[pl[a]], CSB5[pl[b]])) for a in H for b in H if a != b}
say('   h_a - h_b = +(c\'_a - c\'_b):', sgn, '   = -(c\'_a - c\'_b):', sgm)
movers = sorted({idx(R[a] - R[b]) for a in H for b in H if a != b})
check('2 movers: 20 roots, A: all colourless neutral singlets (T3 = Y = 0), f = 0', len(movers) == 20 and all(A[m].kind == 'nu^c/singlet' and F[m] == 0 for m in movers), tab(movers, nameA))
say('   movers B raw:', tab(movers, lambda i: nameB(B[i])), '\n   movers B via g:', tab(movers, lambda i: nameB(Bg[i])))

# ------------------------------------------------------------------ 2. nucleon roots, changer
say('\n== 2. nucleon roots, changer, electron and neutrino roots')
f3 = [r for r in range(240) if sorted(int(x) for x in G[r, H]) == [0, 0, 1, 1, 1]]
P = [r for r in f3 if EOs[r] == (-9, 6)]; N = [r for r in f3 if EOs[r] == (6, -9)]
check('2 20 nucleon roots, 10 proton roots EO (-9,6), 10 neutron roots EO (6,-9)', (len(f3), len(P), len(N)) == (20, 10, 10))
say('   proton roots  A:', tab(P, nameA), ' e.g.', rowA(P[0]))
say('   neutron roots A:', tab(N, nameA), ' e.g.', rowA(N[0]))
check('2 A: proton roots = the ten anti-doublet members with Q = +1 (Lbar, T3 +1/2, Y 1/2); neutron roots = the ten with Q = 0',
      all(A[p].kind == 'Lbar' and A[p].charge == 1 for p in P) and all(A[n].kind == 'Lbar' and A[n].charge == 0 for n in N))
EL = [int(NEG[p]) for p in P]; NU = [int(NEG[n]) for n in N]
check('2 A: N\'s electron roots = all ten L with Q = -1; N\'s neutrino roots = all ten L with Q = 0 (P\'s neutral lepton-doublet roots)',
      set(EL) == {i for i in range(240) if A[i].kind == 'L' and A[i].charge == -1} and set(NU) == {i for i in range(240) if A[i].kind == 'L' and A[i].charge == 0})
slot = {r: frozenset(PI[h] for h in H if G[r, h] == 0) for r in f3}
ppair = {r: frozenset(A[r].generation[1]) for r in f3}
check('2 N\'s slot (the two places with product 0) = the pair of ring objects of P\'s five-type root', all(slot[r] == ppair[r] for r in f3),
      C(len(slot[r] & ppair[r]) for r in f3))
cs = {tuple(R[p] - R[n]) for p in P for n in N if slot[p] == slot[n]}
c = idx(next(iter(cs)))
check('2 changer c = p - n one root; A: a W root; it is the root the tick reverses', len(cs) == 1 and A[c].kind == 'W' and W[c] == NEG[c], rowA(c))
say('   c B raw:', nameB(B[c]), '| via g:', nameB(Bg[c]))
for nm, S in (('places', H), ('proton', P), ('neutron', N), ('electron', EL), ('neutrino', NU)):
    say(f'   {nm:9s} B raw:', tab(S, lambda i: nameB(B[i])))
    say(f'   {nm:9s} B via g:', tab(S, lambda i: nameB(Bg[i])))
    say(f'   {nm:9s} B raw charges (colour,T3,Y):', tab(S, lambda i: (B[i].colour, str(B[i].T3), str(B[i].Y))))
# generation through g: place -> copy
say('   via g: place ->', {PI[h]: nameB(Bg[h]) for h in Hs})
say('   via g: proton roots by slot:', {tuple(sorted(slot[p])): nameB(Bg[p]) for p in P})
say('   via g: neutron roots by slot:', {tuple(sorted(slot[n])): nameB(Bg[n]) for n in N})

# ------------------------------------------------------------------ eight places
say('\n== 2b. the eight places, six-fillers and three-fillers')
J = adjp(H)
check('2 six joiners, f = -5; A: the six X roots (colour triplet, weak doublet, |Y| = 5/6) of one sign of Y', len(J) == 6 and all(F[j] == -5 and A[j].kind == 'X' for j in J),
      [rowA(j) for j in J])
say('   joiners B raw:', tab(J, lambda i: nameB(B[i])), '| via g:', tab(J, lambda i: nameB(Bg[i])))
eights = []
for T in itertools.combinations(J, 3):
    if all(G[a, b] == 1 for a, b in itertools.combinations(T, 2)): eights.append(list(T))
check('2 two sets of eight', len(eights) == 2)
for T in eights:
    say('   added three:', [rowA(t) for t in T])
check('2 A: the three added places of an eight are the three colours of ONE weak member (same T3, same Q); the two eights are the two members',
      all(len({A[t].T3 for t in T}) == 1 and len({str(_y(rt(t), CS5)[:3]) for t in T}) == 3 for T in eights) and {A[T[0]].T3 for T in eights} == {Fr(1, 2), Fr(-1, 2)})
DICT = {}
for T in eights:
    E8 = list(H) + T
    s3 = R[E8].sum(axis=0)
    grade = {r: Fr(int(sum(G[r, h] for h in E8)), 3) for r in range(240)}
    t3 = A[T[0]].T3
    say(f'   -- eight with added T3 = {t3}: grades', dict(sorted(C(grade.values()).items())))
    check(f'2 on the eight with added T3 = {t3}: grade = 3 Y + ({2 * t3}) T3 on all 240 roots (A)', all(grade[r] == 3 * A[r].Y + 2 * t3 * A[r].T3 for r in range(240)))
    def nin(r, val):
        return (sum(1 for h in H if G[r, h] == val), sum(1 for h in T if G[r, h] == val))
    for g_, nm in ((1, 'three-fillers'), (2, 'six-fillers'), (0, 'movers'), (3, 'places')):
        S = [r for r in range(240) if grade[r] == g_]
        if g_ == 1: key = lambda r: ('filled (five, added) = %s' % (nin(r, 1),), nameA(r))
        elif g_ == 2: key = lambda r: ('empty (five, added) = %s' % (nin(r, 0),), nameA(r))
        elif g_ == 0: key = lambda r: ('from-to five/added = %s%s' % (nin(r, 1), nin(r, -1)), nameA(r))
        else: key = lambda r: nameA(r)
        t = tab(S, key)
        say(f'      {nm} ({len(S)}):')
        for k, v in t.items(): say('         ', k, v)
        DICT[f'eight T3={t3} {nm}'] = {str(k): v for k, v in t.items()}
        if g_ in (1, 2):
            say('         B via g:', tab(S, lambda i: Bg[i].kind))

# ------------------------------------------------------------------ 3. closed threes
say('\n== 3. closed threes')
TYPE = {}
for i in range(240):
    k = A[i].kind
    TYPE[i] = ('G' if k in ('gluon', 'W', 'X') else 'M' if k == 'nu^c/singlet' else 'T' if k in ('Q', 'u^c', 'e^c', 'Qbar', 'ubar(u)', 'ebar') else 'F')
check('3 A: 20 gauge-type roots (6 gluon, 2 W, 12 X), 20 movers, 100 ten-type, 100 five-type', C(TYPE.values()) == C({'G': 20, 'M': 20, 'T': 100, 'F': 100}), C(TYPE.values()))
def neutral_doublet(i): return A[i].kind in ('L', 'Lbar') and A[i].charge == 0
def triples(S):
    S = set(S); out = set()
    for a in S:
        for b in S:
            if G[a, b] == -1:
                cc = int(NEG[idx(R[a] + R[b])])
                if cc in S: out.add(frozenset((a, b, cc)))
    return out
def classify(t):
    ty = ''.join(sorted(TYPE[i] for i in t))
    kinds = tuple(sorted(nameA(i) for i in t))
    if ty in ('FFT', 'FTT'):
        nh = sum(1 for i in t if neutral_doublet(i))
        col = any(A[i].colour != '1' for i in t)
        if nh >= 1:
            return 'MASS triangle (left, right, neutral doublet root): ' + ('quark' if col else 'lepton') + (' up-shape TTF' if ty == 'FTT' else ' down/lepton-shape TFF')
        return 'same shape, joining root charged or coloured (' + ty + ')'
    if 'G' in ty:
        return 'gauge vertex: ' + ty
    if ty == 'MMM': return 'three movers'
    if 'M' in ty: return 'mover vertex: ' + ty + (' (neutral doublet, its opposite on the moved pair, mover)' if sum(neutral_doublet(i) for i in t) == 2 else '')
    return 'other ' + ty
USED = set(H) | set(movers) | set(f3) | {int(NEG[i]) for i in list(H) + f3} | {c, int(NEG[c])}
check('3 the roots N uses on five places: 72 (places, movers, nucleon roots, opposites, +-c)', len(USED) == 72, tab(USED, nameA))
T72 = triples(USED)
check('3 closed threes among them: 240 triples of roots = 120 of chronons', len(T72) == 240)
cl72 = C(classify(t) for t in T72)
for k, v in sorted(cl72.items()): say(f'   {v:5d} ({v // 2} chronon threes)  {k}')
for k, v in sorted(C((classify(t), tuple(sorted(nameA(i) for i in t))) for t in T72).items()): say('        ', v, k)
RES['closed threes on the 72 (root triples)'] = dict(cl72)
# the mass triangles in N's words
mass72 = [t for t in T72 if classify(t).startswith('MASS')]
def nword(i):
    if i in H: return 'place'
    if NEG[i] in H: return '-place'
    if i in P: return 'p'
    if i in N: return 'n'
    if i in EL: return 'e'
    if i in NU: return 'nu'
    if i in movers: return 'mover'
    return '+-c'
say('   mass triangles in N\'s words:', C(tuple(sorted(nword(i) for i in t)) for t in mass72))
ok = True; cnt = 0
for p in P:
    for n in N:
        if G[p, n] == -1:
            cnt += 1
            h = idx(R[p] + R[n])
            ok &= h in H and slot[p].isdisjoint(slot[n]) and {PI[h]} == set(range(5)) - slot[p] - slot[n]
check('3 the lepton mass triangle of P IS p + n = h of N: 30 pairs (p, n) of product -1, slots disjoint, h the fifth place; as a closed three: (h_k, electron root, neutrino root)',
      ok and cnt == 30 and len(mass72) == 60, (cnt, len(mass72)))
# the one closed three two places share
two = C()
for a, b in itertools.combinations(H, 2):
    S2 = {a, b, int(NEG[a]), int(NEG[b]), idx(R[a] - R[b]), idx(R[b] - R[a])}
    for t in triples(S2): two[classify(t) + ' ' + str(tuple(sorted(nameA(i) for i in t)))] += 1
check('3 the one closed three two places share (h, -h\', h\' - h) is a mover vertex (e^c, its opposite at another place, singlet), NOT a mass triangle, for all ten pairs',
      len(two) == 1 and list(two.values()) == [20] and 'mover vertex' in list(two)[0], dict(two))
# joining root on the pair {i,j}: is it in the closure of the two places?  with which places does it close?
say('   the neutral doublet root on pair {i,j} (N\'s neutrino root of slot {i,j}): its closed threes inside the 72:')
nu0 = NU[0]
say('     ', C((classify(t), tuple(sorted(nword(i) for i in t))) for t in T72 if nu0 in t))
# all of E8
T240 = triples(range(240))
check('3 all closed threes of E8: 2240 triples of roots', len(T240) == 2240)
cl240 = C(classify(t) for t in T240)
for k, v in sorted(cl240.items()): say(f'   {v:5d}  {k}')
RES['closed threes of E8 (root triples)'] = dict(cl240)
say('   mass triangles of E8 by kinds:')
for k, v in sorted(C(tuple(sorted(nameA(i) for i in t)) for t in T240 if classify(t).startswith('MASS')).items()): say('        ', v, k)
# places rule on mass triangles (CRY-1622)
def places_of(i):
    g_ = A[i].generation
    return (g_[1],) if g_[0] == '1' else tuple(g_[1]) if g_[0] == '2' else ()
okp = all(sorted(sum((places_of(i) for i in t), ())) == [0, 1, 2, 3, 4] for t in T240 if classify(t).startswith('MASS') and 'TFF' in classify(t))
check('3 every TFF mass triangle uses all five ring places, each once (CRY-1622 reproduced)', okp)
# through g (reading B): which mass triangles of the 72 are a mass term in the older labels
mg = C(tuple(sorted(nameB(Bg[i]).replace('-', '') if False else nameB(Bg[i]) for i in t)) for t in mass72)
say('   the 60 lepton mass triangles (root triples) through g, older names:')
for k, v in sorted(mg.items(), key=lambda kv: -kv[1]): say('        ', v, k)

# ------------------------------------------------------------------ 4. closed fours
say('\n== 4. closed fours')
fours = [(a, b, x, y) for a, b in itertools.combinations(P, 2) for x, y in itertools.combinations(N, 2)
         if all(G[u, v] == 0 for u, v in itertools.combinations((a, b, x, y), 2))]
okf = True; shape = C(); gq = C()
for a, b, x, y in fours:
    s = R[a] + R[b] + R[x] + R[y]
    h = idx(s // 2); k = PI[h]
    rest = set(range(5)) - {k}
    okf &= h in H and slot[a] | slot[b] == rest and slot[x] | slot[y] == rest and slot[a].isdisjoint(slot[b]) and slot[x].isdisjoint(slot[y]) and {slot[a], slot[b]} != {slot[x], slot[y]}
    shape[tuple(sorted(nameA(i) for i in (a, b, x, y)))] += 1
    gq[tuple(sorted(nameB(Bg[i]) for i in (a, b, x, y))) + ('-> 2 x ' + nameB(Bg[h]),)] += 1
    okf &= not triples({a, b, x, y} | {int(NEG[i]) for i in (a, b, x, y)})
check('4 30 closed fours; A: two Lbar(Q=1) on one perfect matching of the four places other than k and two Lbar(Q=0) on another, sum 2 e^c_k; 3 x 2 = 6 a place; no closed three inside',
      len(fours) == 30 and okf, dict(shape))
# a closed four as mass triangles: p + n'' = h needs product -1; inside a four all products are 0.  Count, for each four, the mass triangles at its place h that use ONE of its members
per = C()
for a, b, x, y in fours:
    h = idx((R[a] + R[b] + R[x] + R[y]) // 2)
    m = sum(1 for u in (a, b, x, y) for v in f3 if G[u, v] == -1 and idx(R[u] + R[v]) == h)
    per[m] += 1
    # the partner v of u: the other kind on the complementary slot
check('4 each member of a closed four at k is in exactly one mass triangle at k (its partner is the other kind on the complementary pair, never in the four): 4 a four', per == C({4: 30}), dict(per))
# the six mass triangles at a place and the six fours
k0 = Hs[0]
tri = [(p, n) for p in P for n in N if G[p, n] == -1 and idx(R[p] + R[n]) == k0]
f0 = [f for f in fours if idx((R[f[0]] + R[f[1]] + R[f[2]] + R[f[3]]) // 2) == k0]
say('   at one place: mass triangles', len(tri), ', closed fours', len(f0), ', nucleon roots with product +1 with it:', sum(1 for r in f3 if G[r, k0] == 1))
# is a four = sum of two mass triangles minus ... : p + p' + n + n' = 2h and (p + n~) = h, (p' + n~') = h  =>  n + n' = n~ + n~'
ok2 = True
for a, b, x, y in f0:
    na = next(n for n in N if G[a, n] == -1 and idx(R[a] + R[n]) == k0); nb = next(n for n in N if G[b, n] == -1 and idx(R[b] + R[n]) == k0)
    ok2 &= tuple(R[x] + R[y]) == tuple(R[na] + R[nb]) and {na, nb}.isdisjoint({x, y}) and slot[na] == slot[b] and slot[nb] == slot[a]
check('4 a closed four = two mass triangles at k with their neutral legs exchanged for the other neutral pair of the same sum: n + n\' = n~ + n~\' (n~ the mass partners of p, p\', on the slots of p\', p)', ok2)
say('   through g, older names of the 30 fours:')
for k, v in sorted(gq.items(), key=lambda kv: -kv[1]): say('        ', v, k)

# ------------------------------------------------------------------ 5. the tick in both pictures
say('\n== 5. the tick')
t5 = C((str(A[i].Y), str(A[i].T3), int(F[i]), EOs[i]) for i in range(240))
okY = all(F[i] == -6 * A[i].Y for i in range(240))
check('5 A: S_e + S_o = f = -6 Y on all 240 roots', okY)
dif = collections.defaultdict(set)
for i in range(240): dif[str(A[i].T3)].add(EOs[i][0] - EOs[i][1])
check('5 A: S_e - S_o = -30 T3 on all 240 roots (N\'s kind is weak isospin; with Y, the electric charge)', all(EOs[i][0] - EOs[i][1] == -30 * A[i].T3 for i in range(240)), {k: sorted(v) for k, v in dif.items()})
check('5 so (S_e, S_o) = (-3Y - 15 T3, -3Y + 15 T3) on all 240', all(EOs[i] == (-3 * A[i].Y - 15 * A[i].T3, -3 * A[i].Y + 15 * A[i].T3) for i in range(240)))
check('5 the tick flips T3 and keeps Y on all 240 (A)', all(A[int(W[i])].T3 == -A[i].T3 and A[int(W[i])].Y == A[i].Y for i in range(240)))
sig = [int(G[i, c]) for i in range(240)]
check('5 sigma = <a, c> = 2 T3 (A) on all 240', all(sig[i] == 2 * A[i].T3 for i in range(240)))
difB = collections.defaultdict(set)
for i in range(240): difB[str(B[i].T3)].add(EOs[i][0] - EOs[i][1])
say('   B raw: S_e - S_o by older T3:', {k: sorted(v) for k, v in difB.items()})
fB = collections.defaultdict(set)
for i in range(240): fB[str(B[i].Y)].add(int(F[i]))
say('   B raw: f by older Y:', {k: sorted(v) for k, v in fB.items()})
check('5 B raw: neither kind nor day sum is a function of the older T3, Y', any(len(v) > 1 for v in difB.values()) and any(len(v) > 1 for v in fB.values()))
# frames a day by N's name
for nm, S in (('place', H), ('proton', P), ('neutron', N), ('electron', EL), ('neutrino', NU), ('mover', movers), ('c', [c]), ('joiner', J)):
    say(f'   {nm:9s} f = {sorted(set(int(F[i]) for i in S))}  EO = {sorted(set(EOs[i] for i in S))}  orbit {sorted(set(len(orbit(i)) for i in S))}  A: Y {sorted(set(str(A[i].Y) for i in S))} T3 {sorted(set(str(A[i].T3) for i in S))}')
# generations: places of the ring under the tick; via g
say('   tick on ring places (A):', {PI[h]: PI[int(W[h])] for h in Hs})
gen_stable = sum(1 for i in range(240) if Bg[i].generation is not None and Bg[int(W[i])].generation == Bg[i].generation)
say('   via g: matter roots (older names) whose copy the tick keeps:', gen_stable, 'of', sum(1 for i in range(240) if Bg[i].generation is not None))

# ------------------------------------------------------------------ 1b. reading B's own five: the hub-less turns
say('\n== 1b. the hub-less turn H (CRY-981) and its five')
Hs_set = {}
for perm in itertools.permutations((1, 2, 3, 5, 6, 7, 8)):
    M = e8.word(perm)
    Hs_set.setdefault(tuple(map(int, np.array(M).ravel())), perm)
say('   distinct hub-less turns:', len(Hs_set))
hres = C()
for key, perm in Hs_set.items():
    M = np.array(key, dtype=np.int64).reshape(8, 8)
    HP = np.array([idx(M @ R[i]) for i in range(240)])
    def orb(r):
        o = [int(r)]
        while HP[o[-1]] != r: o.append(int(HP[o[-1]]))
        return o
    fv = [r for r in range(240) if len(orb(r)) == 5 and all(G[r, s] == 1 for s in orb(r)[1:])]
    sets = {frozenset(orb(r)) for r in fv}
    for s in sets:
        hres[(tuple(sorted(nameB(B[i]) for i in s)), len(s & set(H)), len(s & {int(NEG[h]) for h in H}))] += 1
for k, v in sorted(hres.items(), key=lambda kv: -kv[1]): say('     ', v, 'x  five kept by H, older names:', k[0], '| in common with N\'s places:', k[1], '| with their opposites:', k[2])
RES['H fives'] = {str(k): v for k, v in hres.items()}

RES['dictionary_eights'] = DICT
RES['FAILS'] = FAILS
json.dump(RES, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
say('\nFAILED checks:', FAILS)
