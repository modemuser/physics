"""Run 1955: the three generations as the three pairings of four (the Hadamard basis of the four generations).
Exact (integers, Fractions, sympy). Uses src/python/physics/ and run 1937's gN; the joins and S1, S2 are copied from run 1952. Writes only here."""
import sys, os, json, itertools, math
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import numpy as np
import sympy as sp
from physics import e8, tick, labels, frame, spacetime
from physics.e8 import ROOTS, INDEX, act, inner, THETA, I8

OUT = {}; LOG = []
def say(*a):
    s = ' '.join(str(x) for x in a); print(s); LOG.append(s)
def fm(M): return [[str(x) for x in row] for row in M]

H = sp.Matrix([[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]])       # whole, x {12|34}, y {13|24}, z {14|23}
H4 = sp.Matrix([[1, 1, 1, 1], [1, -1, -1, 1], [-1, 1, -1, 1], [-1, -1, 1, 1]])      # whole, p1 {14|23}, p2 {24|13}, p3 {34|12}: place 4 positive
NAMES = ['whole', 'x{12|34}', 'y{13|24}', 'z{14|23}']
def toH(M, B=H): return (B * sp.Matrix(M) * B.T) / 4
def perm_matrix(img):                 # img[i] = image of place i (0-based): column i has a 1 in row img[i]
    P = sp.zeros(4, 4)
    for i, j in enumerate(img): P[j, i] = 1
    return P

# ================= ITEM 1 ===========================================================================
say('=== ITEM 1. basics ===')
assert H * H.T == 4 * sp.eye(4) and H4 * H4.T == 4 * sp.eye(4)
L = spacetime.null_links(12)
G = sp.Matrix(4, 4, lambda i, j: spacetime.form(12, L[i], L[j]))
say('Gram of the four null links:', fm(G.tolist()), ' = I - J:', G == sp.eye(4) - sp.ones(4, 4))
vec = [[sum(int(H[r, i]) * L[i][k] for i in range(4)) for k in range(12)] for r in range(4)]
GH = sp.Matrix(4, 4, lambda i, j: spacetime.form(12, vec[i], vec[j]))
say('Gram of (w, x, y, z) computed in E12 coordinates:', fm(GH.tolist()))
assert GH == sp.diag(-12, 4, 4, 4)
say('H (I - J) H^T/4 =', fm(toH(sp.eye(4) - sp.ones(4, 4)).tolist()), ';  H (3 I - J) H^T/4 =', fm(toH(3 * sp.eye(4) - sp.ones(4, 4)).tolist()),
    ';  H (I + J) H^T/4 =', fm(toH(sp.eye(4) + sp.ones(4, 4)).tolist()))
# how the turns act on the links: the link turn permutes the links
LT = frame.link_turn()
lperm = []
for i in range(4):
    v = tuple(int(x) for x in LT @ np.array(L[i], dtype=np.int64))
    lperm.append(L.index(v))
say('the links\' turn s_10 s_11 s_12 sends link i to link:', [x + 1 for x in lperm], ' (1-based)')
ACTS = {'turn of three (1>2>3>1, 4 fixed)': [1, 2, 0, 3], 'turn of four (1>4>3>2>1; gN: C4 images 4,1,2,3)': [3, 0, 1, 2],
        'turn of four inverse': [1, 2, 3, 0], 'double swap (12)(34)': [1, 0, 3, 2], 'double swap (13)(24)': [2, 3, 0, 1], 'double swap (14)(23)': [3, 2, 1, 0],
        'single swap (12)': [1, 0, 2, 3], 'links\' turn': lperm}
ITEM1 = {}
for name, img in ACTS.items():
    P = perm_matrix(img); R = (H * P * H.T) / 4; R3 = R[1:, 1:]
    R4 = (H4 * P * H4.T) / 4
    assert R[0, 0] == 1 and all(R[0, k] == 0 and R[k, 0] == 0 for k in (1, 2, 3))
    say(f'  {name}: on (x, y, z): {R3.tolist()}  det {R3.det()}  trace {R3.trace()}  order {next(n for n in range(1, 13) if R3 ** n == sp.eye(3))};'
        f' with place 4 positive (p1, p2, p3): {R4[1:, 1:].tolist()}')
    ITEM1[name] = dict(xyz=fm(R3.tolist()), det=str(R3.det()), trace=str(R3.trace()), p123=fm(R4[1:, 1:].tolist()))
say('  the three double swaps act on (x, y, z) by signs only (half turns about x, y, z); on the three pairings as SPLITS (a vector up to sign) they act as the identity;')
say('  so S4 acts on the three splits through S4/V = S3; on anything quadratic in (x, y, z) that is diagonal, V is invisible.')
OUT['item1'] = ITEM1

# ================= ITEM 2 ===========================================================================
say('\n=== ITEM 2. four-generation objects in the Hadamard basis ===')
OL = {r: labels.old_label(r) for r in ROOTS}
C4 = tick.turn_of_four(); P3 = tick.turn_of_three()
MATTER = [r for r in ROOTS if OL[r].generation is not None]
say('matter roots (older labels):', len(MATTER))
# (a) day sums by generation label
ta = Counter(); tb = Counter(); orderC4 = Counter(); kinds_a = defaultdict(set)
seenorb = set(); orbs = []
for r in MATTER:
    gs = tick.generations(r)
    if frozenset(gs) in seenorb: continue
    seenorb.add(frozenset(gs)); orbs.append(gs)
    glab = [OL[x].generation for x in gs]
    assert sorted(abs(g) for g in glab) == [1, 2, 3, 4] and len(set(OL[x].kind for x in gs)) == 1
    orderC4[tuple(abs(g) for g in glab)] += 1 if abs(glab[0]) == 1 else 0
    fbygen = [None] * 4
    for x in gs: fbygen[abs(OL[x].generation) - 1] = tick.day_sum(x)
    F = min(fbygen); assert sorted(fbygen) == [F, F + 1, F + 2, F + 3]
    hv = [sum(int(H[r_, i]) * fbygen[i] for i in range(4)) for r_ in range(4)]
    assert hv[0] == 4 * F + 6
    ta[tuple(hv[1:])] += 1; tb[tuple(x - F for x in fbygen)] += 1
    kinds_a[tuple(hv[1:])].add(OL[gs[0]].kind)
    fr = frame.frame(gs[0]); T = frame.own_time(fr)
    assert Fr(frame.interval(fr)) == Fr(-3 * T * T, 4) + 5
    assert sorted(abs(v) for v in hv[1:]) == [0, 2, 4]
say('orbits of the turn of four among the matter roots:', len(orbs), '; generation labels along C4^i from generation 1:', dict(orderC4))
say('(a) day sums by generation label minus F:', dict(tb))
say('    (x, y, z) components [x = f1 + f2 - f3 - f4 etc.]:', dict(ta), ' kinds per value:', {k: sorted(v) for k, v in kinds_a.items()})
say('    whole = 4F + 6 = T for all; |pairings| = {4, 2, 0} for all', len(orbs), 'orbits; interval = -12 (T/4)^2 + 4 (16 + 4 + 0)/16 = -(3/4) T^2 + 5: checked.')
OUT['item2a'] = dict(xyz={str(k): v for k, v in ta.items()}, by_gen_minus_F={str(k): v for k, v in tb.items()})
# under the turn of three: which generation label does P send to which
pg = Counter((abs(OL[r].generation), abs(OL[act(P3, r)].generation)) for r in MATTER)
cg = Counter((abs(OL[r].generation), abs(OL[act(C4, r)].generation)) for r in MATTER)
say('    turn of three on generation labels:', dict(pg)); say('    turn of four on generation labels:', dict(cg))
# (b) the frame's four fixed vectors
GR = sp.Matrix(frame.renderings_gram())
say('(b) Gram of the four fixed vectors b_i = C4^-i b:', GR.tolist())
say('    in the Hadamard basis (H G H^T/4):', toH(GR).tolist(), ' squared lengths of the vectors themselves (H G H^T):', (H * GR * H.T).diagonal().tolist())
rows = frame.gram_for_cycles()
say('    Gram first rows for the six turns of four:', [tuple(str(x) for x in r_) for r_ in rows])
avg = sp.zeros(4, 4)
for row in rows:
    row = [sp.Rational(str(x)) for x in row]
    Cc = sp.Matrix(4, 4, lambda i, j: row[(j - i) % 4]); say('      row', [str(x) for x in row], '-> Hadamard diagonal', toH(Cc).diagonal().tolist(), 'off-diagonal zero:', toH(Cc).is_diagonal())
    avg += Cc / len(rows)
say('    mean of the circulants over the six turns: Hadamard diagonal', toH(avg).diagonal().tolist(),
    ' (NB each of the six is circulant in ITS OWN cyclic order; the mean of the first rows is what CRY-1512 calls tetrahedral)')
tet = sp.Matrix(4, 4, lambda i, j: 30 if i == j else sp.Rational(70, 3))
say('    tetrahedral Gram (30 on the diagonal, 70/3 off): Hadamard diagonal', toH(tet).diagonal().tolist())
OUT['item2b'] = dict(hadamard=fm(toH(GR).tolist()), tetra=fm(toH(tet).tolist()))
# (c) the level's steps
say('(c) the level\'s steps (+1, -1, 0, 0) by position of the +1:')
for sh in range(4):
    st = [0] * 4; st[sh] = 1; st[(sh + 1) % 4] = -1
    say('    steps', st, '-> (whole, x, y, z) =', (H * sp.Matrix(st)).T.tolist()[0])
# (d) the four generations' roots as vectors
say('(d) the four roots of one kind (C4^i alpha):')
CART = e8.CARTAN
carr = {'a7': tuple(int(x) for x in I8[6]), 'a8': tuple(int(x) for x in I8[7]), '-theta': tuple(-x for x in THETA)}
say('    carriers: a7, a8, -theta; Gram:', [[inner(carr[a], carr[b]) for b in carr] for a in carr])
W = tick.tick_matrix(); WP = [np.linalg.matrix_power(W, t) for t in range(30)]
b_day = tick.day_vector()
def dots(v): return tuple(inner(tuple(int(x) for x in WP[t] @ np.array(v, dtype=np.int64)), THETA) for t in range(30))
def lab_lin(v):   # linear labels of a lattice vector (older labels): T3, Y, Q, colour pairings
    c = v; return dict(T3=str(Fr(inner(v, tuple(I8[1])), 2)), Y=str(Fr(c[4]) - Fr(5, 6) * c[3]), Q=str(Fr(c[1]) - Fr(4, 3) * c[3] + c[4]), p1=inner(v, tuple(I8[0])), p3=inner(v, tuple(I8[2])))
pv_all = Counter(); gram_ok = True; details = None; diffs = Counter()
for gs in orbs:
    bygen = [None] * 4
    for x in gs: bygen[abs(OL[x].generation) - 1] = x
    sg = 1 if OL[gs[0]].generation > 0 else -1
    Ga = sp.Matrix(4, 4, lambda i, j: inner(bygen[i], bygen[j]))
    gram_ok &= (Ga == sp.eye(4) + sp.ones(4, 4))
    hv = [tuple(sum(int(H[r_, i]) * bygen[i][k] for i in range(4)) for k in range(8)) for r_ in range(4)]
    for i in range(3):
        d = tuple(bygen[i][k] - bygen[i + 1][k] for k in range(8)); nm = [n for n, c in carr.items() if c == d or c == tuple(-x for x in d)]
        diffs[(i + 1, i + 2, sg, nm[0] if nm else 'other', (1 if nm and carr[nm[0]] == d else -1))] += 1
    pv_all[(sg, hv[1], hv[2], hv[3])] += 1
    if details is None and sg == 1: details = (gs, hv)
say('    Gram of the four is I + J for all orbits:', gram_ok, ' -> H(I + J)H^T: whole norm 20, each pairing vector norm 4, mutually perpendicular')
say('    differences of neighbouring generations (g, g+1, sign of the orbit [+ particle, - antiparticle], carrier, sign):', dict(diffs))
say('    distinct triples of pairing vectors (x, y, z) over the', len(orbs), 'orbits:', len(pv_all))
PV = {}
for (sg, x, y, z), n in sorted(pv_all.items(), reverse=True):
    say(f'    orbits of sign {sg:+d} ({n}):')
    for nm, v in (('x{12|34}', x), ('y{13|24}', y), ('z{14|23}', z)):
        # coordinates in the carriers
        A = sp.Matrix([list(carr['a7']), list(carr['a8']), list(carr['-theta'])]).T
        sol = sp.linsolve((A, sp.Matrix(v)))
        d = dots(v); nrm = inner(v, v)
        halves = [(r1, tuple(v[k] - r1[k] for k in range(8))) for r1 in ROOTS if tuple(v[k] - r1[k] for k in range(8)) in INDEX and inner(r1, tuple(v[k] - r1[k] for k in range(8))) == 0]
        say(f'      {nm} = {v}: norm {nrm}; is a root {v in INDEX}; in carriers (a7, a8, -theta) = {list(sol)[0] if sol else None}; day sum {inner(v, b_day)};'
            f' ways as a sum of two perpendicular roots {len(halves) // 2}; labels {lab_lin(v)}')
        say(f'         dots over the day: {"".join("+" if q > 0 else "-" if q < 0 else "." for q in d)} values {dict(Counter(d))}; ticks with a dot {sum(1 for q in d if q)}, sum of |dots| {sum(abs(q) for q in d)}')
        PV[f'{sg}_{nm}'] = dict(vec=list(v), norm=nrm, day_sum=inner(v, b_day), dots=list(d))
    say('      mutual products:', inner(x, y), inner(x, z), inner(y, z))
# A3 weights: e_i with <e_i, e_j> = delta_ij - 1/4; carriers e_1 - e_2 = a7 etc.; pairing vector = e_1 + e_2 - e_3 - e_4 = 2 (e_1 + e_2)
E = sp.eye(4) - sp.ones(4, 4) / 4
om2 = sp.Matrix([1, 1, 0, 0]); say('    in the weights e_i of the joint\'s A3 (Gram delta - 1/4): |e_1 + e_2|^2 =', (om2.T * E * om2)[0],
                                  '; e_1 + e_2 - e_3 - e_4 = 2 (e_1 + e_2) since the e_i add to nought: norm', (sp.Matrix([1, 1, -1, -1]).T * E * sp.Matrix([1, 1, -1, -1]))[0])
say('    so half the pairing vectors, +-(e_i + e_j), are the six weights of the second fundamental (the six, the vector of SO(6)) of A3 = D3: three perpendicular unit axes;')
say('    the roots e_i - e_j of A3 are +-axis +-axis of D3.')
OUT['item2d'] = PV

# ================= the joins and S1, S2 (copied from run 1952) =====================================
gN = np.array(json.load(open(os.path.join(ROOT, 'sims/run1937/results.json')))['gN_matrix'], dtype=np.int64)
TL = {r: labels.tick_frame_label(r) for r in ROOTS}
OLD = {r: OL[act(gN, r)] for r in ROOTS}
ORB = {r: [act(WP[t], r) for t in range(30)] for r in ROOTS}
DOTS = {r: tuple(inner(x, THETA) for x in ORB[r]) for r in ROOTS}
def meet(a, b): return tuple(inner(x, b) for x in ORB[a])
PLACE = {0: '1', 1: '2', 2: '3', 3: '4', 4: 'X'}
def places(r):
    tl = TL[r].generation
    if tl is None: return ()
    if tl[0] == '1': return (PLACE[tl[1]],)
    if tl[0] == '2': return tuple(sorted(PLACE[i] for i in tl[1]))
    if tl[0] == 'r': return (PLACE[tl[1]] + '>' + PLACE[tl[2]],)
    return (str(tl),)
def gen(r):
    g = OLD[r].generation
    return None if g is None else abs(g)
KIN = {'e': (lambda r: TL[r].kind == 'L' and TL[r].charge == -1, lambda r: TL[r].kind == 'e^c'),
       'nu': (lambda r: TL[r].kind == 'L' and TL[r].charge == 0, lambda r: TL[r].kind == 'nu^c/singlet'),
       'd': (lambda r: TL[r].kind == 'Q' and TL[r].charge == Fr(-1, 3), lambda r: TL[r].kind == 'd^c'),
       'u': (lambda r: TL[r].kind == 'Q' and TL[r].charge == Fr(2, 3), lambda r: TL[r].kind == 'u^c')}
def S_of(a, b, h):
    l, r, hh = DOTS[a], DOTS[b], DOTS[h]; M = meet(a, b)
    assert all(l[t] + r[t] + hh[t] == 0 for t in range(30)) and M[0] == -1
    S1 = sum(1 for t in range(30) if hh[t] and M[t] != 0)
    S2 = sum(hh[t] * M[t] for t in range(30))
    return S1, S2
JO = {}; MATS = {}
PAIRING = {frozenset('12'): 'x{12|34}', frozenset('34'): 'x{12|34}', frozenset('13'): 'y{13|24}', frozenset('24'): 'y{13|24}', frozenset('14'): 'z{14|23}', frozenset('23'): 'z{14|23}'}
say('\n=== ITEM 4 (first part). the joins and the pairings ===')
ITEM4 = {}
for kind, (isL, isR) in KIN.items():
    Ls = [r for r in ROOTS if isL(r)]; Rs = [r for r in ROOTS if isR(r)]
    joins = []
    for a in Ls:
        for b in Rs:
            s = tuple(-(x + y) for x, y in zip(a, b))
            if s in INDEX and TL[s].kind in ('L', 'Lbar'): joins.append((a, b, s))
    JO[kind] = joins
    v1 = defaultdict(set); v2 = defaultdict(set); resp = Counter(); where = Counter(); tab = defaultdict(list)
    for a, b, h in joins:
        j, k = gen(a), gen(b)
        if j is None or k is None: continue
        s1, s2 = S_of(a, b, h); v1[(j, k)].add(s1); v2[(j, k)].add(s2)
        hp = frozenset(places(h)); jk = frozenset((str(j), str(k)))
        on = 'pair itself' if hp == jk else 'other pair of the same pairing' if hp == frozenset('1234') - jk else 'a pair of another pairing' if hp in PAIRING else 'not on two generations'
        where[on] += 1
        resp[PAIRING.get(hp) == PAIRING.get(jk) and len(jk) == 2] += 1
        tab[PAIRING.get(jk)].append((j, k, ''.join(sorted(hp)), TL[h].kind, s1, s2))
    assert all(len(v) == 1 for v in v1.values()) and all(len(v) == 1 for v in v2.values())
    MATS[kind] = {'S1': [[(list(v1[(j, k)])[0] if (j, k) in v1 else 0) for k in (1, 2, 3, 4)] for j in (1, 2, 3, 4)],
                  'S2': [[(list(v2[(j, k)])[0] if (j, k) in v2 else 0) for k in (1, 2, 3, 4)] for j in (1, 2, 3, 4)]}
    say(f'{kind}: joins between generations {sum(where.values())}; the Higgs-type root sits on: {dict(where)}; same pairing as the pair (left, right): {dict(resp)}')
    for pg_ in ('x{12|34}', 'y{13|24}', 'z{14|23}'):
        rows_ = sorted(set(tab[pg_]))
        hs = sorted(set((r_[2], r_[3]) for r_ in rows_))
        say(f'   {pg_}: (left gen, right gen, Higgs on, Higgs kind, S1, S2): {rows_}')
        say(f'      distinct Higgs-type (pair, kind) used: {hs}; sum of S2 over the pairing\'s own entries {sum(r_[5] for r_ in rows_)}; sum of |S2| {sum(abs(r_[5]) for r_ in rows_)}; sum of S1 {sum(r_[4] for r_ in rows_)}')
        ITEM4[f'{kind}_{pg_}'] = dict(rows=rows_, S2_sum=sum(r_[5] for r_ in rows_), S2_abs=sum(abs(r_[5]) for r_ in rows_), S1_sum=sum(r_[4] for r_ in rows_))
    say('   S1 =', MATS[kind]['S1']); say('   S2 =', MATS[kind]['S2'])
# the twelve Higgs-type roots: four per pairing
H12 = [r for r in ROOTS if TL[r].kind in ('L', 'Lbar') and TL[r].charge == 0 and frozenset(places(r)) in PAIRING]
say('neutral Higgs-type roots between two generations:', len(H12), ' per pairing:', dict(Counter(PAIRING[frozenset(places(r))] for r in H12)),
    ' per pair:', dict(Counter(''.join(places(r)) for r in H12)))
used = defaultdict(set)
for kind in JO:
    for a, b, h in JO[kind]:
        if gen(a) and gen(b): used[kind].add(h)
say('distinct Higgs-type roots used per kind:', {k: len(v) for k, v in used.items()}, ' union:', len(set().union(*used.values())), ' all within the twelve:', set().union(*used.values()) <= set(H12))
OUT['item4'] = ITEM4; OUT['mats'] = MATS

# ================= ITEM 3 ===========================================================================
say('\n=== ITEM 3. the joining matrices in the pairing basis ===')
PP = perm_matrix([1, 2, 0, 3])         # the turn of three on places
C3 = sp.Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])
def koide(s):
    s = [sp.nsimplify(x) if not isinstance(x, sp.Basic) else x for x in s]
    a = sum(s) / 3
    if a == 0: return None
    Q = sum(x ** 2 for x in s) / sum(s) ** 2
    A2 = 2 * (3 * Q - 1)
    if A2 == 0: return dict(Q=Q, A=sp.Integer(0), delta=None)
    A = sp.sqrt(A2)
    c3 = 4 * sum((x / a - 1) ** 3 for x in s) / (3 * A ** 3)
    c3f = max(-1.0, min(1.0, float(sp.N(c3, 30))))
    return dict(Q=Q, A=A, cos3delta=c3, A_float=float(sp.N(A, 20)), delta=math.acos(c3f) / 3, Q_float=float(sp.N(Q, 20)))
# check the convention on the measured leptons
def pdg(node, want):
    d = json.load(open(os.path.join(ROOT, 'sims/run1926/pdg', node + '.json')))
    for p in d['summaries']['properties']:
        if p['pdgid'] == want:
            v = p['pdg_values'][0]; return v['value'] * (1000 if 'GeV' in str(v.get('unit_text') or v.get('unit') or '') else 1)
    raise KeyError(want)
MEAS = {n: pdg(node, want) for n, node, want in (('e', 'S003', 'S003M'), ('mu', 'S004', 'S004M'), ('tau', 'S035', 'S035M'), ('d', 'Q001', 'Q001M'), ('u', 'Q002', 'Q002M'),
                                                 ('s', 'Q003', 'Q003M'), ('c', 'Q004', 'Q004M'), ('b', 'Q005', 'Q005M'), ('t', 'Q007', 'Q007TP'))}
TRI = {'e': ('e', 'mu', 'tau'), 'd': ('d', 's', 'b'), 'u': ('u', 'c', 't')}
KM = {}
for kind, tr in TRI.items():
    s = [math.sqrt(MEAS[x]) for x in tr]; a = sum(s) / 3; Q = sum(x * x for x in s) / sum(s) ** 2; A = math.sqrt(2 * (3 * Q - 1))
    c3 = 4 * sum((x / a - 1) ** 3 for x in s) / (3 * A ** 3); KM[kind] = (A, math.acos(max(-1, min(1, c3))) / 3, Q)
    say(f'  GUIDE (measured, cache run 1926): {kind}: masses {[MEAS[x] for x in tr]} MeV: A = {A:.6f} (sqrt2 = 1.414214), delta = {KM[kind][1]:.6f} (2/9 = 0.222222), Q = {Q:.6f}')
x_ = sp.symbols('x')
def spectrum(B):
    B = sp.Matrix(B); n = B.shape[0]
    cpS = sp.factor((B * B.T).charpoly(x_).as_expr()); cpE = sp.factor(B.charpoly(x_).as_expr())
    Bn = np.array(B.tolist(), dtype=float)          # digits for display; the exact objects are the characteristic polynomials
    sv = sorted([float(v) for v in np.linalg.svd(Bn, compute_uv=False)], reverse=True)
    sv = [0.0 if v < 1e-12 else v for v in sv]
    ev = [complex(v) for v in np.linalg.eigvals(Bn)]
    return cpS, cpE, sv, ev
ITEM3 = {}
for kind in ('e', 'd', 'u', 'nu'):
    for d in ('S1', 'S2'):
        M = sp.Matrix(MATS[kind][d]); T = toH(M); T4 = toH(M, H4)
        B = T4[1:, 1:]; Bx = T[1:, 1:]
        blockdiag = all(T[0, k] == 0 and T[k, 0] == 0 for k in (1, 2, 3))
        circ = (C3 * B * C3.T == B); commP = (PP * M * PP.T == M)
        symP = B == B.T
        say(f'\n{kind} {d}: M = {M.tolist()}')
        say(f'   H M H^T/4 (whole, x, y, z) = {T.tolist()}')
        say(f'   diagonal {T.is_diagonal()}; block-diagonal whole | pairings {blockdiag}; whole-whole entry {T[0, 0]}; whole row -> pairings {T[0, 1:].tolist()[0] if hasattr(T[0, 1:], "tolist") else T[0, 1:]}; pairings -> whole {T[1:, 0].T.tolist()[0]}')
        say(f'   3 x 3 block on (p1 {{14|23}}, p2 {{24|13}}, p3 {{34|12}}), place 4 positive: {B.tolist()}; symmetric {symP}; circulant under the turn of three {circ}; M itself kept by the turn of three on places {commP}')
        cpS, cpE, sv, ev = spectrum(B)
        say(f'   block: det {B.det()}, trace {B.trace()}; char. polynomial {cpE}; eigenvalues {[complex(round(z.real, 6), round(z.imag, 6)) for z in ev]}')
        say(f'   block: char. polynomial of B B^T {cpS}; singular values {[round(v, 6) for v in sv]}' + (f'; ratios to the smallest {[round(v / sv[-1], 4) for v in sv]}' if sv[-1] > 1e-9 else '; smallest is zero'))
        # the circulant part (mean over the turn of three) and the rest
        Bc = (B + C3 * B * C3.T + C3 ** 2 * B * (C3 ** 2).T) / 3
        a, c1, c2 = Bc[0, 0], Bc[0, 1], Bc[0, 2]
        say(f'   circulant part of the block (mean over the turn of three): first row (a, c1, c2) = ({a}, {c1}, {c2}); its eigenvalues a + c1 w^k + c2 w^2k: k = 0: {a + c1 + c2}; k = 1, 2: {a - (c1 + c2) / 2} +- i sqrt3 ({c1 - c2})/2;'
            f' as a + 2 b cos(delta + 2 pi k/3) this needs c1 = conj(c2): real entries give delta = 0 or pi and 2b/a = {(2 * (c1 + c2) / 2 / a) if a != 0 and c1 == c2 else "not of that form (c1 != c2)" if c1 != c2 else "a = 0"}')
        say(f'   share of the block that is circulant (squared entries): {sum(v ** 2 for v in Bc) / sum(v ** 2 for v in B) if any(B) else None}')
        res = dict(T=fm(T.tolist()), block=fm(B.tolist()), blockdiag=blockdiag, circulant=bool(circ), sv=sv, eig=[[z.real, z.imag] for z in ev], charpoly_BBt=str(cpS), charpoly_B=str(cpE))
        # Koide parameters of the three singular values
        if sv[-1] >= 0 and sv[0] > 0:
            for tag, s in (('singular values as square roots of masses', sv), ('singular values as masses (roots taken)', [math.sqrt(v) for v in sv])):
                a_ = sum(s) / 3; Q = sum(v * v for v in s) / sum(s) ** 2; A2 = 2 * (3 * Q - 1)
                if A2 < 1e-18: say(f'   Koide parameters, {tag}: Q = {Q:.6f}, A = 0 (three alike), delta undefined'); res[tag] = dict(Q=Q, A=0.0, delta=None); continue
                A = math.sqrt(A2); c3 = 4 * sum((v / a_ - 1) ** 3 for v in s) / (3 * A ** 3); dl = math.acos(max(-1, min(1, c3))) / 3
                say(f'   Koide parameters, {tag}: Q = {Q:.6f} (2/3), A = {A:.6f} (sqrt2 = 1.414214), delta = {dl:.6f} (2/9 = 0.222222)')
                res[tag] = dict(Q=Q, A=A, delta=dl)
        # symmetric part: signed eigenvalues
        Bs = (B + B.T) / 2; evs = sorted(float(v) for v in np.linalg.eigvalsh(np.array(Bs.tolist(), dtype=float)))
        say(f'   symmetric part of the block: char. polynomial {sp.factor(Bs.charpoly(x_).as_expr())}; eigenvalues {[round(v, 6) for v in evs]}')
        res['sym_eig'] = evs
        # exact singular values where the polynomial factors
        fl = sp.factor_list((B * B.T).charpoly(x_).as_expr())[1]
        if all(sp.Poly(f, x_).degree() <= 2 for f, m in fl):
            ex = []
            for f, m in fl:
                for v, mm in sp.roots(sp.Poly(f, x_)).items(): ex += [str(sp.sqrt(sp.radsimp(v)))] * (m * mm)
            say('   exact singular values of the block:', ex); res['sv_exact'] = ex
        # (c) places 1, 2, 3 for comparison
        M3 = M[:3, :3]; cp3, cpe3, sv3, ev3 = spectrum(M3)
        say(f'   (c) places 1, 2, 3: {M3.tolist()}; circulant {C3 * M3 * C3.T == M3}; singular values {[round(v, 6) for v in sv3]}; eigenvalues {[complex(round(z.real, 5), round(z.imag, 5)) for z in ev3]}')
        # the full four: unchanged
        cp4, cpe4, sv4, ev4 = spectrum(M)
        say(f'   all four (any basis): singular values {[round(v, 6) for v in sv4]}')
        res.update(sv_places123=sv3, sv4=sv4)
        # overlap of the whole with the singular vectors of M
        Mn = np.array(M.tolist(), dtype=float); U, s_, Vt = np.linalg.svd(Mn)
        wv = np.ones(4) / 2
        say(f'   the whole (1,1,1,1)/2: squared overlaps with the left singular vectors {np.round((U.T @ wv) ** 2, 4).tolist()}, with the right ones {np.round((Vt @ wv) ** 2, 4).tolist()} (by falling singular value)')
        say(f'   M (1,1,1,1) = {(M * sp.ones(4, 1)).T.tolist()[0]}; (1,1,1,1) M = {(sp.ones(1, 4) * M).tolist()[0]}')
        ITEM3[f'{kind}_{d}'] = res
OUT['item3'] = ITEM3

# ================= ITEM 5 ===========================================================================
say('\n=== ITEM 5. guide comparison (measured masses: cache of run 1926; GUIDES) ===')
for kind, tr in TRI.items():
    r21, r31 = MEAS[tr[1]] / MEAS[tr[0]], MEAS[tr[2]] / MEAS[tr[0]]
    sv = sorted(ITEM3[f'{kind}_S2']['sv']); svp = sorted(ITEM3[f'{kind}_S2']['sv_places123'])
    def rat(s): return 'smallest zero' if s[0] < 1e-9 else f'1 : {s[1] / s[0]:.3f} : {s[2] / s[0]:.3f} (squared 1 : {(s[1] / s[0]) ** 2:.3f} : {(s[2] / s[0]) ** 2:.3f})'
    say(f'{kind}: measured 1 : {r21:.2f} : {r31:.1f}; square roots 1 : {math.sqrt(r21):.2f} : {math.sqrt(r31):.2f}')
    say(f'   pairings, S2: {rat(sv)};  places 1, 2, 3, S2: {rat(svp)};  pairings, S1: 1 : 1 : 1; the whole under S1: 3 times, opposite sign')
    k1 = ITEM3[f'{kind}_S2'].get('singular values as square roots of masses'); k2 = ITEM3[f'{kind}_S2'].get('singular values as masses (roots taken)')
    say(f'   Koide (A, delta): measured ({KM[kind][0]:.4f}, {KM[kind][1]:.4f}); pairings as roots ({k1["A"]:.4f}, {k1["delta"] if k1["delta"] is None else round(k1["delta"], 4)}); pairings as masses ({k2["A"]:.4f}, {k2["delta"] if k2["delta"] is None else round(k2["delta"], 4)})')

# ================= ITEM 6 ===========================================================================
say('\n=== ITEM 6. the Z on the four neutrinos ===')
s2w = Fr(3, 8)
zc = defaultdict(set)
for r in ROOTS:
    if TL[r].kind == 'L' and gen(r):
        zc[(('nu' if TL[r].charge == 0 else 'e'), gen(r))].add(TL[r].T3 - s2w * TL[r].charge)
say('T3 - sin^2 theta_W Q at sin^2 = 3/8, by kind and generation:', {k: sorted(str(x) for x in v) for k, v in sorted(zc.items())})
Z = sp.diag(*[sp.Rational(str(list(zc[('nu', g)])[0])) for g in (1, 2, 3, 4)])
say('on the four neutrinos: Z =', Z.tolist(), ' in the Hadamard basis:', toH(Z).tolist(), ': the identity in every basis; trace of squares over 1/4:', (toH(Z) ** 2).trace() * 4)
nuS2 = sp.Matrix(MATS['nu']['S2'])
say('neutrino S2: right null vectors', [v.T.tolist()[0] for v in nuS2.nullspace()], ' left null vectors', [v.T.tolist()[0] for v in nuS2.T.nullspace()],
    '; in the Hadamard basis (right):', [(H * v).T.tolist()[0] for v in nuS2.nullspace()], '(left):', [(H * v).T.tolist()[0] for v in nuS2.T.nullspace()])
OUT['item6'] = dict(Z=fm(toH(Z).tolist()))

json.dump(OUT, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
