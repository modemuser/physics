"""Run 1950: the fourth generation against the Z's count; 'alpha = omega' sorted into places and things.
Exact (integers, Fractions). Uses src/python/physics/ and the translation gN of run 1937. Writes only into this folder."""
import sys, os, json, itertools
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import numpy as np
from physics import e8, tick, labels, frame, hinge, spacetime
from physics.e8 import ROOTS, CARTAN, S, act, neg, inner

OUT = {}
LOG = []
def say(*a):
    s = ' '.join(str(x) for x in a); print(s); LOG.append(s); sys.stdout.flush()

def ginv(g):
    Ci = np.array(e8.exact_inverse(CARTAN.tolist()), dtype=object)
    M = Ci.dot(g.T.astype(object)).dot(CARTAN.astype(object))
    return np.array([[int(x) for x in row] for row in M], dtype=np.int64)

gN = np.array(json.load(open(os.path.join(ROOT, 'sims/run1937/results.json')))['gN_matrix'], dtype=np.int64)
gNi = ginv(gN)
TL = {r: labels.tick_frame_label(r) for r in ROOTS}
OL = {r: labels.old_label(r) for r in ROOTS}
W = tick.tick_matrix(); P = tick.turn_of_three(); C4 = tick.turn_of_four()
b = tick.day_vector()

def oldcol(col):
    return '1' if col == (0, 0) else None
# agreement of charges (T3, Y, Q) on all 240
agree = sum(1 for a in ROOTS if (OL[act(gN, a)].T3, OL[act(gN, a)].Y) == (TL[a].T3, TL[a].Y))
say('gN: T3 and Y agree on', agree, 'of 240')
OUT['gN_T3_Y_agree'] = agree

def pair(a, v):   # <root a, vector v in simple-root coords (Fractions)>
    return sum(Fr(int(a[i])) * int(CARTAN[i][j]) * Fr(v[j]) for i in range(8) for j in range(8))
def gram(u, v):
    return sum(Fr(u[i]) * int(CARTAN[i][j]) * Fr(v[j]) for i in range(8) for j in range(8))

# ---------- the Z's direction in the tick's frame ---------------------------------------------------
c = labels.CS5
t3 = tuple(Fr(c[3][i] - c[4][i], 10) for i in range(8))
yv = tuple(sum(Fr(labels.X5[k] * c[k][i], 30) for k in range(5)) for i in range(8))
assert all(pair(a, t3) == TL[a].T3 and pair(a, yv) == TL[a].Y for a in ROOTS)
say('Y vector equals b/6:', all(yv[i] == Fr(int(b[i]), 6) for i in range(8)), '  b =', tuple(b))
s2 = Fr(3, 8)
qv = tuple(t3[i] + yv[i] for i in range(8))
zv = tuple(t3[i] - s2 * qv[i] for i in range(8))
say('z (simple-root coordinates) =', [str(x) for x in zv])
say('|t3|^2 =', gram(t3, t3), ' |y|^2 =', gram(yv, yv), ' |q|^2 =', gram(qv, qv), ' |z|^2 =', gram(zv, zv), ' <z, q> =', gram(zv, qv), ' <t3, y> =', gram(t3, yv))
neutral20 = [a for a in ROOTS if TL[a].kind == 'nu^c/singlet']
say('z perpendicular to the 20 neutral roots of the turning five:', all(pair(a, zv) == 0 for a in neutral20), len(neutral20))
OUT['z'] = [str(x) for x in zv]; OUT['z_norm'] = str(gram(zv, zv)); OUT['z_dot_q'] = str(gram(zv, qv))
# does s^2 = 3/8 uniquely make z perpendicular to q?  <t3 - s q, q> = 1/2 - s |q|^2
say('sin^2 making z perpendicular to q: |t3|^2/|q|^2 =', gram(t3, t3) / gram(qv, qv))
Wroots = [a for a in ROOTS if TL[a].kind == 'W']
say('W roots (tick frame):', Wroots, 'T3', [str(TL[a].T3) for a in Wroots])

# ---------- item 1 and 2: per kind and copy -------------------------------------------------------
PLACE = {0: 1, 1: 2, 2: 3, 3: 4, 4: 'X'}
def place_str(tl):
    if tl is None: return '-'
    if tl[0] == '1': return f"{PLACE[tl[1]]}{'+' if tl[2] > 0 else '-'}"
    if tl[0] == '2': return '{' + ','.join(str(PLACE[i]) for i in tl[1]) + '}' + ('+' if tl[2] > 0 else '-')
    if tl[0] == 'r': return f"{PLACE[tl[1]]}->{PLACE[tl[2]]}"
    return str(tl)
rows = []
bykc = defaultdict(list)
for bb in ROOTS:
    L = OL[bb]
    if L.generation is not None and L.generation > 0:
        bykc[(L.kind, L.generation)].append(bb)
say('\nITEM 1/2. kind, copy (older labels) | roots | tick-frame kind and place of gN^-1 b | (E,Q), f in the tick frame | (E,Q), f of b itself under W | T3, Q | <., z> | <., W+>')
kinds = ['nu', 'e', 'nu^c', 'e^c', 'u', 'd', 'u^c', 'd^c']
tab = {}
for k in kinds:
    for cp in (1, 2, 3, 4):
        rs = bykc[(k, cp)]
        A = [act(gNi, x) for x in rs]
        ak = Counter(TL[a].kind for a in A); ap = Counter(place_str(TL[a].generation) for a in A)
        cA = Counter((tick.counts(a), tick.day_sum(a)) for a in A)
        cB = Counter((tick.counts(x), tick.day_sum(x)) for x in rs)
        zz = Counter(str(pair(a, zv)) for a in A)
        zB = Counter(str(OL[x].T3 - s2 * OL[x].charge) for x in rs)
        ww = Counter(int(inner(a, Wroots[0])) for a in A)
        ch = Counter((str(TL[a].T3), str(TL[a].charge)) for a in A)
        tab[f'{k}|{cp}'] = dict(n=len(rs), A_kind=dict(ak), A_place=dict(ap), A_counts={str(k_): v for k_, v in cA.items()},
                                B_counts={str(k_): v for k_, v in cB.items()}, z=dict(zz), z_old=dict(zB), W=dict(ww))
        say(f'{k:5s} {cp} | {len(rs)} | {dict(ak)} {dict(ap)} | A {dict(cA)} | B {dict(cB)} | {dict(ch)} | z {dict(zz)} zold {dict(zB)} | W+ {dict(ww)}')
OUT['kind_copy_table'] = tab
# doublet: nu - e is a W root, same place, per copy
dbl = {}
for cp in (1, 2, 3, 4):
    nu = act(gNi, bykc[('nu', cp)][0]); el = act(gNi, bykc[('e', cp)][0])
    d = tuple(x - y for x, y in zip(nu, el))
    dbl[cp] = dict(diff_is_W=d in Wroots, nu_place=place_str(TL[nu].generation), e_place=place_str(TL[el].generation),
                   nu_kind=TL[nu].kind, e_kind=TL[el].kind, nu_z=str(pair(nu, zv)), e_z=str(pair(el, zv)),
                   nu_Wp=[int(inner(nu, w)) for w in Wroots], B_diff=tuple(x - y for x, y in zip(bykc[('nu', cp)][0], bykc[('e', cp)][0])))
    say('doublet copy', cp, dbl[cp])
OUT['doublets'] = {str(k): {kk: str(v) for kk, v in d.items()} for k, d in dbl.items()}
# all neutral members of weak doublets (tick frame): colourless, T3 = +-1/2, Q = 0
ndoub = [a for a in ROOTS if TL[a].colour == '1' and abs(TL[a].T3) == Fr(1, 2) and TL[a].charge == 0]
say('\nneutral, colourless doublet members (tick frame):', len(ndoub), ' kinds', dict(Counter(TL[a].kind for a in ndoub)),
    ' pairing with z', dict(Counter(str(pair(a, zv)) for a in ndoub)), ' older names of gN a:', dict(Counter(OL[act(gN, a)].kind for a in ndoub)),
    ' places', dict(Counter(place_str(TL[a].generation) for a in ndoub)))
OUT['neutral_doublet_members'] = dict(n=len(ndoub), z=dict(Counter(str(pair(a, zv)) for a in ndoub)), old=dict(Counter(OL[act(gN, a)].kind for a in ndoub)))
# every root with nonzero Z pairing and zero charge, zero colour
inv = [a for a in ROOTS if TL[a].colour == '1' and TL[a].charge == 0 and pair(a, zv) != 0]
say('all colourless, chargeless roots with nonzero pairing with z:', len(inv), dict(Counter((TL[a].kind, str(pair(a, zv))) for a in inv)))
# the 20 singlets
say('\nthe 20 neutral roots (place a -> place b) and their older names:')
sing = {}
for a in neutral20:
    L = OL[act(gN, a)]
    sing[place_str(TL[a].generation)] = f'{L.kind} {L.generation}'
for k in sorted(sing): say('  ', k, sing[k])
OUT['singlets'] = sing

# ---------- turn of three and turn of four on places; level steps ---------------------------------
def place_perm(M):
    Mp = gNi @ M @ gN
    out = {}
    for a in ROOTS:
        tl = TL[a].generation
        if TL[a].kind == 'e^c':
            out[PLACE[tl[1]]] = PLACE[TL[act(Mp, a)].generation[1]]
    return out
say('\nturn of three on the places:', place_perm(P), '  turn of four:', place_perm(C4), '  tick W_B = gN W gN^-1 -> on places W itself:',
    {PLACE[TL[a].generation[1]]: PLACE[TL[act(W, a)].generation[1]] for a in ROOTS if TL[a].kind == 'e^c'})
OUT['P_on_places'] = {str(k): str(v) for k, v in place_perm(P).items()}; OUT['C4_on_places'] = {str(k): str(v) for k, v in place_perm(C4).items()}
# the reflection swapping the fourth place and X: root 4->X
r4X = [a for a in neutral20 if place_str(TL[a].generation) == '4->X'][0]
say('root between place 4 and X:', r4X, 'older name of its image:', OL[act(gN, r4X)].kind, OL[act(gN, r4X)].generation,
    ' fixed by turn of three (its image in the older frame):', act(P, act(gN, r4X)) == act(gN, r4X))
fixP = [x for x in ROOTS if act(P, x) == x]
say('roots fixed by the turn of three:', len(fixP), dict(Counter(f'{OL[x].kind}|{OL[x].generation}' for x in fixP)))
say('turn of three fixes copy 4 root by root:', all(act(P, x) == x for x in ROOTS if labels.copy_of(x) in (4, -4)))
# level steps of the turn of four on the stack: s_7, s_8 on alpha; s_0: n += <alpha, theta>
TH = tick._THETA_ROW
lev = Counter(); levbycopy = defaultdict(Counter)
for x in labels.matter_roots():
    if OL[x].generation < 0: continue
    y = np.array(x, dtype=np.int64)
    y2 = S[8] @ (S[7] @ y)
    step = int(TH @ y2)
    img = act(C4, x)
    levbycopy[(OL[x].generation, OL[img].generation)][step] += 1
say('turn of four on the stack: (copy -> copy): level step counts', {k: dict(v) for k, v in sorted(levbycopy.items())})
OUT['C4_level_steps'] = {str(k): dict(v) for k, v in levbycopy.items()}
say('pairing with theta by copy:', {cp: dict(Counter(int(TH @ np.array(x)) for x in labels.matter_roots() if OL[x].generation == cp)) for cp in (1, 2, 3, 4)})

# ---------- ladder position of copy 4 over the 256 orders -----------------------------------------
pos = Counter(); ladder_ok = 0
nu1 = bykc[('nu', 1)][0]
copies = {cp: bykc[('nu', cp)][0] for cp in (1, 2, 3, 4)}
orders = tick.all_orders()
for o in orders:
    fs = {cp: tick.day_sum(copies[cp], o) for cp in copies}
    srt = sorted(fs.values())
    if srt == list(range(srt[0], srt[0] + 4)): ladder_ok += 1
    pos[sorted(fs, key=lambda k: fs[k]).index(4)] += 1
say('\n256 orders:', len(orders), ' ladder of four consecutive:', ladder_ok, ' position of copy 4 along the ladder (0..3):', dict(sorted(pos.items())))
OUT['copy4_ladder_position'] = dict(pos); OUT['ladder_ok'] = ladder_ok

# ---------- candidate (b): a body as four frames on four links -------------------------------------
LINKS = frame.LINKS
G4 = [[int(spacetime.form(12, LINKS[i], LINKS[j])) for j in range(4)] for i in range(4)]
say('\nlinks Gram:', G4)
LT = frame.link_turn(); LTi = np.rint(np.linalg.inv(LT)).astype(np.int64)
def link_perm(M):
    out = []
    for i in range(4):
        v = tuple(int(x) for x in M @ np.array(LINKS[i], dtype=np.int64))
        out.append(LINKS.index(v) if v in LINKS else None)
    return out
def perm_sign(p):
    s = 1
    for i in range(len(p)):
        for j in range(i + 1, len(p)):
            if p[i] > p[j]: s = -s
    return s
lp = link_perm(LT)
say('links turn s10 s11 s12 on the four links:', lp, ' sign', perm_sign(lp), ' intertwines on all 240:', all(frame.turn_intertwines(r) for r in ROOTS))
OUT['link_turn_perm'] = lp; OUT['link_turn_sign'] = perm_sign(lp)
def vec(fr):   # coordinates on the four links
    return tuple(int(x) for x in fr)
def norm4(fr):
    return sum(fr[i] * fr[j] * G4[i][j] for i in range(4) for j in range(4))
# one body: the electron (older labels), started at each copy
for kind in ('e', 'nu'):
    say('body of', kind)
    for cp in (1, 2, 3, 4):
        x = bykc[(kind, cp)][0]
        gens = tick.generations(x)
        fr = frame.frame(x)
        frP = tuple(tick.day_sum(act(P, y)) for y in gens)
        # permutation pi with frP[i] = fr[pi[i]]
        pi = [fr.index(v) for v in frP]
        say('  start copy', cp, ' copies along C4:', [OL[y].generation for y in gens], ' day sums on links 0..3:', fr, ' T =', sum(fr), ' <v,v> =', norm4(fr),
            ' | after the turn of three on each frame:', frP, ' link permutation', pi, 'sign', perm_sign(pi), 'fixed links', [i for i in range(4) if pi[i] == i])
x = bykc[('e', 4)][0]; fr = frame.frame(x)
lay = set(itertools.permutations(fr))
even = [p for p in itertools.permutations(range(4)) if perm_sign(p) == 1]
classes = set()
for l in lay:
    classes.add(min(tuple(l[p[i]] for i in range(4)) for p in even))
say('layouts of the electron body: distinct vectors', len(lay), ' classes under the 12 even link permutations:', len(classes), ' all same T and <v,v>:', len({(sum(l), norm4(l)) for l in lay}) == 1)
OUT['body_layouts'] = dict(distinct=len(lay), classes_proper=len(classes))
# with copy 4 on link 0: six layouts; cyclic ones
gens = tick.generations(x); say('  copies on links 0..3 from copy 4:', [OL[y].generation for y in gens])
# space parts of the links: time direction w = sum n_i ; space part n_i - (<n_i,w>/<w,w>) w
wv = [1, 1, 1, 1]
def dot4(u, v): return sum(Fr(u[i]) * Fr(v[j]) * G4[i][j] for i in range(4) for j in range(4))
ww_ = dot4(wv, wv)
sp = []
for i in range(4):
    ei = [1 if j == i else 0 for j in range(4)]
    k = dot4(ei, wv) / ww_
    sp.append([Fr(ei[j]) - k * wv[j] for j in range(4)])
say('<w,w> =', ww_, ' space parts Gram:', [[str(dot4(sp[i], sp[j])) for j in range(4)] for i in range(4)])
# the three cycled copies' day sums as mean + A cos(phase + 2 pi k/3)
import cmath, math
for kind in ('e', 'nu', 'e^c'):
    f = [tick.day_sum(bykc[(kind, cp)][0]) for cp in (1, 2, 3, 4)]
    zc = sum(f[k] * cmath.exp(-2j * math.pi * k / 3) for k in range(3)) * 2 / 3
    say(f'  {kind}: day sums copies 1..4 {f}; over copies 1..3: mean {Fr(sum(f[:3]), 3)}, amplitude {abs(zc):.6f} (2/sqrt3 = {2/math.sqrt(3):.6f}), phase {cmath.phase(zc)/(2*math.pi):.6f} of a turn; A/mean = {abs(zc)/(sum(f[:3])/3):.6f}')
# orbit structure: C4 orbits of matter and what <C4, P> does
orb = set()
for xx in labels.matter_roots():
    orb.add(frozenset(tick.generations(xx)))
closed = all(frozenset(act(P, y) for y in o) == o for o in orb)
say('C4 orbits on the 128 matter roots:', len(orb), ' each closed under the turn of three:', closed)
OUT['matter_orbits'] = len(orb); OUT['orbits_closed_under_P'] = closed

# ---------- item 5: the classes, places and things ---------------------------------------------------
say('\nITEM 5. classes of counts (tick frame): kind | (E,Q) | alpha (own time per tick) | N (own time per event) | u | f | v = f/30 | v^2 | r = omega - v^2 | light speed at a place of these shares alpha/(4 omega^3)')
cls = defaultdict(set)
for a in ROOTS:
    E, Q = tick.counts(a); f = tick.day_sum(a)
    cls[(E, Q, abs(f))].add(TL[a].kind)
ctab = []
for (E, Q, f) in sorted(cls):
    al, om = Fr(E, 30), Fr(Q, 30)
    v = Fr(f, 30)
    row = dict(kinds=sorted(cls[(E, Q, f)]), E=E, Q=Q, alpha=str(al), N=str(al / om), u=str(om - al), f=f, v=str(v), v2=str(v * v), r=str(om - v * v),
               c_place=str(al / (4 * om ** 3)))
    ctab.append(row); say('  ', row)
OUT['classes'] = ctab
say('W bits:', tick.bits(Wroots[0]), ' counts', tick.counts(Wroots[0]), ' f', tick.day_sum(Wroots[0]))
say('max |f| over the roots:', max(abs(tick.day_sum(a)) for a in ROOTS), ' so max |v| =', Fr(max(abs(tick.day_sum(a)) for a in ROOTS), 30))
say('bit sizes over all roots:', dict(Counter(abs(g) for a in ROOTS for g in tick.bits(a))))
say('places: u = 0: N =', hinge.clock(0), 'psi^2 =', hinge.ruler(0), 'light N/psi^2 =', hinge.clock(0) / hinge.ruler(0),
    ' | u = 1: N =', hinge.clock(1), 'psi^2 =', hinge.ruler(1), 'light =', hinge.clock(1) / hinge.ruler(1),
    ' | u = 1/3 (shares 1/3, 2/3): N =', hinge.clock(Fr(1, 3)), 'psi^2 =', hinge.ruler(Fr(1, 3)), 'light =', hinge.clock(Fr(1, 3)) / hinge.ruler(Fr(1, 3)))

json.dump(OUT, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
open(os.path.join(HERE, 'out.txt'), 'w').write('\n'.join(LOG) + '\n')
