"""Run 1955, extra (written AFTER run.py's results; predictions in lab_notes.md before this ran):
E1 the cube of the joint's A3 = D3; E2 E8's own bracket signs on the joins; E3 symmetries of S2."""
import sys, os, json, itertools, math, random
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE)); sys.path.insert(0, ROOT)
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import numpy as np
import sympy as sp
from physics import tick, labels, e8
from physics.e8 import ROOTS, INDEX, act, inner, THETA, I8, CARTAN
LOG = []; OUT = {}
def say(*a):
    s = ' '.join(str(x) for x in a); print(s); LOG.append(s)
gN = np.array(json.load(open(os.path.join(ROOT, 'sims/run1937/results.json')))['gN_matrix'], dtype=np.int64)
TL = {r: labels.tick_frame_label(r) for r in ROOTS}; OL = {r: labels.old_label(r) for r in ROOTS}
OLD = {r: OL[act(gN, r)] for r in ROOTS}
def gen(r):
    g = OLD[r].generation
    return None if g is None else abs(g)
# E1: the axes. carriers (older frame): e1 - e2 = -a7, e2 - e3 = -a8, e3 - e4 = theta for particle orbits (run.py item 2d)
a7 = tuple(int(x) for x in I8[6]); a8 = tuple(int(x) for x in I8[7]); th = tuple(THETA)
X = tuple(-a7[k] - 2 * a8[k] + th[k] for k in range(8)); Y = tuple(-a7[k] + th[k] for k in range(8)); Z = tuple(-a7[k] - th[k] for k in range(8))
say('E1. axes: x =', X, ' y =', Y, ' z =', Z, ' norms', inner(X, X), inner(Y, Y), inner(Z, Z), ' products', inner(X, Y), inner(X, Z), inner(Y, Z))
def cube(r_old): return tuple(Fr(inner(r_old, v), 4) for v in (X, Y, Z))      # coordinates on the unit axes x/2, y/2, z/2 are <r, v>/2; here <r, v/2>/... see note
def coords(r_old): return tuple(Fr(inner(r_old, v), 2) for v in (X, Y, Z))    # component along the unit axis v/2
shape = Counter(); byshape = defaultdict(Counter)
for r in ROOTS:
    c = coords(r); key = tuple(sorted(abs(x) for x in c)); shape[key] += 1; byshape[key][OL[r].kind.lstrip('-') if OL[r].generation else OL[r].kind] += 1
for k in sorted(shape): say('   |coordinates| sorted', [str(x) for x in k], ': roots', shape[k], ' squared length in the cube', str(sum(x * x for x in k)), ' older kinds', dict(byshape[k]))
gencube = defaultdict(set)
for r in ROOTS:
    if OL[r].generation: gencube[OL[r].generation].add(tuple(str(x) for x in coords(r)))
say('   generation -> point of the cube:', {g: sorted(v) for g, v in sorted(gencube.items())})
# the twelve neutral Higgs-type roots (tick frame -> older frame by gN)
PLACE = {0: '1', 1: '2', 2: '3', 3: '4', 4: 'X'}
def places(r):
    tl = TL[r].generation
    if tl is None: return ()
    if tl[0] == '1': return (PLACE[tl[1]],)
    if tl[0] == '2': return tuple(sorted(PLACE[i] for i in tl[1]))
    return ('?',)
hx = defaultdict(set)
for r in ROOTS:
    if TL[r].kind in ('L', 'Lbar') and TL[r].charge == 0 and 'X' not in places(r) and len(places(r)) == 2:
        hx[(''.join(places(r)), TL[r].kind)].add(tuple(str(x) for x in coords(act(gN, r))))
say('   the twelve neutral Higgs-type roots between generations: (pair, kind) -> point of the cube:', {k: sorted(v) for k, v in sorted(hx.items())})
OUT['E1'] = dict(shapes={str(k): v for k, v in shape.items()}, gen={str(g): sorted(v) for g, v in gencube.items()}, higgs={str(k): sorted(v) for k, v in hx.items()})

# E2: the bracket's signs
def eps(a, b):
    s = 0
    for i in range(8):
        s += a[i] * b[i]
        for j in range(i + 1, 8):
            if CARTAN[i, j] == -1: s += a[i] * b[j]
    return -1 if s % 2 else 1
# cocycle checks
rng = random.Random(1)
for _ in range(2000):
    a, b = rng.choice(ROOTS), rng.choice(ROOTS)
    assert eps(a, b) * eps(b, a) == (-1) ** (inner(a, b) % 2) and eps(a, a) == -1
KIN = {'e': (lambda r: TL[r].kind == 'L' and TL[r].charge == -1, lambda r: TL[r].kind == 'e^c'),
       'nu': (lambda r: TL[r].kind == 'L' and TL[r].charge == 0, lambda r: TL[r].kind == 'nu^c/singlet'),
       'd': (lambda r: TL[r].kind == 'Q' and TL[r].charge == Fr(-1, 3), lambda r: TL[r].kind == 'd^c'),
       'u': (lambda r: TL[r].kind == 'Q' and TL[r].charge == Fr(2, 3), lambda r: TL[r].kind == 'u^c')}
say('\nE2. E8\'s own bracket on the joins: N[a, b] = eps(a, b) v_h, h = -(a + b)')
x_ = sp.symbols('x')
for kind, (isL, isR) in KIN.items():
    Ls = sorted([r for r in ROOTS if isL(r) and gen(r)], key=lambda r: (gen(r), r)); Rs = sorted([r for r in ROOTS if isR(r) and gen(r)], key=lambda r: (gen(r), r))
    hs = sorted(set(tuple(-(x + y) for x, y in zip(a, b)) for a in Ls for b in Rs if tuple(-(x + y) for x, y in zip(a, b)) in INDEX and TL[tuple(-(x + y) for x, y in zip(a, b))].kind in ('L', 'Lbar')))
    def build(v):
        N = sp.zeros(len(Ls), len(Rs))
        for i, a in enumerate(Ls):
            for j, b in enumerate(Rs):
                h = tuple(-(x + y) for x, y in zip(a, b))
                if h in v: N[i, j] = eps(a, b) * v[h]
        return N
    N1 = build({h: 1 for h in hs})
    cp = sp.factor((N1 * N1.T).charpoly(x_).as_expr())
    say(f'{kind}: left roots {len(Ls)}, right roots {len(Rs)}, Higgs-type roots used {len(hs)} on pairs {sorted(Counter("".join(places(h)) for h in hs).items())}')
    say(f'   all amounts 1: char. polynomial of N N^T: {cp}')
    if len(Ls) == 4 and len(Rs) == 4:
        say('   N =', N1.tolist(), ' N + N^T =', (N1 + N1.T).tolist())
        # can signs of the basis make it antisymmetric? try all sign changes D_L N D_R
        found = None
        for sl in itertools.product((1, -1), repeat=4):
            for sr in itertools.product((1, -1), repeat=4):
                Mx = sp.diag(*sl) * N1 * sp.diag(*sr)
                if Mx == -Mx.T: found = (sl, sr, Mx.tolist()); break
            if found: break
        say('   antisymmetric after sign changes of the basis vectors:', found is not None, found[2] if found else '')
        symf = any((sp.diag(*sl) * N1 * sp.diag(*sr)) == (sp.diag(*sl) * N1 * sp.diag(*sr)).T for sl in itertools.product((1, -1), repeat=4) for sr in itertools.product((1, -1), repeat=4))
        say('   symmetric after some sign changes:', symf)
    res = []
    for trial in range(6):
        v = {h: rng.randint(1, 9) * rng.choice((1, -1)) for h in hs}
        N = build(v); cpv = sp.factor((N * N.T).charpoly(x_).as_expr())
        fl = sp.factor_list((N * N.T).charpoly(x_).as_expr())[1]
        allpairs = all(m % 2 == 0 for f, m in fl)
        vv = sorted(((''.join(places(h)), TL[h].kind), val) for h, val in v.items())
        byp = {k: val for (k, _), val in vv}
        s = sum(val * val for val in v.values())
        pfs = [abs(sg1 * byp['12'] * byp['34'] + sg2 * byp['13'] * byp['24'] + sg3 * byp['14'] * byp['23']) for sg1 in (1,) for sg2 in (1, -1) for sg3 in (1, -1)]
        roots = sorted(set(sp.roots(sp.Poly(sp.prod([f for f, m in fl]), x_)).keys()), key=lambda z: float(z))
        prod_roots = sp.simplify(sp.prod(roots)) if len(roots) == 2 else None
        res.append(allpairs)
        say(f'   amounts {byp}: N N^T char. polynomial {cpv}; every factor to an even power: {allpairs}; sum v^2 = {s} (sum of the two roots {sp.simplify(sum(roots)) if len(roots) == 2 else roots}); '
            f'product of the two roots {prod_roots} against Pf^2 for the four sign choices {[p * p for p in pfs]}')
    say(f'   {kind}: singular values in equal pairs for all six random amounts: {all(res)}')
    OUT[f'E2_{kind}'] = dict(charpoly_all_one=str(cp), pairs=all(res))

# E3: symmetries of S2
R = json.load(open(os.path.join(HERE, 'results.json')))['mats']
say('\nE3. simultaneous permutations of the four generations that keep a matrix (M[p(j)][p(k)] = M[j][k]); and up to a sign; and with a transpose:')
for kind in ('e', 'd', 'u', 'nu'):
    for d in ('S1', 'S2'):
        M = R[kind][d]; keep = []; keepT = []; keepneg = []
        for p in itertools.permutations(range(4)):
            Mp = [[M[p[j]][p[k]] for k in range(4)] for j in range(4)]
            if Mp == M: keep.append(tuple(x + 1 for x in p))
            if Mp == [list(x) for x in zip(*M)]: keepT.append(tuple(x + 1 for x in p))
            if Mp == [[-x for x in row] for row in M]: keepneg.append(tuple(x + 1 for x in p))
        say(f'   {kind} {d}: kept by {len(keep)}: {keep if len(keep) <= 8 else "all 24" if len(keep) == 24 else keep}; carried to its transpose by {keepT}; to its negative by {keepneg}')
json.dump(OUT, open(os.path.join(HERE, 'results_extra.json'), 'w'), indent=1, default=str)
open(os.path.join(HERE, 'out_extra.txt'), 'w').write('\n'.join(LOG) + '\n')
