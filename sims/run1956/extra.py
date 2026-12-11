"""Run 1956, extra: checks added after the first pass (see lab_notes 'slips'): E1 the one-step join restricted to the three generations;
E2 the roots the turn of three fixes; E3 the long arm with the affine node laid on the five places, and the hub's count of a mover;
E4 the colour partners of the doublet on {4,X}; E5 the assignment carried round by the tick."""
import sys, os, json, itertools
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, ROOT)
from collections import Counter
import numpy as np
from physics import e8, tick, labels
from physics.e8 import ROOTS, INDEX, CARTAN, act, neg, inner, THETA
LOG = []
def say(*a):
    s = ' '.join(str(x) for x in a); print(s); LOG.append(s)
def add(a, b): return tuple(x + y for x, y in zip(a, b))
def ginv(g):
    Ci = np.array(e8.exact_inverse(CARTAN.tolist()), dtype=object)
    M = Ci.dot(g.T.astype(object)).dot(CARTAN.astype(object))
    return np.array([[int(x) for x in row] for row in M], dtype=np.int64)
gN = np.array(json.load(open(os.path.join(ROOT, 'sims/run1937/results.json')))['gN_matrix'], dtype=np.int64); gNi = ginv(gN)
TL = {r: labels.tick_frame_label(r) for r in ROOTS}
W = tick.tick_matrix(); Pt = gNi @ tick.turn_of_three() @ gN; C4t = gNi @ tick.turn_of_four() @ gN
PN = ['1', '2', '3', '4', 'X']
def places(r):
    tl = TL[r].generation
    if tl is None: return ()
    if tl[0] == '1': return (PN[tl[1]],)
    if tl[0] == '2': return tuple(sorted(PN[i] for i in tl[1]))
    return (PN[tl[1]], PN[tl[2]])
TEN = ('Q', 'u^c', 'e^c', 'Qbar', 'ubar(u)', 'ebar'); FIVE = ('d^c', 'L', 'dbar', 'Lbar')
MOV = [r for r in ROOTS if TL[r].kind == 'nu^c/singlet']
NU = [r for r in ROOTS if TL[r].kind == 'L' and TL[r].charge == 0]
h4X = [r for r in NU if places(r) == ('4', 'X')][0]
tri = (('1', '2'), ('1', '3'), ('2', '3'))
say('E1 one-step join nu{q,r} + mover = root on {4,X}, q, r in 1, 2, 3:', any(add(a, m) == h4X for a in NU if places(a) in tri for m in MOV),
    '; nu{q,r} + mover + Lbar{4,X} = 0:', any(add(add(a, m), neg(h4X)) == (0,) * 8 for a in NU if places(a) in tri for m in MOV))
fix3 = [r for r in ROOTS if act(Pt, r) == r]; fix4 = [r for r in ROOTS if act(C4t, r) == r]
say('E2 roots fixed by the turn of three:', len(fix3), dict(Counter((TL[r].kind, places(r)) for r in fix3)))
nc = [r for r in fix3 if TL[r].colour == '1' and TL[r].charge == 0]
say('E2 colourless, chargeless roots fixed by the turn of three:', len(nc), sorted((TL[r].kind, places(r)) for r in nc))
say('E2 all colourless chargeless roots:', dict(Counter(TL[r].kind for r in ROOTS if TL[r].colour == '1' and TL[r].charge == 0)))
say('E2 roots fixed by the turn of four:', len(fix4), dict(Counter((TL[r].kind, places(r)) for r in fix4)), '; by both turns:', len([r for r in fix3 if r in fix4]))
chain = [tuple(int(j == i) for j in range(8)) for i in (4, 5, 6, 7)] + [tuple(-x for x in THETA)]
say('E3 nodes 5, 6, 7, 8 and the affine node (-theta): kind, place, colour, T3:', [(TL[r].kind, places(r), TL[r].colour, str(TL[r].T3)) for r in chain])
pos = {places(r)[0]: i for i, r in enumerate(chain)}
say('E3 position of each place along the chain 5-6-7-8-0:', pos, '; the tick\'s ring order is 1, 2, 3, 4, X')
say('E3 coefficient of a mover p>q on the hub (node 4) = position(q) - position(p) for all 20:', all(m[3] == pos[places(m)[1]] - pos[places(m)[0]] for m in MOV),
    ' or position(p) - position(q):', all(m[3] == pos[places(m)[0]] - pos[places(m)[1]] for m in MOV), dict(Counter(abs(m[3]) for m in MOV)))
say('E3 sums of consecutive chain roots (roots of the A5 on 5, 6, 7, 8, 0): kinds:', dict(Counter(TL[tuple(sum(c[i] for c in chain[a:b]) for i in range(8))].kind for a in range(5) for b in range(a + 2, 6) if tuple(sum(c[i] for c in chain[a:b]) for i in range(8)) in INDEX)))
say('E3 the neutral doublet root on {4,X} =', h4X, '= -(a5 + a6 + a7); the mover 4>X =', [m for m in MOV if places(m) == ('4', 'X')][0], '= a3 + a4 + a5 + a6 + a7 + a8')
hub = (0, 0, 0, 1, 0, 0, 0, 0)
say('E3 the hub\'s root:', TL[hub].kind, places(hub), '; node 5:', TL[chain[0]].kind, places(chain[0]))
# E4 colour partners
D4X = [r for r in ROOTS if TL[r].kind in ('d^c', 'dbar') and places(r) == ('4', 'X')]
c = Counter()
for d in D4X:
    for a in ROOTS:
        if inner(d, a) == -1:
            b = neg(add(d, a))
            if INDEX[a] < INDEX[b]: c[(TL[d].kind, tuple(sorted((TL[a].kind + str(places(a)), TL[b].kind + str(places(b))))))] += 1
kk = Counter()
for (dk, (x, y)), v in c.items():
    kk[(dk, x.split('(')[0], y.split('(')[0], 'inside 1,2,3' if all(ch not in x + y for ch in ('4', 'X')) else 'with 4 or X')] += v
say('E4 closed triples of the colour triplets on {4,X} (the doublet\'s partners in its five-bar):'); [say('    ', k, v) for k, v in sorted(kk.items())]
# E5 the tick carries the assignment round
perm = {places(a)[0]: places(act(W, a))[0] for a in ROOTS if TL[a].kind == 'e^c'}
st = (('4', 'X'), ('1', '2', '3'))
out = []
for k in range(5):
    out.append(st); st = (tuple(sorted(perm[x] for x in st[0])), tuple(sorted(perm[x] for x in st[1])))
say('E5 the pair with the amount and the three generation places, tick by tick:', out)
WtP = [np.linalg.matrix_power(W, k) @ Pt @ np.linalg.matrix_power(ginv(W), k) for k in range(5)]
say('E5 the turn of three commutes with the tick:', np.array_equal(W @ Pt, Pt @ W), '; with W^5 (the still clocks):', np.array_equal(np.linalg.matrix_power(W, 5) @ Pt, Pt @ np.linalg.matrix_power(W, 5)),
    '; with W^6:', np.array_equal(np.linalg.matrix_power(W, 6) @ Pt, Pt @ np.linalg.matrix_power(W, 6)))
open(os.path.join(HERE, 'out_extra.txt'), 'w').write('\n'.join(LOG) + '\n')
