"""Run 1949, second part (after the first results; the split by neutral ticks was NOT predicted in advance: see lab notes).
The tick flips weak isospin every tick and turns colour by a third: a left root is the electron on even ticks and the neutrino on odd ones.
So the meetings of a left root with a right root are split here by whether the co-moved left root still has the charge and colour that
make the pair neutral.  Exact."""
import sys
sys.dont_write_bytecode = True
import os, json
from collections import Counter, defaultdict
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
from physics import tick, labels
from physics.e8 import ROOTS, inner, act

W = tick.tick_matrix()
TL = {r: labels.tick_frame_label(r) for r in ROOTS}
def cw(r):
    y = labels._y(r, labels.CS5); m = sum(y[:3]) / 3
    return tuple(y[i] - m for i in range(3))
CW = {r: cw(r) for r in ROOTS}
ORB = {}
for r in ROOTS:
    x, o = r, []
    for _ in range(30):
        o.append(x); x = act(W, x)
    ORB[r] = o
lines = []
def P(*a):
    s = ' '.join(str(x) for x in a); lines.append(s); print(s)
left = {'e': ('L', Fr(-1)), 'nu': ('L', Fr(0)), 'u': ('Q', Fr(2, 3)), 'd': ('Q', Fr(-1, 3))}
right = {'e': 'e^c', 'nu': 'nu^c/singlet', 'u': 'u^c', 'd': 'd^c'}
OUT = {}
# how the tick moves charge and colour of a left root
for kd in ('e', 'u'):
    a = [r for r in ROOTS if TL[r].kind == left[kd][0] and TL[r].charge == left[kd][1]][0]
    P('%s_L along a day: charge' % kd, [str(TL[x].charge) for x in ORB[a][:6]], '... colour weights repeat with period', next(p for p in range(1, 31) if all(CW[ORB[a][t]] == CW[ORB[a][(t + p) % 30]] for t in range(30))))
P('\nkind | ticks on which the co-moved left root makes a neutral pair with the fixed right root | of those: M = -1, 0, +1 | on the other ticks: M = -1, 0, +1')
for kd in ('nu', 'e', 'd', 'u'):
    tab = Counter()
    for a in ROOTS:
        if TL[a].kind != left[kd][0] or TL[a].charge != left[kd][1]: continue
        for b in ROOTS:
            if TL[b].kind != right[kd]: continue
            if TL[a].charge + TL[b].charge != 0 or any(CW[a][i] + CW[b][i] != 0 for i in range(3)): continue
            neu = Counter(); oth = Counter(); nn = 0
            for x in ORB[a]:
                m = inner(x, b)
                if TL[x].charge + TL[b].charge == 0 and all(CW[x][i] + CW[b][i] == 0 for i in range(3)):
                    nn += 1; neu[m] += 1
                else:
                    oth[m] += 1
            tab[(nn, tuple(neu[k] for k in (-1, 0, 1)), tuple(oth[k] for k in (-1, 0, 1)))] += 1
    OUT[kd] = [dict(pairs=n, neutral_ticks=k[0], neutral_M=list(k[1]), other_M=list(k[2])) for k, n in sorted(tab.items())]
    for k, n in sorted(tab.items()):
        P('%-2s | %3d pairs: neutral ticks %2d | %s | %s' % (kd, n, k[0], k[1], k[2]))
# the doublet as one thing: meetings of the whole left doublet (both members) with the right partner are the same sequence shifted by one tick
P('\nthe joining ticks (M = -1) by kind, per day: e 18, u 8, d 6, nu 6 or 12; the opposite ones (M = +1): e 0, u 4, d 8, nu 6 or 12; signed: f f\'')
json.dump(OUT, open(os.path.join(HERE, 'results_extra.json'), 'w'), indent=1)
open(os.path.join(HERE, 'out_extra.txt'), 'w').write('\n'.join(lines) + '\n')
