"""Run 1952, extra (written AFTER run.py's results; checks of robustness, nothing named in advance):
(1) where the reader's root theta sits; (2) S2 under the five choices of which place is the fifth (keeping the tick's order);
(3) S2 as the sign of the joiner's dots on the joining ticks."""
import sys, os, json, math
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE)); sys.path.insert(0, ROOT)
from fractions import Fraction as Fr
from collections import Counter, defaultdict
import numpy as np
from physics import tick, labels
from physics.e8 import ROOTS, INDEX, act, inner, THETA
LOG = []; OUT = {}
def say(*a):
    s = ' '.join(str(x) for x in a); print(s); LOG.append(s)
TL = {r: labels.tick_frame_label(r) for r in ROOTS}
W = tick.tick_matrix(); WP = [np.linalg.matrix_power(W, t) for t in range(30)]
ORB = {r: [act(WP[t], r) for t in range(30)] for r in ROOTS}
DOTS = {r: tuple(inner(x, THETA) for x in ORB[r]) for r in ROOTS}
th = tuple(THETA)
say('theta in the tick frame: kind', TL[th].kind, 'charge', TL[th].charge, 'colour', TL[th].colour, 'turning-five label', TL[th].generation,
    '(index 0..4 = places 1, 2, 3, 4, X of run 1937)')
def idx(r):
    tl = TL[r].generation
    return frozenset([tl[1]]) if tl[0] == '1' else frozenset(tl[1]) if tl[0] == '2' else (tl[1], tl[2])
KIN = {'e': (lambda r: TL[r].kind == 'L' and TL[r].charge == -1, lambda r: TL[r].kind == 'e^c'),
       'd': (lambda r: TL[r].kind == 'Q' and TL[r].charge == Fr(-1, 3), lambda r: TL[r].kind == 'd^c'),
       'u': (lambda r: TL[r].kind == 'Q' and TL[r].charge == Fr(2, 3), lambda r: TL[r].kind == 'u^c')}
J = {}
for kind, (isL, isR) in KIN.items():
    J[kind] = {}
    for a in ROOTS:
        if not isL(a): continue
        for b in ROOTS:
            if not isR(b): continue
            h = tuple(-(x + y) for x, y in zip(a, b))
            if h in INDEX and TL[h].kind in ('L', 'Lbar'):
                M = [inner(x, b) for x in ORB[a]]; hh = DOTS[h]
                S2 = sum(hh[t] * M[t] for t in range(30))
                npl = sum(1 for t in range(30) if M[t] == -1 and hh[t] > 0); nmi = sum(1 for t in range(30) if M[t] == -1 and hh[t] < 0)
                ppl = sum(1 for t in range(30) if M[t] == 1 and hh[t] > 0); pmi = sum(1 for t in range(30) if M[t] == 1 and hh[t] < 0)
                J[kind].setdefault((idx(a), idx(b)), set()).add((S2, npl, nmi, ppl, pmi))
    say(f'\n{kind}: (S2; joiner dots + and - on joining ticks; + and - on opposing ticks): ', dict(Counter(x for v in J[kind].values() for x in v)))
    assert all(len(v) == 1 for v in J[kind].values())
# five choices of the fifth place, the tick's order kept: generation g (1..4) is place index (x + g) mod 5, the fifth is index x
say('\nS2 on four generations for each choice of the fifth place (index x; run 1937 has x = 4), singular values, ratio, and the three (1, 2, 3):')
def entry(kind, j, k, x):
    pj, pk = (x + j) % 5, (x + k) % 5
    if kind == 'e': key = (frozenset([pj, x]), frozenset([pk]))
    elif kind == 'd': key = (frozenset([pj]), frozenset([pk, x]))
    else: key = (frozenset([pj]), frozenset([pk]))
    v = J[kind].get(key)
    return 0 if v is None else list(v)[0][0]
ROB = {}
for x in range(5):
    mats = {}
    for kind in KIN:
        M4 = np.array([[entry(kind, j, k, x) for k in (1, 2, 3, 4)] for j in (1, 2, 3, 4)], dtype=float)
        s4 = np.linalg.svd(M4, compute_uv=False); s3 = np.linalg.svd(M4[:3, :3], compute_uv=False)
        mats[kind] = M4
        say(f'  x = {x} {kind}: {M4.astype(int).tolist()}  sv4 {np.round(s4, 4).tolist()} ratio {s4[0] / s4[-1]:.3f} | sv3 {np.round(s3, 4).tolist()} ratio {s3[0] / max(s3[-1], 1e-12):.3f}')
        ROB[f'{kind}_x{x}'] = dict(M4=M4.astype(int).tolist(), sv4=s4.tolist(), sv3=s3.tolist())
    for n in (3, 4):
        Mu, Md = mats['u'][:n, :n], mats['d'][:n, :n]
        wu, Uu = np.linalg.eigh(Mu @ Mu.T); wd, Ud = np.linalg.eigh(Md @ Md.T); V = np.abs(Uu.T @ Ud)
        if n == 3:
            t13 = math.degrees(math.asin(min(1, V[0, 2]))); t12 = math.degrees(math.atan2(V[0, 1], V[0, 0])); t23 = math.degrees(math.atan2(V[1, 2], V[2, 2]))
            say(f'     mixing, three generations: theta12 {t12:.2f}, theta23 {t23:.2f}, theta13 {t13:.2f} degrees; degenerate up {bool(np.any(np.diff(wu) < 1e-9))}, down {bool(np.any(np.diff(wd) < 1e-9))}')
            ROB[f'mix3_x{x}'] = [t12, t23, t13]
        else:
            say('     mixing, four generations |V|:', np.round(V, 3).tolist())
OUT['robust'] = ROB
json.dump(OUT, open(os.path.join(HERE, 'results_extra.json'), 'w'), indent=1, default=str)
open(os.path.join(HERE, 'out_extra.txt'), 'w').write('\n'.join(LOG) + '\n')
