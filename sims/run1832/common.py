"""shared construction of reading A's mass blocks (from run 1830)"""
import sys, os, json, ast, itertools
from fractions import Fraction as F
import numpy as np
sys.path.insert(0, '<local-path>'); sys.path.insert(0, '<local-path>')
import lib_hinge as lh
FR = json.load(open('<local-path>'))['project']
Wm = np.array(FR['Wm'], dtype=np.int64)
LAB = FR['labels']
RT = [tuple(l['root']) for l in LAB]; IDX = {r: i for i, r in enumerate(RT)}
for l in LAB:
    l['tlp'] = ast.literal_eval(l['tl']) if l['tl'] != 'None' else None
    for k in ('Y', 'T3', 'Q'): l[k] = F(l[k])
    l['wF'] = tuple(F(v) for v in l['w'])
NEG = [IDX[tuple(-v for v in RT[i])] for i in range(240)]
WP = [IDX[tuple(int(v) for v in Wm @ np.array(RT[i]))] for i in range(240)]
HP = [i for i in range(240) if LAB[i]['kind'] == 'Lbar' and LAB[i]['Q'] == 0]
HM = [i for i in range(240) if LAB[i]['kind'] == 'L' and LAB[i]['Q'] == 0]
def Nij(h, m):
    s = lh.e8.add(RT[h], RT[m])
    if s not in lh.ROOT_SET: return 0, None
    return lh.bracket_N(RT[h], RT[m]), IDX[s]
def sel(kind, Q, colw=None):
    return [i for i in range(240) if LAB[i]['kind'] == kind and LAB[i]['Q'] == Q and (colw is None or LAB[i]['wF'] == colw)]
def pair_of(i): return tuple(sorted(LAB[i]['tlp'][1]))
def ipr(i, j): return int(lh.ip(RT[i], RT[j]))
def signs(Hset, S, T):
    """integer tensor Sg[t, s, hn] = N (target t, source s, Higgs hn)"""
    Sx = {i: n for n, i in enumerate(S)}; Tx = {i: n for n, i in enumerate(T)}
    Sg = np.zeros((len(T), len(S), len(Hset)), dtype=int)
    for hn, h in enumerate(Hset):
        for m in S:
            n, t = Nij(h, m)
            if n != 0 and t in Tx: Sg[Tx[t], Sx[m], hn] = n
    return Sg
# lepton: sources L(Q=-1) (10, by pair), targets ebar (5, by object)
Se = sorted(sel('L', F(-1)), key=pair_of); Te = sorted(sel('ebar', F(-1)), key=lambda i: LAB[i]['tlp'][1])
# up (one colour): sources Q(Q=2/3), targets ubar(u), one colour
colours = sorted({LAB[i]['wF'] for i in range(240) if LAB[i]['kind'] == 'Q'}); col0 = colours[0]
Su = sorted([i for i in sel('Q', F(2, 3)) if LAB[i]['wF'] == col0], key=lambda i: LAB[i]['tlp'][1])
reach = set()
for h in HP:
    for m in Su:
        n, t = Nij(h, m)
        if n and LAB[t]['kind'] == 'ubar(u)': reach.add(t)
Tu = sorted(reach, key=lambda i: LAB[i]['tlp'][1])
Sd = sorted([i for i in sel('Q', F(-1, 3)) if LAB[i]['wF'] == col0], key=lambda i: LAB[i]['tlp'][1])
reach = set()
for h in HM:
    for m in Sd:
        n, t = Nij(h, m)
        if n and LAB[t]['kind'] == 'dbar': reach.add(t)
Td = sorted(reach, key=pair_of)
