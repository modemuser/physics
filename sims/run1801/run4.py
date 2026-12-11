"""Run 1801 part 4: all compatible products vs the family cycle; frames of E8 and tau_4 (E16 link comparison)."""
import sys, pickle, json, io, contextlib, itertools
sys.path.insert(0, '<local-path>')
with contextlib.redirect_stdout(io.StringIO()):
    import run as P1
from run import *
import numpy as np
from fractions import Fraction as Fr
from collections import Counter
D = pickle.load(open('<local-path>', 'rb'))
compat, inV = D['compat'], D['inV']
F = pickle.load(open('<local-path>', 'rb'))['F']; F2 = np.argsort(F)
res = {}
def say(*a): print(*a, flush=True)
# 1. F vs all 1152 compatible products
isaut = 0; eqL = 0; eqC = 0; eqL2 = 0
ar = np.arange(N)
for r, T in compat:
    if all((T[F[a], F[:]] == F[T[a, :]]).all() for a in range(N)): isaut += 1
    gbar = np.array([IDX[tuple(int(G[a, r]) * R[r][k] - R[a][k] for k in range(8))] for a in range(N)])
    for g in range(N):
        Lg = T[g, :]
        if (Lg == F).all() or (Lg == F2).all(): eqL += 1
        Lg2 = T[T[g, g], :]
        if (Lg2 == F).all() or (Lg2 == F2).all(): eqL2 += 1
        c = T[T[g, :], gbar[g]]
        if (c == F).all() or (c == F2).all(): eqC += 1
say("of the 1152 compatible products: F automorphism:", isaut, "; (product, g) with L_g or L_g^2 or conj_g equal to F^{+-1}:", eqL, eqL2, eqC)
res['family_cycle_vs_all_1152'] = dict(F_automorphism=isaut, L_g=eqL, L_g2=eqL2, conj_g=eqC)

# 2. frames of E8 (sets of 8 mutually orthogonal root pairs), those through r0, and tau_4 pairings
pairings = {j: [ip8(R[i], tau[j]) for i in range(N)] for j in tau}
for j in tau: say("tau_%d pairings with the 240 roots:" % j, dict(Counter(str(x) for x in pairings[j])))
half = [i for i in range(N) if abs(pairings[4][i]) == Fr(1, 2)]
say("roots with <tau_4, r> = +-1/2:", len(half))
# frames inside 'half'
ORTHH = {i: [k for k in half if G[i, k] == 0 and k > i] for i in half}
frames = set()
def grow(cur, cand):
    if len(cur) == 8:
        frames.add(tuple(sorted(cur))); return
    for k in cand:
        grow(cur + [k], [x for x in cand if x > k and G[k, x] == 0])
# use one representative of each +-pair
reps = [i for i in half if i < int(NEG[i])]
grow([], reps)
say("frames of 8 mutually orthogonal root pairs all with <tau_4, r> = +-1/2:", len(frames))
# frames overall: count by search through r0 (identity)  -> 9 frames through a root
r0 = IDX[e8.node(0)]
imag = [i for i in range(N) if G[i, r0] == 0]
allfr = set()
repsI = [i for i in imag if i < int(NEG[i])]
def grow2(cur, cand):
    if len(cur) == 7: allfr.add(tuple(sorted(cur))); return
    for k in cand: grow2(cur + [k], [x for x in cand if x > k and G[k, x] == 0])
grow2([], repsI)
say("frames of E8 (8 mutually orthogonal root pairs) through a given root:", len(allfr), " (135 frames * 8 / 120 pairs = 9)")
res['frames_through_root'] = len(allfr)
# which frames carry which tables: frame f is a CD frame of structure T iff products of frame elements are +-frame elements
# 3. for each frame in 'frames' (tau_4 all +-1/2): is its identity... report the tau_4 coordinates
for fr in list(frames)[:3]:
    say("  frame:", [R[i] for i in fr][:2], "...; <tau_4, f> =", [str(pairings[4][i]) for i in fr])
# 4. same for the other tau_j and u
res['frames_tau4_half'] = len(frames)
json.dump(res, open('<local-path>', 'w'), default=str)
