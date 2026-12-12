"""Run 2312: the nexus: the lens's fish-eye centred on a point the observer looks at."""
import numpy as np
from fractions import Fraction as Fr
from physics import particles as P
from physics.e8 import ROOTS, INDEX
from physics.particles import feynman as F, masses as MS
from physics.modem import lens

perm = F.tick_perm()
H = MS.standing_higgs()
corners = {h: F.corner_matrix([h], True).astype(float) for h in H}
e = MS.select(lambda p: p.name == 'e')                     # one per ring place
L = MS.select(lambda p: p.name == 'L' and p.charge == -1)
place_of_e = [p.places[0] for p in e]

def read(weight):
    D = lens.observed_day(corners, perm, weight)
    B = MS.block(D, e, L)
    U, s, Vt = np.linalg.svd(B)
    loc = [float(max(abs(U[:, i]) ** 2)) for i in range(len(s))]          # weight on the e's best ring place
    where = [place_of_e[int(np.argmax(abs(U[:, i])))] for i in range(len(s))]
    return s, loc, where

def show(tag, r):
    s, loc, where = r
    print(f'{tag}: m = {np.round(s, 3)}  focus (max place weight) = {np.round(loc, 2)} at places {where}')

show('no lens (plain day)     ', read(lambda h, d: 1.0))
show('fish-eye at the origin  ', read(lens.aimed(None)))
print('aimed at each standing root h0 (on the ring carrier only | on all carriers):')
rows = []
for h0 in H:
    p0 = P.particle(h0)
    r5 = read(lens.aimed(h0, (5,)))
    ra = read(lens.aimed(h0))
    rows.append((p0, r5, ra))
    show(f'  {p0.name:4} T3={str(p0.T3):5} places {p0.places} ring  ', r5)
    show(f'  {"":4} {"":9} {"":14} all   ', ra)
print('prediction 1: tick-related aims (W^6 h0) give the same masses')
W6 = np.linalg.matrix_power(MS._w(), 6)
for h0 in H[:4]:
    h1 = ROOTS[int(np.argmax(W6[:, INDEX[h0]]))]
    a, b = read(lens.aimed(h0, (5,)))[0], read(lens.aimed(h1, (5,)))[0]
    print(f'   {P.particle(h0).places} -> {P.particle(h1).places}: max |dm| = {np.max(abs(a - b)):.2e}')
