"""Run 2311: masses on the ring of five (physics.particles.masses)."""
from collections import Counter
from fractions import Fraction as Fr
import math
import numpy as np
from physics import particles as P
from physics.e8 import ROOTS
from physics.particles import feynman as F, masses as MS
from physics.modem import lens

print('0. the tick on the ring:', Counter(MS.ring_shift(r)[1] for r in ROOTS if MS.ring_shift(r)),
      'names kept:', all(MS.ring_shift(r)[0] == P.particle(r).name for r in ROOTS if MS.ring_shift(r)))
M = F.corner_matrix(MS.standing_higgs(), True)
sectors = {
    'electron': (MS.select(lambda p: p.name == 'e'), MS.select(lambda p: p.name == 'L' and p.charge == -1)),
    'up':       (MS.select(lambda p: p.name == 'u'), MS.select(lambda p: p.name == 'Q' and p.charge == Fr(2, 3))),
    'down':     (MS.select(lambda p: p.name == 'd'), MS.select(lambda p: p.name == 'Q' and p.charge == Fr(-1, 3))),
}
def show(tag, ms):
    print(f'   {tag}: ' + '  '.join(f'{m.m:.4f}(k={m.k_left})' for m in ms))
print('1. the plain day, by ring mode (m and m^2/9 for the electron)')
D0 = MS.day(M)
for name, (R, L) in sectors.items():
    ms = MS.masses_by_mode(D0, R, L)
    show(name, ms)
    if name == 'electron':
        print('      m^2/9:', [round(m.m ** 2 / 9, 5) for m in ms], ' 17 -+ 2 sqrt5 =', round(17 - 2 * 5 ** .5, 5), round(17 + 2 * 5 ** .5, 5))
print("2. the observer's turn delta per tick (electron)")
for delta in (0.0, 0.05, 2 / 9, 2 * math.pi / 30, 2 * math.pi / 5, math.pi / 5):
    D = MS.day(M, delta)
    R, L = sectors['electron']
    B = MS.block(D, R, L)
    s = np.linalg.svd(B, compute_uv=False)
    try:
        ms = MS.masses_by_mode(D, R, L); tag = 'modes kept'
    except ValueError as e:
        tag = 'modes MIXED'
    print(f'   delta = {delta:.4f}: {np.round(s, 4)}  ({tag})')
print('3. the lens at depth y (electron): carriers 1, 2, 3, 5 and beats')
days = {d: MS.day(M, 0.0, d) for d in (1, 2, 3, 5, 6, 10, 15, 30)}
for y in (0.0, 0.35, math.log(2) / 2, 1.0, 2.0):
    Dy = sum(np.prod([lens.focus_weight(p, y) for p in lens.primes_of(d)]) * days[d] for d in days) if y else days[1]
    R, L = sectors['electron']
    try:
        show(f'y = {y:.3f}', MS.masses_by_mode(Dy, R, L))
    except ValueError as e:
        print(f'   y = {y:.3f}: {e}')

print('4. the lens without mode labels (electron, up, down): singular values at depth y; which carrier mixes modes')
for d in (2, 3, 5):
    R, L = sectors['electron']
    try:
        MS.masses_by_mode(days[d], R, L); print(f'   carrier {d}: keeps the ring modes')
    except ValueError:
        print(f'   carrier {d}: MIXES the ring modes')
for name, (R, L) in sectors.items():
    for y in (0.0, 0.2, 0.35, math.log(2) / 2, 0.5, 1.0):
        Dy = sum(np.prod([lens.focus_weight(p, y) for p in lens.primes_of(d)]) * days[d] for d in days)
        print(f'   {name:8} y = {y:.3f}: {np.round(np.linalg.svd(MS.block(Dy, R, L), compute_uv=False), 4)}')
