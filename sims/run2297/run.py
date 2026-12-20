"""Run 2297: the electron's copies on the three sub-screens, and the mass matrix seen by each carrier."""
import math
from collections import Counter
import numpy as np
from physics import membrane as MB, feynman as F, holonnet as H
from physics.e8 import ROOTS, INDEX
from physics.labels import old_label as O, tick_frame_label as L

print('brightness (steady, two, three, five) and period:')
for kind in ('e', '-e^c'):
    for r in ROOTS:
        if O(r).kind == kind:
            b = MB.brightness(r); print(f'  {kind:5s} copy {O(r).generation}: {[str(b[d]) for d in MB.CARRIERS]}  period {MB.period(r)}')
dark5 = {r for r in ROOTS if MB.brightness(r)[5] == 0}
hid0 = {r for r in ROOTS if math.hypot(*H.hidden(r)) < 1e-9}
print('five-dark roots', len(dark5), '; holonnet hidden length 0:', len(hid0), '; same set:', dark5 == hid0)
print('periods of all 240:', sorted(Counter(MB.period(r) for r in ROOTS).items()))
perm = F.tick_perm()
setups = {'old': ([r for r in ROOTS if O(r).kind == 'Higgs_10_6' and O(r).charge == 0],
                  [r for g in (1, 2, 3, 4) for r in ROOTS if O(r).kind == 'e' and O(r).generation == g],
                  [r for g in (1, 2, 3, 4) for r in ROOTS if O(r).kind == '-e^c' and O(r).generation == -g]),
          'tick': ([r for r in ROOTS if L(r).kind in ('L', 'Lbar') and L(r).charge == 0],
                   [r for r in ROOTS if L(r).kind == 'L' and L(r).charge == -1],
                   [r for r in ROOTS if L(r).kind == 'ebar'])}
for name, (vac, left, right) in setups.items():
    M = F.corner_matrix(vac, True)
    ri, ci = [INDEX[b] for b in right], [INDEX[a] for a in left]
    print(f'\n== {name} labels: block {len(right)} x {len(left)}')
    K = np.zeros((len(left), len(left)))
    for d in MB.DIVISORS_30:
        D = MB.carrier_day(M, perm, d)[np.ix_(ri, ci)].astype(float)
        sv = np.linalg.svd(D, compute_uv=False)
        if d in (2, 3, 5): K += D.T @ D
        print(f'  carrier {d:2d}: masses {np.round(sv, 3)}  heaviest/each {np.round(sv[0] / np.maximum(sv, 1e-12), 2)}')
        if name == 'old' and d in MB.CARRIERS: print('     matrix (rows -e^c 1..4, cols e 1..4):', D.astype(int).tolist())
    ev = np.sqrt(np.maximum(np.linalg.eigvalsh(K)[::-1], 0))
    print(f'  three sub-screens as intensities (K = sum over 2, 3, 5 of D^T D): {np.round(ev, 3)}  heaviest/each {np.round(ev[0] / np.maximum(ev, 1e-12), 2)}')
