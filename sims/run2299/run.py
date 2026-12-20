"""Run 2299: the observer at depth y sees carrier d with sech(y)^(m_d); masses against depth."""
import math
import numpy as np
from physics import membrane as MB, feynman as F
from physics.e8 import ROOTS, INDEX
from physics.labels import old_label as O, tick_frame_label as L
m = {d: MB.lowest_harmonic(d) for d in (2, 3, 5)}; print('lowest harmonics', m)
perm = F.tick_perm(); phi = (1 + 5 ** .5) / 2
marks = {'thirds ln sqrt2': math.log(2) / 2, 'golden ln phi': math.log(phi), 'E12 tick ln lambda12': math.log(1.2612309611)}
setups = {'old': ([r for r in ROOTS if O(r).kind == 'Higgs_10_6' and O(r).charge == 0],
                  [r for g in (1, 2, 3, 4) for r in ROOTS if O(r).kind == 'e' and O(r).generation == g],
                  [r for g in (1, 2, 3, 4) for r in ROOTS if O(r).kind == '-e^c' and O(r).generation == -g]),
          'tick': ([r for r in ROOTS if L(r).kind in ('L', 'Lbar') and L(r).charge == 0],
                   [r for r in ROOTS if L(r).kind == 'L' and L(r).charge == -1],
                   [r for r in ROOTS if L(r).kind == 'ebar'])}
for name, (vac, left, right) in setups.items():
    M = F.corner_matrix(vac, True); ri, ci = [INDEX[b] for b in right], [INDEX[a] for a in left]
    days = {d: MB.carrier_day(M, perm, d)[np.ix_(ri, ci)] for d in MB.DIVISORS_30}
    print(f'\n== {name} labels: y, masses, heaviest/each')
    ys = [(k, v) for k, v in marks.items()] + [(f'y={y}', y) for y in (0.0, 0.25, 0.5, 1, 1.5, 2, 3, 4, 6, 8, 12)]
    for tag, y in sorted(ys, key=lambda kv: kv[1]):
        s = np.linalg.svd(MB.focused_day(days, y, m), compute_uv=False)
        print(f'  {tag:22s} y={y:6.3f}  {np.array2string(s, precision=5)}  {np.array2string(s[0] / np.maximum(s, 1e-300), precision=3)}')
    if name == 'old':
        for y in (4.0, 8.0, 12.0):
            U, s, Vt = np.linalg.svd(MB.focused_day(days, y, m))
            print(f'  y={y}: lightest {s[-1]:.4e}, times cosh(y)^2 = {s[-1] * math.cosh(y) ** 2:.5f}; its left state {np.round(Vt[-1], 3)}')
