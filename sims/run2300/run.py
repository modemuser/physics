"""Run 2300: sweep the observer's depth; masses against depth; writes sweep.json for the figure."""
import json, math
import numpy as np
from physics import membrane as MB, feynman as F
from physics.e8 import ROOTS, INDEX
from physics.labels import old_label as O, tick_frame_label as L
perm = F.tick_perm(); c = 11 * math.sqrt(10) / 5
setups = {'old': ([r for r in ROOTS if O(r).kind == 'Higgs_10_6' and O(r).charge == 0],
                  [r for g in (1, 2, 3, 4) for r in ROOTS if O(r).kind == 'e' and O(r).generation == g],
                  [r for g in (1, 2, 3, 4) for r in ROOTS if O(r).kind == '-e^c' and O(r).generation == -g]),
          'tick': ([r for r in ROOTS if L(r).kind in ('L', 'Lbar') and L(r).charge == 0],
                   [r for r in ROOTS if L(r).kind == 'L' and L(r).charge == -1],
                   [r for r in ROOTS if L(r).kind == 'ebar'])}
ys = [round(0.02 * k, 2) for k in range(401)]; out = {'y': ys}
for name, (vac, left, right) in setups.items():
    M = F.corner_matrix(vac, True); ri, ci = [INDEX[b] for b in right], [INDEX[a] for a in left]
    days = {d: MB.carrier_day(M, perm, d)[np.ix_(ri, ci)] for d in MB.DIVISORS_30}
    S = np.array([MB.observer_masses(days, y) for y in ys]); out[name] = S.tolist()
    print(f'== {name}: default depth (config, thirds) masses {np.round(MB.observer_masses(days), 4)}')
    for y in (0, 1, 2, 3, 4, 5, 6, 8):
        s = S[ys.index(float(y))]; print(f'  y={y}: {np.round(s, 5)}  heaviest/each {np.round(s[0] / np.maximum(s, 1e-300), 2)}')
    if name == 'old':
        dev = max(abs(S[i, -1] / (c / math.cosh(y) ** 2) - 1) for i, y in enumerate(ys) if y >= 3)
        print(f'  light state against (11 sqrt10/5) sech^2 y for y >= 3: worst relative deviation {dev:.2e}')
        for target in (16.82, 206.77, 3477.2):
            i = next(i for i in range(len(ys)) if S[i, 0] / S[i, -1] >= target)
            print(f'  heaviest/light passes {target} at y = {ys[i]}  (u = tanh y = {math.tanh(ys[i]):.5f}, 1 - u = {1 - math.tanh(ys[i]):.2e})')
json.dump(out, open('sims/run2300/sweep.json', 'w'))
