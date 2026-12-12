"""Run 2298: the lens combines the three sub-screens' waves as amplitudes; masses for one observer."""
import numpy as np
from physics import membrane as MB, feynman as F
from physics.e8 import ROOTS, INDEX
from physics.labels import old_label as O, tick_frame_label as L
perm = F.tick_perm()
setups = {'old': ([r for r in ROOTS if O(r).kind == 'Higgs_10_6' and O(r).charge == 0],
                  [r for g in (1, 2, 3, 4) for r in ROOTS if O(r).kind == 'e' and O(r).generation == g],
                  [r for g in (1, 2, 3, 4) for r in ROOTS if O(r).kind == '-e^c' and O(r).generation == -g]),
          'tick': ([r for r in ROOTS if L(r).kind in ('L', 'Lbar') and L(r).charge == 0],
                   [r for r in ROOTS if L(r).kind == 'L' and L(r).charge == -1],
                   [r for r in ROOTS if L(r).kind == 'ebar'])}
lenses = {'fish-eye': lambda h, p: float(MB.fisheye(h, p)), 'brightness': lambda h, p: float(MB.brightness(h)[p]),
          'none (machine, 30 M)': lambda h, p: 1.0, 'backlight only (day)': lambda h, p: 0.0}
for name, (vac, left, right) in setups.items():
    corners = {h: F.corner_matrix([h], True) for h in vac}
    ri, ci = [INDEX[b] for b in right], [INDEX[a] for a in left]
    print(f'\n== {name} labels')
    print('  Higgs roots: brightness (2, 3, 5) -> fish-eye weights:')
    for h in vac[:12]:
        b = MB.brightness(h); print(f'    {[str(b[p]) for p in (2, 3, 5)]} -> {[str(MB.fisheye(h, p)) for p in (2, 3, 5)]}')
    for lname, w in lenses.items():
        D = MB.observed_day(corners, perm, w)[np.ix_(ri, ci)]
        U, s, Vt = np.linalg.svd(D)
        print(f'  {lname:22s} masses {np.round(s, 4)}  heaviest/each {np.round(s[0] / np.maximum(s, 1e-12), 2)}')
        if lname == 'fish-eye' and name == 'old':
            for k in range(len(s)): print(f'      mass {s[k]:.4f} left {np.round(Vt[k], 3)} right {np.round(U[:, k], 3)}')
