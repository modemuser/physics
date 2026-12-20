"""Run 2297, part b: the old labels' mixed carriers (6, 10, 15, 30) with their states, and intensities on the right."""
import numpy as np
from physics import membrane as MB, feynman as F
from physics.e8 import ROOTS, INDEX
from physics.labels import old_label as O, tick_frame_label as L
perm = F.tick_perm()
vac = [r for r in ROOTS if O(r).kind == 'Higgs_10_6' and O(r).charge == 0]
left = [r for g in (1, 2, 3, 4) for r in ROOTS if O(r).kind == 'e' and O(r).generation == g]
right = [r for g in (1, 2, 3, 4) for r in ROOTS if O(r).kind == '-e^c' and O(r).generation == -g]
M = F.corner_matrix(vac, True); ri, ci = [INDEX[b] for b in right], [INDEX[a] for a in left]
for d in (6, 10, 15, 30):
    D = MB.carrier_day(M, perm, d)[np.ix_(ri, ci)].astype(float)
    U, s, Vt = np.linalg.svd(D)
    print(f'carrier {d}: matrix {D.astype(int).tolist()}')
    for k in range(4):
        print(f'   mass {s[k]:8.4f}  left state (e 1..4) {np.round(Vt[k], 3)}  right state (-e^c 1..4) {np.round(U[:, k], 3)}')
for name, (vv, lf, rt) in {'old': (vac, left, right), 'tick': ([r for r in ROOTS if L(r).kind in ('L', 'Lbar') and L(r).charge == 0],
        [r for r in ROOTS if L(r).kind == 'L' and L(r).charge == -1], [r for r in ROOTS if L(r).kind == 'ebar'])}.items():
    Mx = F.corner_matrix(vv, True); r2, c2 = [INDEX[b] for b in rt], [INDEX[a] for a in lf]
    for ds, tag in (((2, 3, 5), 'sub-screens 2, 3, 5'), (MB.DIVISORS_30[1:], 'every carrier but the steady')):
        Kr = sum(MB.carrier_day(Mx, perm, d)[np.ix_(r2, c2)].astype(float) @ MB.carrier_day(Mx, perm, d)[np.ix_(r2, c2)].astype(float).T for d in ds)
        ev = np.sqrt(np.maximum(np.linalg.eigvalsh(Kr)[::-1], 0))
        print(f'{name}, {tag}, intensities on the right: {np.round(ev, 3)}  heaviest/each {np.round(ev[0] / np.maximum(ev, 1e-12), 2)}')
