"""Run 2310: the light state in the one label set: for each sector, the day's zero modes and the two-carrier's lift."""
import numpy as np
from fractions import Fraction as Fr
from physics import membrane as MB, feynman as F, particles as P
from physics.e8 import INDEX
perm = F.tick_perm()
ps = P.all_particles()
vac = [p.root for p in ps if p.name in ('L', 'Lbar') and p.charge == 0]
M = F.corner_matrix(vac, True)
days = {d: MB.carrier_day(M, perm, d) for d in MB.DIVISORS_30}
sectors = {
    'electron: L(-1) -> e': ([p for p in ps if p.name == 'L' and p.charge == -1], [p for p in ps if p.name == 'e']),
    'up: Q(2/3) -> u': ([p for p in ps if p.name == 'Q' and p.charge == Fr(2, 3)], [p for p in ps if p.name == 'u']),
    'down: Q(-1/3) -> d': ([p for p in ps if p.name == 'Q' and p.charge == Fr(-1, 3)], [p for p in ps if p.name == 'd']),
    'neutrino: L(0) -> ring': ([p for p in ps if p.name == 'L' and p.charge == 0], [p for p in ps if p.name == 'ring']),
}
for name, (left, right) in sectors.items():
    ci, ri = [INDEX[p.root] for p in left], [INDEX[p.root] for p in right]
    D = {d: days[d][np.ix_(ri, ci)].astype(float) for d in days}
    s1 = np.linalg.svd(D[1], compute_uv=False)
    print(f'{name}: {len(right)} x {len(left)}; vacuum {len(vac)} roots; nonzero entries of D_1 {np.count_nonzero(D[1])}')
    print(f'   D_1 singular values {np.round(s1, 5)}')
    U, s, Vt = np.linalg.svd(D[1])
    r = int(np.sum(s > 1e-9))
    kerR, kerL = Vt[r:].T, U[:, r:]          # right kernel (on the left fields), left kernel (on the right fields)
    print(f'   rank {r}: zero modes, left side {kerR.shape[1]}, right side {kerL.shape[1]}')
    if kerR.shape[1] and kerL.shape[1]:
        lift = kerL.T @ D[2] @ kerR
        print(f'   two-carrier on the zero modes: singular values {np.round(np.linalg.svd(lift, compute_uv=False), 6)}')
    elif kerR.shape[1]:
        print(f'   the {kerR.shape[1]} left zero modes have no right partner in this table')
