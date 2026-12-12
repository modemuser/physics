"""Run 2310 (b): the whole charge -1 lepton set (10 L + 5 e) as one square table, three vacua."""
import numpy as np
from physics import membrane as MB, feynman as F, particles as P
from physics.e8 import INDEX
perm = F.tick_perm(); ps = P.all_particles()
higgs = [p.root for p in ps if p.name in ('L', 'Lbar') and p.charge == 0]
ring = [p.root for p in ps if p.name == 'ring']
S = [p for p in ps if p.name == 'L' and p.charge == -1] + [p for p in ps if p.name == 'e']
idx = [INDEX[p.root] for p in S]
for vname, vac in (('Higgs-like L/Lbar(0)', higgs), ('ring roots', ring), ('both', higgs + ring)):
    M = F.corner_matrix(vac, True)
    D = {d: MB.carrier_day(M, perm, d)[np.ix_(idx, idx)].astype(float) for d in (1, 2, 3, 5)}
    U, s, Vt = np.linalg.svd(D[1]); r = int(np.sum(s > 1e-9))
    print(f'{vname}: D_1 15 x 15 rank {r}; singular values {np.round(s, 4)}')
    if r < 15:
        kR, kL = Vt[r:].T, U[:, r:]
        for d in (2, 3, 5):
            print(f'   carrier {d} on the {15 - r} zero modes: {np.round(np.linalg.svd(kL.T @ D[d] @ kR, compute_uv=False), 6)}')
