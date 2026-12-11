"""Run 2041: SU(2)_L gauge-consistent 5bar scaling inside BOTH L^0 (M_nu) and L^- (M_e, M_d)."""
import sys; sys.dont_write_bytecode = True
import os, json, time, itertools, warnings
import numpy as np, scipy.linalg as la
from scipy.optimize import least_squares

warnings.filterwarnings('ignore')
T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import sims.neu_lib as nl

P = ('4', 'X')
Pc = [p for p in nl.PN if p not in P]; Pcp = [tuple(c) for c in itertools.combinations(Pc, 2)]
# Index map of all 10 pairs in L^0: Pcp[0..2] -> s5b[0..2], P -> s5b[3], cross pairs -> geometric mean of Pcp/P or 1
P_TO_S5B_IDX = {pr: i for i, pr in enumerate(Pcp)} | {P: 3}

def prebuild_neu_components(Hm, lr='max_place', mss='s20_bracket'):
    B0 = np.zeros((20, 20), np.complex128)
    for i, j, a, b, h, pi, ilb in nl.NEU_D:
        w = (nl.SQRT[nl.mir_of(a, lr)] * nl.SQRT[nl.mir_of(b, lr)]) if lr else 1.0
        B0[i, j] += nl.eps(a, b) * nl.sgm(h) * Hm[nl.INDEX[a], nl.INDEX[b]] * w
    Mss = np.zeros((20, 20), np.complex128)
    for i, j, a, b, s in nl.NEU_M:
        w = (nl.SQRT[nl.mir_of(a, lr)] * nl.SQRT[nl.mir_of(b, lr)]) if lr else 1.0
        Mss[i, j] += nl.eps(a, b) * nl.sgm(s) * Hm[nl.INDEX[a], nl.INDEX[b]] * w
    Mi = la.inv(Mss)
    return B0, Mi

def eval_coupled(Hu, Hd, Hl, B0, Mi, ex, ut, gam_nu, gam_h=0.0):
    s5b = nl.LAM38 ** np.array(ex[2:6], float)
    w_pair = np.array([s5b[P_TO_S5B_IDX[pr]] if pr in P_TO_S5B_IDX else 1.0 for pr in nl.PAIRS], float)
    rw_nu = np.concatenate([w_pair, w_pair]) ** gam_nu
    rw_h = w_pair ** gam_h
    # Rebuild B with row weight on L^0/LB^0 AND Higgs weight v10 -> use base G20i for v10
    Me = -(rw_nu[:, None] * B0) @ Mi @ (rw_nu[:, None] * B0).conj().T
    U, sv, _ = la.svd(Me)
    G20i = (U * (1.0 / np.maximum(sv, 1e-120)**2)) @ U.conj().T
    Unu, r21 = nl.nu_sector(G20i, P)
    G10 = la.pinvh(0.5*(G20i[:10, :10] + G20i[:10, :10].conj().T))
    _, U10 = np.linalg.eigh(0.5*(G10 + G10.conj().T))
    v10 = (U10[:, 0] * rw_h) / max(1e-30, la.norm(U10[:, 0] * rw_h))
    blk = nl.build_sector_blocks(Hu, Hd, Hl, P, 'max_place', v10, 'N')
    if blk is None: return 1e9, np.ones(16)*1e9, np.zeros(16)
    return nl.eval_scales(blk, Unu, r21, ex, ut)

MODELS = [
    ('U_c0 K8+1/4*25', 'U_c0', nl.H_BASE['K8inv']+0.25*nl.H_BASE['25_J25'], nl.H_BASE['K8inv']+0.25*nl.H_BASE['25_J25'], nl.H_BASE['K8inv']+0.25*nl.H_BASE['25_J25'], nl.H_BASE['K8inv']+0.25*nl.H_BASE['25_J25'], [-25.,-15.,-20.,-6.,-34.,-29.,1.]),
    ('omega (38,18,25,38)', 'omega', nl.H_BASE['K8inv'], nl.H_BASE['18_J18'], nl.H_BASE['25_J25'], nl.H_BASE['K8inv'], [-21.,-15.,-23.,-2.,-8.,-31.,1.]),
    ('U_tr (18,38,38,38)', 'U_tr', nl.H_BASE['18_J18'], nl.H_BASE['K8inv'], nl.H_BASE['K8inv'], nl.H_BASE['K8inv'], [-22.,-14.,-9.,6.,-39.,-15.,8.]),
]

print("=== SU(2)_L Gauge-Consistent 5bar Scaling in BOTH L^0 (M_nu) and L^- ===")
out_res = {}
for mname, ut, Hu, Hd, Hl, Hnu, x0 in MODELS:
    B0, Mi = prebuild_neu_components(Hnu)
    out_res[mname] = []
    for gam_nu in (0.0, 0.25, 0.5, 1.0):
        res = least_squares(lambda x: np.log(np.maximum(eval_coupled(Hu, Hd, Hl, B0, Mi, x, ut, gam_nu)[1], 1e-20)),
                            x0, bounds=([-45]*6+[-20], [45]*6+[20]), max_nfev=35, ftol=1e-4, xtol=1e-4)
        mc, fc, pc = eval_coupled(Hu, Hd, Hl, B0, Mi, res.x, ut, gam_nu)
        xr = [int(round(v)) for v in res.x]
        mi, fi, pi = eval_coupled(Hu, Hd, Hl, B0, Mi, xr, ut, gam_nu)
        wi = int(np.argmax(fi))
        print(f"  {mname:20s} | gam_nu={gam_nu:.2f} -> cont={mc:.4f}x int={mi:.4f}x | worst={nl.NAMES16[wi]}({fi[wi]:.2f}x) ex={xr}")
        out_res[mname].append(dict(gam_nu=gam_nu, cont=round(mc, 4), int_pdg=round(mi, 4), worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)", ex=xr))
print(f"Elapsed: {time.time()-T0:.2f}s")
json.dump({'elapsed_s': round(time.time()-T0, 2), 'results': out_res}, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
