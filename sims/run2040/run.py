"""Run 2040: Pushing 100% colour-invariant U_tr and coherent omega below 1.5x across all 16 observables."""
import sys; sys.dont_write_bytecode = True
import os, json, time, math, warnings
import numpy as np
from scipy.optimize import least_squares

warnings.filterwarnings('ignore')
T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import sims.neu_lib as nl

# Starting from run2032's colour-invariant U_tr (2.32x) & omega (2.10x) leaders, test blends + modems + Lw_polar + 2/9 tilt
BASE_CFGS = [
    ('U_tr', 'E18+cu*E38, E38+cd*25, E38, E38+cn*25', '18_J18', 'K8inv', 'K8inv', 'K8inv'),
    ('U_tr', 'E18+cu*E38, E13+cd*25, E25, E38+cn*25', '18_J18', '13_J13', '25_J25', 'K8inv'),
    ('omega', 'E38+cu*25, E18+cd*25, E25, E38+cn*25', 'K8inv', '18_J18', '25_J25', 'K8inv'),
    ('omega', 'E38+cu*25, E38+cd*18, E25, E38+cn*25', 'K8inv', 'K8inv', '25_J25', 'K8inv'),
]

hits = {'U_tr': [], 'omega': []}
for ut, desc, u0, d0, l0, n0 in BASE_CFGS:
    for cnu in (0.0, 0.25):
        Hnu = nl.H_BASE[n0] + cnu*nl.H_BASE['25_J25']
        neu = nl.build_neu_H(Hnu, 'uniform', 'max_place', 's20_bracket')
        if neu is None: continue
        G20i, v10s = neu
        for P in (('4', 'X'), ('2', '4'), ('3', '4')):
            Unu, r21 = nl.nu_sector(G20i, P)
            for mod in ('N', 'sech2'):
                for cu, cd in ((0.0, 0.0), (0.25, 0.25), (-0.5, 0.25), (0.5, -0.5)):
                    Hu = nl.H_BASE[u0] + cu * (nl.H_BASE['25_J25'] if u0 == 'K8inv' else nl.H_BASE['K8inv'])
                    Hd = nl.H_BASE[d0] + cd * (nl.H_BASE['18_J18'] if d0 == 'K8inv' else nl.H_BASE['25_J25'])
                    blk = nl.build_sector_blocks(Hu, Hd, nl.H_BASE[l0], P, 'max_place', v10s['Schur10_eig0'], mod)
                    if blk is None: continue
                    for ue in ('Ls', 'Lw_polar'):
                        m, f, x = nl.fit_ex(blk, Unu, r21, ut, ue_mode=ue, max_nfev=35)
                        if m < 4.5:
                            hits[ut].append((m, desc, (cu, cd, cnu), ''.join(P), mod, ue, x, blk, Unu, r21))

print(f"=== Pushing U_tr & omega Below 1.5x ({time.time()-T0:.2f}s) ===")
out_json = {'elapsed_s': 0.0, 'hits': {}}
for ut in ('U_tr', 'omega'):
    hits[ut].sort(key=lambda r: r[0])
    out_json['hits'][ut] = []
    for idx, r in enumerate(hits[ut][:3]):
        mi, mz, xr, fi, pi = nl.polish_int(r[7], r[8], r[9], r[6], ut, ue_mode=r[5])
        # Also check 1p 2/9 Brannen tilt on top of top hit
        gt_opt = least_squares(lambda z: np.log(np.maximum(nl.eval_scales(r[7], r[8], r[9], xr, ut, nl.TGTS['PDG'], r[5], np.abs(1 + math.sqrt(2)*np.cos(z[0] + np.arange(3)*(2/9))))[1], 1e-20)), [0.0], bounds=([-math.pi], [math.pi]), max_nfev=25)
        mt, _, _ = nl.eval_scales(r[7], r[8], r[9], xr, ut, nl.TGTS['PDG'], r[5], np.abs(1 + math.sqrt(2)*np.cos(gt_opt.x[0] + np.arange(3)*(2/9))))
        wi = int(np.argmax(fi))
        print(f"  {ut:5s} #{idx+1}: cont={r[0]:.4f}x intPDG={mi:.4f}x MZ={mz:.4f}x (+2/9={mt:.4f}x) | {r[1]} c={r[2]} P={r[3]} mod={r[4]} {r[5]} worst={nl.NAMES16[wi]}({fi[wi]:.2f}x) ex={xr}")
        out_json['hits'][ut].append(dict(cont=round(r[0], 4), pdg=round(mi, 4), mz=round(mz, 4), tilt29=round(mt, 4), desc=r[1], c=r[2], P=r[3], mod=r[4], ue=r[5], ex=xr))
        if idx == 0:
            print(f"    16-obs:", {n: f"{v:.4g}({f:.2f}x)" for n, v, f in zip(nl.NAMES16, pi, fi)})
out_json['elapsed_s'] = round(time.time() - T0, 2)
json.dump(out_json, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
print(f"Elapsed: {time.time()-T0:.2f}s")
