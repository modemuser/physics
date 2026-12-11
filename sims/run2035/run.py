"""Run 2035: Colour-symmetry diagnostic (c0 vs c1 vs c2, same_c0, U_tr, omega, 1D colour phase) across all 10 P."""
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

OPS_TO_TEST = [('K8inv+1/4*25', nl.H_BASE['K8inv'] + 0.25*nl.H_BASE['25_J25']),
               ('K8inv', nl.H_BASE['K8inv']),
               ('13_J13', nl.H_BASE['13_J13'])]

# 1. At P=4X (Schur10_eig0, mod=N) test EVERY colour mode cleanly
Hm0 = OPS_TO_TEST[0][1]
G20i, v10s = nl.build_neu_H(Hm0, 'uniform', 'max_place', 's20_bracket')
Unu, r21 = nl.nu_sector(G20i, ('4', 'X'))
blk = nl.build_sector_blocks(Hm0, Hm0, Hm0, ('4', 'X'), 'max_place', v10s['Schur10_eig0'], 'N')

print("=== PART 1: All Colour Modes on Unified K8inv + 1/4*25_J25 (P=4X) ===")
col_res = {}
for ut in ('U_c0', 'U_c1', 'U_c2', 'same_c0', 'same_c1', 'same_c2', 'U_tr', 'omega', 'omega2'):
    m, f, x = nl.fit_ex(blk, Unu, r21, ut, max_nfev=45)
    mi, mz, xr, fi, _ = nl.polish_int(blk, Unu, r21, x, ut)
    wi = int(np.argmax(fi))
    col_res[ut] = dict(cont=round(m, 4), pdg=round(mi, 4), mz=round(mz, 4), ex=xr, worst=f"{nl.NAMES16[wi]}({fi[wi]:.2f}x)")
    print(f"  {ut:8s}: cont={m:.4f}x | intPDG={mi:.4f}x MZ={mz:.4f}x | worst={col_res[ut]['worst']} | ex={xr}")

# 1D colour phase scan (1, e^{i phi}, e^{2i phi})
ph_best = (9e9, 0.0)
for phi in np.linspace(0, 2*math.pi, 13, endpoint=False):
    m, _, _ = nl.fit_ex(blk, Unu, r21, 'c_phase', max_nfev=35, col_phi=phi)
    if m < ph_best[0]: ph_best = (m, float(phi))
print(f"  1D col_phase scan best: cont={ph_best[0]:.4f}x at phi={ph_best[1]:.3f} rad ({math.degrees(ph_best[1]):.1f} deg)")

# 2. All 10 pairs P for (U_tr, omega, U_c0, U_c1, U_c2) on the 3 operators
print(f"\n=== PART 2: All 10 Pairs P across K8inv+1/4*25, K8inv, 13_J13 ({time.time()-T0:.2f}s) ===")
p10_best = {ut: [] for ut in ('U_c0', 'U_c1', 'U_c2', 'omega', 'U_tr')}
for onm, Hm in OPS_TO_TEST:
    for bg, mss in (('uniform', 's20_bracket'), ('h_mir_root', 'none')):
        neu = nl.build_neu_H(Hm, bg, 'max_place', mss)
        if neu is None: continue
        G20i, v10s = neu
        for P in nl.PAIRS:
            Unu, r21 = nl.nu_sector(G20i, P)
            if max(r21 / 0.0301, 0.0301 / max(1e-30, r21)) > 2.5: continue
            for vs in ('Schur10_eig0', 'bg'):
                blkP = nl.build_sector_blocks(Hm, Hm, Hm, P, 'max_place', v10s[vs], 'N')
                if blkP is None: continue
                _, Ue = np.linalg.eigh(blkP['Ls0'].conj().T @ blkP['Ls0'])
                Up = Ue.conj().T @ Unu; s13 = float(abs(Up[0, 2])**2); c13 = max(1e-30, 1.0 - s13)
                fp = max(nl.pl._fac(float(abs(Up[0, 1])**2)/c13, nl.pl.PDG_PMNS['s2_12']),
                         nl.pl._fac(float(abs(Up[1, 2])**2)/c13, nl.pl.PDG_PMNS['s2_23']),
                         nl.pl._fac(s13, nl.pl.PDG_PMNS['s2_13']), nl.pl._fac(r21, nl.pl.PDG_PMNS['r21_31']))
                if fp > 2.5: continue
                for ut in ('U_c0', 'U_c1', 'U_c2', 'omega', 'U_tr'):
                    m, f, x = nl.fit_ex(blkP, Unu, r21, ut, max_nfev=35)
                    p10_best[ut].append((m, onm, ''.join(P), bg, mss, vs, x, blkP, Unu, r21))

for ut in ('U_c0', 'U_c1', 'U_c2', 'omega', 'U_tr'):
    p10_best[ut].sort(key=lambda r: r[0])
    r = p10_best[ut][0]
    mi, mz, xr, fi, _ = nl.polish_int(r[7], r[8], r[9], r[6], ut)
    print(f"  Best {ut:5s}: cont={r[0]:.4f}x intPDG={mi:.4f}x MZ={mz:.4f}x | {r[1]} P={r[2]} {r[3]}/{r[4]}/{r[5]} ex={xr}")
print(f"Elapsed: {time.time()-T0:.2f}s")
json.dump({'elapsed_s': round(time.time()-T0, 2), 'p4x_cols': col_res, 'col_phase': ph_best,
           'all10_best': {ut: dict(cont=round(p10_best[ut][0][0], 4), op=p10_best[ut][0][1], P=p10_best[ut][0][2]) for ut in p10_best}}, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
