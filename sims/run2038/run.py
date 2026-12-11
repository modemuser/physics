"""Run 2038: Zero-ordering 2-4 param native E38 Mercator N38(r) & boost |kp(r)| exponent law."""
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

P = ('4', 'X')
Pc = [p for p in nl.PN if p not in P]  # ('1','2','3')
Pcp = [('1','2'), ('1','3'), ('2','3')]
all_prs = Pcp + [P]

# Native invariants on Pc and all_prs (NO hand ordering!)
kp_ec = np.array([abs(nl.ops['kp'][nl.INDEX[nl.get_pl(nl.d8['EC'], [p])[0]]]) for p in Pc])
ln_kp_norm = np.log(kp_ec / kp_ec[2]) / nl.LN38  # normalized so place '3' = 0!
mir10 = np.array([nl.PMIR[p] for p in Pc], float)
mir10_norm = (mir10 - mir10[2])  # (9, 4, 0)

def _u_feats(root_map):
    u = np.array([nl.ORB_U[nl.INDEX[root_map[pr]]] for pr in all_prs], float)
    N = (1.0 - u) / (1.0 + u)
    phi = np.arctanh(np.clip(u, -1+1e-12, 1-1e-12))
    return dict(u=u, lnN=np.log(N), phi=phi, lnN_c=np.log(N) - np.log(N).max())

LM_P = {nl.d8['places'][r]: r for nl.d8 in [nl.d8] for r in nl.d8['LM']}
FEATS = {'L0': _u_feats(nl.L0), 'Lm': _u_feats(LM_P)}

TARGETS = [
    ('U_c0 K8+1/4*25', 'U_c0', nl.H_BASE['K8inv']+0.25*nl.H_BASE['25_J25'], nl.H_BASE['K8inv']+0.25*nl.H_BASE['25_J25'], nl.H_BASE['K8inv']+0.25*nl.H_BASE['25_J25'], nl.H_BASE['K8inv']+0.25*nl.H_BASE['25_J25']),
    ('U_tr (18,38,38,38)', 'U_tr', nl.H_BASE['18_J18'], nl.H_BASE['K8inv'], nl.H_BASE['K8inv'], nl.H_BASE['K8inv']),
    ('U_tr (18,13,25,38)', 'U_tr', nl.H_BASE['18_J18'], nl.H_BASE['13_J13'], nl.H_BASE['25_J25'], nl.H_BASE['K8inv']),
    ('omega (38,18,25,38)', 'omega', nl.H_BASE['K8inv'], nl.H_BASE['18_J18'], nl.H_BASE['25_J25'], nl.H_BASE['K8inv']),
]

print("=== Native Zero-Ordering 2-4 Param Tower/Mercator Laws vs 7-Param Floor ===")
out_res = {}
for tname, ut, Hu, Hd, Hl, Hnu in TARGETS:
    G20i, v10s = nl.build_neu_H(Hnu, 'uniform', 'max_place', 's20_bracket')
    Unu, r21 = nl.nu_sector(G20i, P)
    blk = nl.build_sector_blocks(Hu, Hd, Hl, P, 'max_place', v10s['Schur10_eig0'], 'N')
    m7, _, x7 = nl.fit_ex(blk, Unu, r21, ut, max_nfev=45)
    print(f"\n[{tname}] (7-param floor: {m7:.4f}x | 10: {np.round(x7[:2],1)} | 5b: {np.round(x7[2:6],1)} | xi: {x7[6]:.1f})")
    rows = []
    for fsrc in ('L0', 'Lm'):
        for fk in ('u', 'lnN', 'phi'):
            fv = FEATS[fsrc][fk]
            for x10_nm, x10 in (('ln|kp|', ln_kp_norm[:2]), ('mir10', mir10_norm[:2])):
                # 3-param: (a10, a5b, k_xi) with ex5b = a5b * fv (no offset)
                f3 = lambda p: [p[0]*x10[0], p[0]*x10[1], p[1]*fv[0], p[1]*fv[1], p[1]*fv[2], p[1]*fv[3], p[2]]
                r3 = least_squares(lambda p: np.log(np.maximum(nl.eval_scales(blk, Unu, r21, f3(p), ut)[1], 1e-20)), [-5., 10., 2.], max_nfev=40)
                m3, _, _ = nl.eval_scales(blk, Unu, r21, f3(r3.x), ut)
                # 4-param: add b0 offset on 5bar: ex5b = b0 + a5b * fv
                f4 = lambda p: [p[0]*x10[0], p[0]*x10[1], p[3]+p[1]*fv[0], p[3]+p[1]*fv[1], p[3]+p[1]*fv[2], p[3]+p[1]*fv[3], p[2]]
                r4 = least_squares(lambda p: np.log(np.maximum(nl.eval_scales(blk, Unu, r21, f4(p), ut)[1], 1e-20)), [r3.x[0], r3.x[1], r3.x[2], -5.], max_nfev=40)
                m4, _, _ = nl.eval_scales(blk, Unu, r21, f4(r4.x), ut)
                rows.append((m4, m3, f"{x10_nm} + {fsrc}.{fk}", np.round(r4.x, 3).tolist(), np.round(f4(r4.x), 2).tolist()))
    rows.sort(key=lambda r: r[0])
    out_res[tname] = {'floor_7p': round(m7, 4), 'best4p': [round(rows[0][0], 4), rows[0][2], rows[0][3], rows[0][4]], 'best3p': round(min(r[1] for r in rows), 4)}
    for r in rows[:3]:
        print(f"  4p={r[0]:.4f}x (3p={r[1]:.4f}x) | {r[2]:18s} | p={r[3]} | ex={r[4]}")

print(f"\nElapsed: {time.time()-T0:.2f}s")
json.dump({'elapsed_s': round(time.time()-T0, 2), 'laws': out_res,
           'ln_kp_norm': ln_kp_norm.tolist(), 'L0_u38': FEATS['L0']['u'].tolist(), 'Lm_u38': FEATS['Lm']['u'].tolist()},
          open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
