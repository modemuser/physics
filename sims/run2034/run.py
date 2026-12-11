"""Run 2034: Arithmetic-ladder exponent law (-25,-15,0) & (-6,-20,-34,-29) + E8/E9/E38 invariant hunt."""
import sys; sys.dont_write_bytecode = True
import os, json, time, itertools, math, warnings
import numpy as np
from scipy.optimize import least_squares

warnings.filterwarnings('ignore')
T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path: sys.path.insert(0, ROOT)
import sims.neu_lib as nl
from physics import tick, e8

Hm = nl.H_BASE['K8inv'] + 0.25 * nl.H_BASE['25_J25']
G20i, v10s = nl.build_neu_H(Hm, 'uniform', 'max_place', 's20_bracket')
P = ('4', 'X'); Unu, r21 = nl.nu_sector(G20i, P)
blk = nl.build_sector_blocks(Hm, Hm, Hm, P, 'max_place', v10s['Schur10_eig0'], 'N')

# === PART A: Low-parameter Arithmetic-Ladder Laws ===
print("=== PART A: Low-Parameter Arithmetic-Ladder Formula Tests (K8inv + 1/4*25_J25, P=4X) ===")
# Check Pc = ['1', '2', '3'], Pcp = [('1','2'), ('1','3'), ('2','3')], P = ('4','X')
res_list = []

# 0-param exact integer arithmetic ladder from run2031: [-25, -15, 0], [-20, -6, -34, -29], k_xi=1
m0, f0, p0 = nl.eval_scales(blk, Unu, r21, [-25, -15, -20, -6, -34, -29, 1], 'U_c0')
res_list.append(('Exact int ladder (0 free)', m0, [-25, -15, -20, -6, -34, -29, 1], {}))

# 1-param Brannen tilt on top of exact integer ladder
r_1p = least_squares(lambda z: np.log(np.maximum(nl.eval_scales(blk, Unu, r21, [-25, -15, -20, -6, -34, -29, 1], 'U_c0', nl.TGTS['PDG'], 'Ls', np.abs(1 + math.sqrt(2)*np.cos(z[0] + np.arange(3)*(2/9))))[1], 1e-20)), [0.0], bounds=([-math.pi], [math.pi]), max_nfev=30)
gt1 = np.abs(1 + math.sqrt(2)*np.cos(r_1p.x[0] + np.arange(3)*(2/9)))
m1p, _, _ = nl.eval_scales(blk, Unu, r21, [-25, -15, -20, -6, -34, -29, 1], 'U_c0', nl.TGTS['PDG'], 'Ls', gt1)
res_list.append(('Exact int + Brannen th (1p)', m1p, [-25, -15, -20, -6, -34, -29, 1], {'th': round(float(r_1p.x[0]), 4)}))

# 3-param closed arithmetic ladder (a10 -> [-5*a, -3*a, 0]; b0, d -> 5bar step d across perms; b_P = ?; k_xi = 1)
for perm in itertools.permutations([0, 1, 2]):
    # Try fixing b_P = b0 - 2*d + 5 or free 4th param b_P
    def _ex3(p):
        e5 = [0, 0, 0]
        for rk, idx in enumerate(perm): e5[idx] = p[1] + rk * p[2]
        return [-5*p[0], -3*p[0], e5[0], e5[1], e5[2], p[3], p[4]]
    for ut in ('U_c0', 'omega', 'U_tr'):
        if perm != (1, 0, 2) and ut != 'U_c0': continue
        r5 = least_squares(lambda p: np.log(np.maximum(nl.eval_scales(blk, Unu, r21, _ex3(p), ut)[1], 1e-20)),
                           [5.0, -6.0, -14.0, -29.0, 1.0], bounds=([0, -40, -25, -40, -10], [10, 10, 25, 10, 10]), max_nfev=45)
        m5, _, _ = nl.eval_scales(blk, Unu, r21, _ex3(r5.x), ut)
        if m5 < 3.0 or ut != 'U_c0':
            res_list.append((f"Arith-5p ({ut} ord={perm})", m5, [round(v, 2) for v in _ex3(r5.x)], {'a': round(float(r5.x[0]), 3), 'b0': round(float(r5.x[1]), 2), 'd': round(float(r5.x[2]), 2), 'bP': round(float(r5.x[3]), 2), 'kxi': round(float(r5.x[4]), 2)}))

# Also test 3-param (a10_step, d_5bar, k_xi) with ratio 5:3:0 on 10 and (13,12,23) arithmetic step anchored to b_P
for ut in ('U_c0', 'omega', 'U_tr'):
    def _ex3b(p): return [-5*p[0], -3*p[0], p[1]-p[2], p[1], p[1]-2*p[2], p[1]-2*p[2]+5, 1]
    r3 = least_squares(lambda p: np.log(np.maximum(nl.eval_scales(blk, Unu, r21, _ex3b(p), ut)[1], 1e-20)), [5.0, -6.0, 14.0], max_nfev=40)
    m3, _, _ = nl.eval_scales(blk, Unu, r21, _ex3b(r3.x), ut)
    res_list.append((f"Arith-3p exact offset ({ut})", m3, [round(v, 2) for v in _ex3b(r3.x)], {'p': [round(float(x), 3) for x in r3.x]}))

for tag, mval, ex, pdict in res_list:
    print(f"  {tag:36s}: max16={mval:.4f}x | ex={ex} | {pdict}")

# === PART B: Intrinsic E8/E9/E38 Quantities on Pc=(1,2,3) and Pcp=[(1,3),(1,2),(2,3),(4,X)] ===
print(f"\n=== PART B: Native Root Invariants Explaining (1,2,3) and (13 > 12 > 23) ({time.time()-T0:.2f}s) ===")
w_std = tuple(tick.STANDARD_ORDER)
bv = nl.d8['b']
def root_stats(r, name):
    ir = nl.INDEX[r]
    E, Q = tick.counts(r, w_std)
    f = int(round(float(np.array(r) @ nl.d8['C8'] @ bv)))
    n38 = float(nl.ops['e38_pkt'][ir] if 'e38_pkt' in nl.ops else (np.array(r) @ nl.ops['Q_K8inv'] @ np.array(r) - 1.0))
    u38 = float(nl.ORB_U[ir]); kp = float(nl.ops['kp'][ir]); km = float(nl.ops['km'][ir])
    q13 = float(np.array(r) @ nl.ops['Q13'] @ np.array(r))
    q18 = float(np.array(r) @ nl.ops['Q18'] @ np.array(r))
    q25 = float(np.array(r) @ nl.ops['Q25'] @ np.array(r))
    print(f"  {name:14s}: f={f:3d} E/Q=({E:2d},{Q:2d}) u38={u38:+.4f} Q13={q13:.4f} Q18={q18:.4f} Q25={q25:.4f} kp={kp:+.3f} km={km:+.3f} mir={nl.mir_of(r, 'max_place'):2d}")

for p in ('1', '2', '3'):
    ec_r = nl.get_pl(nl.d8['EC'], [p])[0]
    root_stats(ec_r, f"e^c({p})")
for pr in (('1', '3'), ('1', '2'), ('2', '3'), ('4', 'X')):
    l0_r = nl.L0[pr]
    lm_r = nl.get_pl(nl.d8['LM'], [pr])[0]
    root_stats(l0_r, f"L0{pr}")
    root_stats(lm_r, f"L-{pr}")
print(f"Elapsed: {time.time()-T0:.2f}s")
json.dump({'elapsed_s': round(time.time()-T0, 2), 'laws': [(t, round(float(m), 4), e, p) for t, m, e, p in res_list]}, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
