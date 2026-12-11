"""Run 2060: Round 10 — Pure float64 Collapse from 5p -> 4p -> 3p -> 2p -> 1p -> 0p."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
           'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys
sys.dont_write_bytecode = True
import json, time, math, warnings
from fractions import Fraction
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np
import scipy.linalg as la
from scipy.optimize import least_squares

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import sims.neu_lib as nl
from sims.run2054.run import (
    NAMES17, neu_solve_from_basis, eval_from_mats, score17, _ckm_pdg, _run_sm_rge, _extract_tgt,
)
from sims.run2057.run import (
    MT_POLE, VEW_VAL, NUFIT24, SIGMA17_PDG,
    compute_msbar_at_MZ_Mt, get_sm_3L_Mt, _make_tier1_ctx, eval_exps,
)
from sims.run2058.run import LN38_EXACT, PHI_GOLD, fit_custom
from sims.run2059.run import LAM38, LAM38_P6, _make_tie_unpack, _fit_tie_model

KAP_M1 = 9.0 + 8.0*math.cos(2.0*math.pi/30.0) + 4.0*math.cos(4.0*math.pi/30.0)
FIVE_PHI3 = 5.0 * (PHI_GOLD**3)

def eval_5p_phys(ts, B0s, Msss, tgt, M2, xiu, c25, au_pi, ad_pi):
    """Evaluate exact 5p_A physics manifold [M2, xiu, c25, au_pi, ad_pi]."""
    M1 = (PHI_GOLD**2) * (M2**2)
    d1 = c25
    B = LAM38_P6 / c25
    tb = math.pi
    cd = -1.0 / M1
    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    if rn is None:
        return None
    ex9 = [-math.log(M1)/LN38_EXACT, -math.log(M2)/LN38_EXACT, math.log(d1)/LN38_EXACT,
           -math.log(B)/LN38_EXACT, math.log(B)/LN38_EXACT, math.log(xiu)/LN38_EXACT,
           0.0, 0.0, math.log(tb)/LN38_EXACT]
    a3 = [au_pi*math.pi, ad_pi*math.pi, (-au_pi - ad_pi)*math.pi]
    _, f16, pr16, dck, dpm = eval_exps(ts, rn, ex9, a3, tgt, (8, cd, 0.0))
    m17, f17 = score17(f16, dck, NUFIT24['d_ckm'])
    dt = math.log(dck/NUFIT24['d_ckm']) if dck > 5.0 else -5.0 - (5.0 - dck)/50.0
    pulls = np.append(np.log(np.maximum(pr16/tgt, 1e-12))/SIGMA17_PDG[:16], dt/SIGMA17_PDG[16])
    return float(np.sum(pulls**2)), m17, f17, pulls, pr16, dck, dpm

def make_c25_cache(ts, B0s, Msss, c25_list):
    """Precompute U5, L5, D5_0, D5_8, Unu, r21 per c25 for instant 0p evaluation."""
    cache = {}
    for c_val in c25_list:
        rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': float(c_val)})
        U10, Unu, r21, evn = rn
        v0, v8 = U10[:, 0], U10[:, 8]
        U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
        U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
        L5 = np.tensordot(v0, ts['TL'], (0, 0))
        L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
        D5_0 = np.tensordot(v0, ts['TD'], (0, 0))
        D5_8 = np.tensordot(v8, ts['TD'], (0, 0))
        cache[float(c_val)] = (U5[:3,:3], U_sch, L5[:3,:3], L_sch, D5_0, D5_8, Unu, r21, evn, rn)
    return cache

def eval_cached_0p(centry, M2, xiu, c25, au_pi, ad_pi, tgt, dck_ref=NUFIT24['d_ckm']):
    """Ultra-fast cached evaluation of exact 5p_A manifold."""
    U33, U_sch, L33, L_sch, D5_0, D5_8, Unu, r21, _, _ = centry
    M1 = (PHI_GOLD**2) * (M2**2)
    B = LAM38_P6 / c25
    cd = -1.0 / M1
    D5 = (D5_0 + cd * D5_8) / math.sqrt(1.0 + cd*cd)
    D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    s10 = np.array([1.0/M1, 1.0/M2, 1.0], float)
    sdc = np.array([c25, 1.0/B, B], float)
    al_pi = -au_pi - ad_pi
    Uc = (s10[:,None]*s10[None,:]) * (U33 - xiu*np.exp(1j*au_pi*math.pi)*U_sch)
    Dc = (s10[:,None]*sdc[None,:]) * (D5[:3,:3] - np.exp(1j*ad_pi*math.pi)*D_sch)
    Lc = s10[:,None] * (L33 - np.exp(1j*al_pi*math.pi)*L_sch)
    _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, math.pi)
    m17, f17 = score17(f16, dck, dck_ref)
    dt = math.log(dck/dck_ref) if dck > 5.0 else -5.0 - (5.0 - dck)/50.0
    pulls = np.append(np.log(np.maximum(pr16/tgt, 1e-12))/SIGMA17_PDG[:16], dt/SIGMA17_PDG[16])
    return float(np.sum(pulls**2)), m17, f17, pulls, dck

def build_clean_phase_pool(Q_list=(10, 12, 15, 16, 18, 20, 24, 25, 30, 32, 36, 40, 48, 60)):
    """Generate deduplicated sum-zero rational (over pi) + algebraic radian phase triples."""
    seen = {}
    for Q in Q_list:
        for nu in range(int(math.floor(0.49*Q)), int(math.ceil(0.55*Q)) + 1):
            for nd in range(int(math.floor(0.26*Q)), int(math.ceil(0.34*Q)) + 1):
                nl_i = nu - nd
                if nl_i <= 0:
                    continue
                fu = Fraction(-nu, Q)
                fd = Fraction(nd, Q)
                fl = Fraction(nl_i, Q)
                key = (fu, fd, fl)
                if key not in seen:
                    maxQ = max(fu.denominator, fd.denominator, fl.denominator)
                    seen[key] = (f"({fu.numerator},{fd.numerator},{fl.numerator})pi/{maxQ}"
                                 if (fu.denominator == fd.denominator == fl.denominator)
                                 else f"({fu},{fd},{fl})*pi",
                                 float(fu), float(fd), maxQ)
    # Algebraic radian triples converted to /pi
    alg_rad = [
        ('rad(-phi,1,phi-1)', -PHI_GOLD/math.pi, 1.0/math.pi),
        ('rad(-phi,phi-ln2,ln2)', -PHI_GOLD/math.pi, (PHI_GOLD - math.log(2.0))/math.pi),
        ('rad(-pi/2,1,pi/2-1)', -0.5, 1.0/math.pi),
        ('pi*(-1/2,3/10,1/5)', -0.5, 0.3),
    ]
    pool = [(v[0], v[1], v[2], v[3]) for v in seen.values()]
    for nm, au_p, ad_p in alg_rad:
        pool.append((nm, au_p, ad_p, 1))
    return pool

# ==============================================================================
# WORKER 1: 5p_A Covariance & All Single-Parameter 4p Locks (dof = 13)
# ==============================================================================
def w1_5p_covariance_and_4p_single_locks():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    bld = _make_tie_unpack(B0s, Msss, 'minus_inv_M1')
    p0_5 = [21.1925, 13.9763, -0.52073, 0.30303, 0.53547]
    r5 = _fit_tie_model(ts, B0s, Msss, tgt_16, p0_5, [10,4,-1,-1,0.2], [40,30,1,1,0.9],
                        lambda p: bld((PHI_GOLD**2)*(p[0]**2), p[0], p[4], LAM38_P6/p[4], p[1], math.pi, p[2], p[3], p[4]),
                        SIGMA17_PDG, 480)
    # Physical 5-vector: [M2, xiu, c25, au_pi, ad_pi]
    x5 = np.array([r5['phys'][1], r5['phys'][4], r5['phys'][8], r5['phys'][6], r5['phys'][7]], float)

    def pull5(q):
        return eval_5p_phys(ts, B0s, Msss, tgt_16, q[0], q[1], q[2], q[3], q[4])[3]

    J = np.zeros((17, 5), float)
    for j in range(5):
        h = 1e-6 * max(0.05, abs(x5[j]))
        qp, qm = x5.copy(), x5.copy(); qp[j] += h; qm[j] -= h
        J[:, j] = (pull5(qp) - pull5(qm)) / (2.0 * h)
    cov = la.pinv(J.T @ J, rtol=1e-12)
    sig = np.sqrt(np.maximum(0.0, np.diag(cov)))
    nms5 = ['M2', 'xi_u', 'c25', 'au_pi', 'ad_pi']
    ptab = [{'name': nms5[j], 'val': round(float(x5[j]), 6), 'sig_1': round(float(sig[j]), 6),
             'rel_pct': round(float(sig[j]/abs(x5[j])*100), 3)} for j in range(5)]

    def deriv5(fn):
        v0 = fn(x5); g = np.zeros(5)
        for j in range(5):
            h = 1e-6 * max(0.05, abs(x5[j]))
            qp, qm = x5.copy(), x5.copy(); qp[j] += h; qm[j] -= h
            g[j] = (fn(qp) - fn(qm)) / (2.0 * h)
        s = math.sqrt(max(0.0, float(g @ cov @ g)))
        return {'val': round(v0, 6), 'sig_1': round(s, 6), 'rel_pct': round(s/abs(v0)*100, 3)}

    derived5 = {
        'M1': deriv5(lambda q: (PHI_GOLD**2)*(q[0]**2)),
        'B': deriv5(lambda q: LAM38_P6/q[2]),
        'al_pi': deriv5(lambda q: -q[3]-q[4]),
        'xiu/M2': deriv5(lambda q: q[1]/q[0]),
        'M2/B': deriv5(lambda q: q[0]*q[2]/LAM38_P6),
        'au_rad': deriv5(lambda q: q[3]*math.pi),
        'ad_rad': deriv5(lambda q: q[4]*math.pi),
        'al_rad': deriv5(lambda q: (-q[3]-q[4])*math.pi),
    }

    # Test single-lock 4p reductions (dof = 13)
    locks_4p = [
        # M2 locks: [xiu, au, ad, c25]
        ('M2 = 5*phi^3 (21.1803)', [x5[1],x5[3],x5[4],x5[2]], [4,-1,-1,0.2], [30,1,1,0.9],
         lambda p: bld((PHI_GOLD**2)*(FIVE_PHI3**2), FIVE_PHI3, p[3], LAM38_P6/p[3], p[0], math.pi, p[1], p[2], p[3])),
        ('M2 = 21', [x5[1],x5[3],x5[4],x5[2]], [4,-1,-1,0.2], [30,1,1,0.9],
         lambda p: bld((PHI_GOLD**2)*(21.0**2), 21.0, p[3], LAM38_P6/p[3], p[0], math.pi, p[1], p[2], p[3])),
        ('M2 = 13*phi (21.0344)', [x5[1],x5[3],x5[4],x5[2]], [4,-1,-1,0.2], [30,1,1,0.9],
         lambda p: bld((PHI_GOLD**2)*((13*PHI_GOLD)**2), 13*PHI_GOLD, p[3], LAM38_P6/p[3], p[0], math.pi, p[1], p[2], p[3])),
        ('M2 = 8*phi^2 (20.9443)', [x5[1],x5[3],x5[4],x5[2]], [4,-1,-1,0.2], [30,1,1,0.9],
         lambda p: bld((PHI_GOLD**2)*((8*PHI_GOLD**2)**2), 8*PHI_GOLD**2, p[3], LAM38_P6/p[3], p[0], math.pi, p[1], p[2], p[3])),
        ('M2 = (21/10)*B', [x5[1],x5[3],x5[4],x5[2]], [4,-1,-1,0.2], [30,1,1,0.9],
         lambda p: bld((PHI_GOLD**2)*((2.1*LAM38_P6/p[3])**2), 2.1*LAM38_P6/p[3], p[3], LAM38_P6/p[3], p[0], math.pi, p[1], p[2], p[3])),
        ('M2 = 1 + kappa_m1 (21.4794)', [x5[1],x5[3],x5[4],x5[2]], [4,-1,-1,0.2], [30,1,1,0.9],
         lambda p: bld((PHI_GOLD**2)*((1+KAP_M1)**2), 1+KAP_M1, p[3], LAM38_P6/p[3], p[0], math.pi, p[1], p[2], p[3])),
        # xi_u locks: [M2, au, ad, c25]
        ('xi_u = 14', [x5[0],x5[3],x5[4],x5[2]], [10,-1,-1,0.2], [40,1,1,0.9],
         lambda p: bld((PHI_GOLD**2)*(p[0]**2), p[0], p[3], LAM38_P6/p[3], 14.0, math.pi, p[1], p[2], p[3])),
        ('xi_u = (2/3)*M2', [x5[0],x5[3],x5[4],x5[2]], [10,-1,-1,0.2], [40,1,1,0.9],
         lambda p: bld((PHI_GOLD**2)*(p[0]**2), p[0], p[3], LAM38_P6/p[3], (2/3)*p[0], math.pi, p[1], p[2], p[3])),
        ('xi_u = lam38^6 * phi^2 (14.149)', [x5[0],x5[3],x5[4],x5[2]], [10,-1,-1,0.2], [40,1,1,0.9],
         lambda p: bld((PHI_GOLD**2)*(p[0]**2), p[0], p[3], LAM38_P6/p[3], LAM38_P6*PHI_GOLD**2, math.pi, p[1], p[2], p[3])),
        ('xi_u = 10*sqrt(2) (14.142)', [x5[0],x5[3],x5[4],x5[2]], [10,-1,-1,0.2], [40,1,1,0.9],
         lambda p: bld((PHI_GOLD**2)*(p[0]**2), p[0], p[3], LAM38_P6/p[3], 10*math.sqrt(2), math.pi, p[1], p[2], p[3])),
        ('xi_u = 4.5*pi (14.137)', [x5[0],x5[3],x5[4],x5[2]], [10,-1,-1,0.2], [40,1,1,0.9],
         lambda p: bld((PHI_GOLD**2)*(p[0]**2), p[0], p[3], LAM38_P6/p[3], 4.5*math.pi, math.pi, p[1], p[2], p[3])),
        ('xi_u = 2*phi^4 (13.708)', [x5[0],x5[3],x5[4],x5[2]], [10,-1,-1,0.2], [40,1,1,0.9],
         lambda p: bld((PHI_GOLD**2)*(p[0]**2), p[0], p[3], LAM38_P6/p[3], 2*(PHI_GOLD**4), math.pi, p[1], p[2], p[3])),
        # c25 locks: [M2, xiu, au, ad]
        ('c25 = lam38^6/10 (B=10)', [x5[0],x5[1],x5[3],x5[4]], [10,4,-1,-1], [40,30,1,1],
         lambda p, c=LAM38_P6/10: bld((PHI_GOLD**2)*(p[0]**2), p[0], c, 10.0, p[1], math.pi, p[2], p[3], c)),
        ('c25 = 15/28 (0.5357)', [x5[0],x5[1],x5[3],x5[4]], [10,4,-1,-1], [40,30,1,1],
         lambda p, c=15/28: bld((PHI_GOLD**2)*(p[0]**2), p[0], c, LAM38_P6/c, p[1], math.pi, p[2], p[3], c)),
        ('c25 = sqrt(3)/(2*phi) (0.5352)', [x5[0],x5[1],x5[3],x5[4]], [10,4,-1,-1], [40,30,1,1],
         lambda p, c=math.sqrt(3)/(2*PHI_GOLD): bld((PHI_GOLD**2)*(p[0]**2), p[0], c, LAM38_P6/c, p[1], math.pi, p[2], p[3], c)),
        ('c25 = 8/15 (0.5333)', [x5[0],x5[1],x5[3],x5[4]], [10,4,-1,-1], [40,30,1,1],
         lambda p, c=8/15: bld((PHI_GOLD**2)*(p[0]**2), p[0], c, LAM38_P6/c, p[1], math.pi, p[2], p[3], c)),
        ('c25 = 17/32 (0.5313)', [x5[0],x5[1],x5[3],x5[4]], [10,4,-1,-1], [40,30,1,1],
         lambda p, c=17/32: bld((PHI_GOLD**2)*(p[0]**2), p[0], c, LAM38_P6/c, p[1], math.pi, p[2], p[3], c)),
        ('c25 = 7/13 (0.5385)', [x5[0],x5[1],x5[3],x5[4]], [10,4,-1,-1], [40,30,1,1],
         lambda p, c=7/13: bld((PHI_GOLD**2)*(p[0]**2), p[0], c, LAM38_P6/c, p[1], math.pi, p[2], p[3], c)),
        ('c25 = 6/11 (0.5455)', [x5[0],x5[1],x5[3],x5[4]], [10,4,-1,-1], [40,30,1,1],
         lambda p, c=6/11: bld((PHI_GOLD**2)*(p[0]**2), p[0], c, LAM38_P6/c, p[1], math.pi, p[2], p[3], c)),
        # Single phase locks: [M2, xiu, other_ph, c25]
        ('au = -8*pi/15', [x5[0],x5[1],x5[4],x5[2]], [10,4,-1,0.2], [40,30,1,0.9],
         lambda p: bld((PHI_GOLD**2)*(p[0]**2), p[0], p[3], LAM38_P6/p[3], p[1], math.pi, -8/15, p[2], p[3])),
        ('au = -25*pi/48', [x5[0],x5[1],x5[4],x5[2]], [10,4,-1,0.2], [40,30,1,0.9],
         lambda p: bld((PHI_GOLD**2)*(p[0]**2), p[0], p[3], LAM38_P6/p[3], p[1], math.pi, -25/48, p[2], p[3])),
        ('au = -phi rad (-0.5150*pi)', [x5[0],x5[1],x5[4],x5[2]], [10,4,-1,0.2], [40,30,1,0.9],
         lambda p: bld((PHI_GOLD**2)*(p[0]**2), p[0], p[3], LAM38_P6/p[3], p[1], math.pi, -PHI_GOLD/math.pi, p[2], p[3])),
        ('au = -pi/2', [x5[0],x5[1],x5[4],x5[2]], [10,4,-1,0.2], [40,30,1,0.9],
         lambda p: bld((PHI_GOLD**2)*(p[0]**2), p[0], p[3], LAM38_P6/p[3], p[1], math.pi, -0.5, p[2], p[3])),
        ('ad = 3*pi/10', [x5[0],x5[1],x5[3],x5[2]], [10,4,-1,0.2], [40,30,1,0.9],
         lambda p: bld((PHI_GOLD**2)*(p[0]**2), p[0], p[3], LAM38_P6/p[3], p[1], math.pi, p[2], 0.3, p[3])),
        ('ad = 7*pi/24', [x5[0],x5[1],x5[3],x5[2]], [10,4,-1,0.2], [40,30,1,0.9],
         lambda p: bld((PHI_GOLD**2)*(p[0]**2), p[0], p[3], LAM38_P6/p[3], p[1], math.pi, p[2], 7/24, p[3])),
        ('al = 13*pi/60', [x5[0],x5[1],x5[3],x5[2]], [10,4,-1,0.2], [40,30,1,0.9],
         lambda p: bld((PHI_GOLD**2)*(p[0]**2), p[0], p[3], LAM38_P6/p[3], p[1], math.pi, p[2], -p[2]-13/60, p[3])),
        ('al = ln(2) rad (0.2206*pi)', [x5[0],x5[1],x5[3],x5[2]], [10,4,-1,0.2], [40,30,1,0.9],
         lambda p: bld((PHI_GOLD**2)*(p[0]**2), p[0], p[3], LAM38_P6/p[3], p[1], math.pi, p[2], -p[2]-math.log(2)/math.pi, p[3])),
    ]
    rows_4p = []
    for nm, p0, lo, hi, fn in locks_4p:
        rc = _fit_tie_model(ts, B0s, Msss, tgt_16, p0, lo, hi, fn, SIGMA17_PDG, 350)
        rm = _fit_tie_model(ts, B0s, Msss, tgt_16, p0, lo, hi, fn, None, 350)
        wp = int(np.argmax(np.abs(rc['pulls'])))
        rows_4p.append({'lock': nm, 'chi2': round(rc['chi2'], 3), 'chi2_dof': round(rc['chi2']/13, 3),
                        'max17': round(rc['max17'], 4), 'max_pull': f"{NAMES17[wp]}({rc['pulls'][wp]:+.2f}s)",
                        'minimax_max17': round(rm['max17'], 4)})
    rows_4p.sort(key=lambda d: d['chi2'])
    return {'worker': 'w1', 'time': round(time.time()-t0, 2), '5p_chi2': round(r5['chi2'], 3),
            'params5': ptab, 'derived5': derived5, 'rows_4p': rows_4p}

# ==============================================================================
# WORKER 2: 3p (2 Scales Locked) & 2p (ALL 3 Scales Locked -> Phases Only)
# ==============================================================================
def w2_4p_to_3p_and_2p_scale_locks():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    bld = _make_tie_unpack(B0s, Msss, 'minus_inv_M1')

    m2_cands = [('5*phi^3', lambda c: FIVE_PHI3), ('21', lambda c: 21.0), ('2.1*B', lambda c: 2.1*LAM38_P6/c)]
    xi_cands = [('14', lambda m2: 14.0), ('(2/3)*M2', lambda m2: (2/3)*m2),
                ('lam6*phi^2', lambda m2: LAM38_P6*(PHI_GOLD**2)), ('10*sqrt2', lambda m2: 10*math.sqrt(2))]
    c25_cands = [('lam6/10(B=10)', LAM38_P6/10.0), ('15/28', 15/28),
                 ('sqrt3/2phi', math.sqrt(3)/(2*PHI_GOLD)), ('8/15', 8/15), ('17/32', 17/32), ('7/13', 7/13)]

    rows_3p = []
    # Pairwise 2-scale locks -> 3p (dof = 14)
    # (M2, xiu) locked, c25 free
    for m_nm, m_fn in m2_cands[:2]:
        for x_nm, x_fn in xi_cands[:3]:
            m2v = m_fn(0.535); xiv = x_fn(m2v)
            rc = _fit_tie_model(ts, B0s, Msss, tgt_16, [-0.5207, 0.3030, 0.5355], [-1,-1,0.2], [1,1,0.9],
                                lambda p, mv=m2v, xv=xiv: bld((PHI_GOLD**2)*(mv**2), mv, p[2], LAM38_P6/p[2], xv, math.pi, p[0], p[1], p[2]),
                                SIGMA17_PDG, 300)
            rows_3p.append({'locked': f'{m_nm}, xi_u={x_nm}', 'free': 'c25,au,ad', 'chi2': round(rc['chi2'], 3),
                            'chi2_dof': round(rc['chi2']/14, 3), 'max17': round(rc['max17'], 4), 'val': round(rc['phys'][8], 5)})
    # (M2, c25) locked, xiu free
    for m_nm, m_fn in m2_cands:
        for c_nm, cv in c25_cands[:5]:
            mv = m_fn(cv)
            rc = _fit_tie_model(ts, B0s, Msss, tgt_16, [13.98, -0.5207, 0.3030], [4,-1,-1], [30,1,1],
                                lambda p, m2v=mv, c=cv: bld((PHI_GOLD**2)*(m2v**2), m2v, c, LAM38_P6/c, p[0], math.pi, p[1], p[2], c),
                                SIGMA17_PDG, 300)
            rows_3p.append({'locked': f'{m_nm}, c25={c_nm}', 'free': 'xiu,au,ad', 'chi2': round(rc['chi2'], 3),
                            'chi2_dof': round(rc['chi2']/14, 3), 'max17': round(rc['max17'], 4), 'val': round(rc['phys'][4], 4)})
    # (xiu, c25) locked, M2 free
    for x_nm, x_fn in [('14', lambda m2: 14.0), ('lam6*phi^2', lambda m2: LAM38_P6*(PHI_GOLD**2))]:
        for c_nm, cv in c25_cands[:4]:
            xv = x_fn(21.18)
            rc = _fit_tie_model(ts, B0s, Msss, tgt_16, [21.19, -0.5207, 0.3030], [10,-1,-1], [40,1,1],
                                lambda p, xi=xv, c=cv: bld((PHI_GOLD**2)*(p[0]**2), p[0], c, LAM38_P6/c, xi, math.pi, p[1], p[2], c),
                                SIGMA17_PDG, 300)
            rows_3p.append({'locked': f'xi_u={x_nm}, c25={c_nm}', 'free': 'M2,au,ad', 'chi2': round(rc['chi2'], 3),
                            'chi2_dof': round(rc['chi2']/14, 3), 'max17': round(rc['max17'], 4), 'val': round(rc['phys'][1], 4)})

    # ALL 3 SCALES LOCKED -> 2p (ONLY phases au, ad free! dof = 15)
    rows_2p = []
    for m_nm, m_fn in m2_cands:
        for c_nm, cv in c25_cands:
            mv = m_fn(cv)
            for x_nm, x_fn in xi_cands[:3]:
                xv = x_fn(mv)
                rc = _fit_tie_model(ts, B0s, Msss, tgt_16, [-0.5207, 0.3030], [-1.0, -1.0], [1.0, 1.0],
                                    lambda p, m2v=mv, xi=xv, c=cv: bld((PHI_GOLD**2)*(m2v**2), m2v, c, LAM38_P6/c, xi, math.pi, p[0], p[1], c),
                                    SIGMA17_PDG, 220)
                rm = _fit_tie_model(ts, B0s, Msss, tgt_16, [-0.5207, 0.3030], [-1.0, -1.0], [1.0, 1.0],
                                    lambda p, m2v=mv, xi=xv, c=cv: bld((PHI_GOLD**2)*(m2v**2), m2v, c, LAM38_P6/c, xi, math.pi, p[0], p[1], c),
                                    None, 220)
                wp = int(np.argmax(np.abs(rc['pulls'])))
                rows_2p.append({'M2': m_nm, 'xi_u': x_nm, 'c25': c_nm, 'chi2': round(rc['chi2'], 3),
                                'chi2_dof': round(rc['chi2']/15, 3), 'max17': round(rc['max17'], 4),
                                'max_pull': f"{NAMES17[wp]}({rc['pulls'][wp]:+.2f}s)",
                                'minimax_max17': round(rm['max17'], 4),
                                'au_ad_al_pi': [round(rc['phys'][6], 5), round(rc['phys'][7], 5), round(-rc['phys'][6]-rc['phys'][7], 5)]})

    rows_3p.sort(key=lambda d: d['chi2'])
    rows_2p.sort(key=lambda d: d['chi2'])
    return {'worker': 'w2', 'time': round(time.time()-t0, 2),
            'top_3p': rows_3p[:14], 'top_2p': rows_2p[:15]}

# ==============================================================================
# WORKER 3: Systematic Sum-Zero Phase Sweep across 3p, 1p, 0p
# ==============================================================================
def w3_systematic_phase_sweep_3p_1p_0p():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    pool = build_clean_phase_pool()
    c_grid = [LAM38_P6/10.0, 15/28, math.sqrt(3)/(2*PHI_GOLD), 8/15, 17/32, 7/13]
    cache = make_c25_cache(ts, B0s, Msss, c_grid)
    bld = _make_tie_unpack(B0s, Msss, 'minus_inv_M1')

    # 1. Instant 0p evaluation over phase pool x {(M2, xiu, c25)}
    res_0p = []
    for p_nm, au_p, ad_p, maxQ in pool:
        for m_nm, m2v in [('5*phi^3', FIVE_PHI3), ('21', 21.0)]:
            for x_nm, xiv in [('14', 14.0), ('(2/3)M2', (2/3)*m2v), ('10*sqrt2', 10*math.sqrt(2))]:
                for c_nm, cv in [('lam6/10', LAM38_P6/10.0), ('15/28', 15/28), ('sqrt3/2phi', math.sqrt(3)/(2*PHI_GOLD)), ('8/15', 8/15)]:
                    chi2, m17, _, pulls, _ = eval_cached_0p(cache[cv], m2v, xiv, cv, au_p, ad_p, tgt_16)
                    if chi2 < 80.0:
                        wp = int(np.argmax(np.abs(pulls)))
                        res_0p.append({'ph': p_nm, 'maxQ': maxQ, 'M2': m_nm, 'xi_u': x_nm, 'c25': c_nm,
                                       'chi2': round(chi2, 3), 'chi2_dof': round(chi2/17, 3),
                                       'max17': round(m17, 4), 'max_pull': f"{NAMES17[wp]}({pulls[wp]:+.2f}s)"})
    res_0p.sort(key=lambda d: d['chi2'])

    # 2. Fast 1p evaluation (only c25 free, with M2=5*phi^3, xiu=14)
    res_1p = []
    for p_nm, au_p, ad_p, maxQ in pool:
        if abs(au_p + 0.521) > 0.025 or abs(ad_p - 0.303) > 0.03:
            continue
        def rv1(pv, au=au_p, ad=ad_p):
            return eval_5p_phys(ts, B0s, Msss, tgt_16, FIVE_PHI3, 14.0, float(pv[0]), au, ad)[3]
        opt = least_squares(rv1, [0.5355], bounds=([0.45], [0.65]), max_nfev=30)
        chi2, m17, _, pulls, _, _, _ = eval_5p_phys(ts, B0s, Msss, tgt_16, FIVE_PHI3, 14.0, float(opt.x[0]), au_p, ad_p)
        wp = int(np.argmax(np.abs(pulls)))
        res_1p.append({'ph': p_nm, 'maxQ': maxQ, 'c25': round(float(opt.x[0]), 5),
                       'chi2': round(chi2, 3), 'chi2_dof': round(chi2/16, 3),
                       'max17': round(m17, 4), 'max_pull': f"{NAMES17[wp]}({pulls[wp]:+.2f}s)"})
    res_1p.sort(key=lambda d: d['chi2'])

    # 3. Fast 3p sweep ([M2, xiu, c25] free) on narrower Q<=36 window around (-0.521, 0.303)
    res_3p_rough = []
    for p_nm, au_p, ad_p, maxQ in pool:
        if abs(au_p + 0.521) > 0.025 or abs(ad_p - 0.303) > 0.03:
            continue
        opt = least_squares(
            lambda pv, au=au_p, ad=ad_p: eval_5p_phys(ts, B0s, Msss, tgt_16, float(pv[0]), float(pv[1]), float(pv[2]), au, ad)[3],
            [21.19, 13.98, 0.5355], bounds=([18.0, 10.0, 0.45], [24.0, 18.0, 0.65]), max_nfev=45
        )
        chi2, m17, _, pulls, _, _, _ = eval_5p_phys(ts, B0s, Msss, tgt_16, float(opt.x[0]), float(opt.x[1]), float(opt.x[2]), au_p, ad_p)
        res_3p_rough.append((chi2, p_nm, maxQ, au_p, ad_p, opt.x))
    res_3p_rough.sort(key=lambda t: t[0])

    res_3p = []
    for _, p_nm, maxQ, au_p, ad_p, x_st in res_3p_rough[:15]:
        rc = _fit_tie_model(ts, B0s, Msss, tgt_16, list(x_st), [15, 6, 0.3], [30, 25, 0.8],
                            lambda p, au=au_p, ad=ad_p: bld((PHI_GOLD**2)*(p[0]**2), p[0], p[2], LAM38_P6/p[2], p[1], math.pi, au, ad, p[2]),
                            SIGMA17_PDG, 250)
        wp = int(np.argmax(np.abs(rc['pulls'])))
        res_3p.append({'ph': p_nm, 'maxQ': maxQ, 'chi2': round(rc['chi2'], 3), 'chi2_dof': round(rc['chi2']/14, 3),
                       'max17': round(rc['max17'], 4), 'max_pull': f"{NAMES17[wp]}({rc['pulls'][wp]:+.2f}s)",
                       'M2_xiu_c25': [rc['phys'][1], rc['phys'][4], rc['phys'][8]]})

    return {'worker': 'w3', 'time': round(time.time()-t0, 2), 'pool_size': len(pool),
            'top_3p': res_3p[:12], 'top_1p': res_1p[:10], 'top_0p': res_0p[:15]}

# ==============================================================================
# WORKER 4: Fast Exhaustive Cached 0p (dof=17) & 1p Equation Hunt
# ==============================================================================
def w4_fast_exhaustive_0p_and_1p_equation_hunt():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    # Clean closed-form grids (small integers, pi, phi, lam38, sqrt(2), sqrt(3))
    c25_pool = [
        ('lam6/10', LAM38_P6/10.0), ('15/28', 15/28), ('sqrt3/(2*phi)', math.sqrt(3)/(2*PHI_GOLD)),
        ('8/15', 8/15), ('17/32', 17/32), ('7/13', 7/13), ('6/11', 6/11),
        ('lam38^-2.2', LAM38**(-2.2)), ('phi^-1/sqrt2? -> sqrt2/phi^2', math.sqrt(2)/(PHI_GOLD**2)),
        ('16/30', 16/30), ('29/54', 29/54), ('5/(3*pi)', 5/(3*math.pi)),
    ]
    m2_pool = [
        ('5*phi^3', lambda c: FIVE_PHI3),
        ('21', lambda c: 21.0),
        ('13*phi', lambda c: 13*PHI_GOLD),
        ('8*phi^2', lambda c: 8*(PHI_GOLD**2)),
        ('4*lam6', lambda c: 4*LAM38_P6),
        ('1+kap_m1', lambda c: 1.0 + KAP_M1),
        ('2.1*B', lambda c: 2.1*LAM38_P6/c),
        ('7*pi', lambda c: 7*math.pi*0.96 if False else 7*math.pi),
        ('30/sqrt2', lambda c: 30.0/math.sqrt(2)),
        ('lam38^10.8', lambda c: LAM38**10.8),
    ]
    xi_pool = [
        ('14', lambda m2, B: 14.0),
        ('(2/3)*M2', lambda m2, B: (2/3)*m2),
        ('lam6*phi^2', lambda m2, B: LAM38_P6*(PHI_GOLD**2)),
        ('10*sqrt2', lambda m2, B: 10*math.sqrt(2)),
        ('4.5*pi', lambda m2, B: 4.5*math.pi),
        ('2*phi^4', lambda m2, B: 2*(PHI_GOLD**4)),
        ('B*sqrt2', lambda m2, B: B*math.sqrt(2)),
        ('3*lam6/phi? -> 27/2', lambda m2, B: 13.5),
        ('M2/lam38^1.5', lambda m2, B: m2/(LAM38**1.5)),
    ]
    ph_pool = [p for p in build_clean_phase_pool((10, 12, 15, 16, 18, 20, 24, 25, 30, 48, 60))
               if abs(p[1] + 0.520) <= 0.025 and abs(p[2] - 0.303) <= 0.03]

    cache = make_c25_cache(ts, B0s, Msss, [v for _, v in c25_pool])

    # Consistency assert against eval_5p_phys
    chk_a = eval_cached_0p(cache[LAM38_P6/10.0], FIVE_PHI3, 14.0, LAM38_P6/10.0, -8/15, 5/15, tgt_16)
    chk_b = eval_5p_phys(ts, B0s, Msss, tgt_16, FIVE_PHI3, 14.0, LAM38_P6/10.0, -8/15, 5/15)
    assert abs(chk_a[0] - chk_b[0]) < 1e-4, (chk_a[0], chk_b[0])

    # Sweep all combinations
    best_chi2, best_m17 = [], []
    eval_cnt = 0
    for c_nm, cv in c25_pool:
        cent = cache[cv]
        B = LAM38_P6 / cv
        for m_nm, m_fn in m2_pool:
            m2v = m_fn(cv)
            for x_nm, x_fn in xi_pool:
                xiv = x_fn(m2v, B)
                for p_nm, au_p, ad_p, maxQ in ph_pool:
                    chi2, m17, _, pulls, dck = eval_cached_0p(cent, m2v, xiv, cv, au_p, ad_p, tgt_16)
                    eval_cnt += 1
                    if chi2 < 35.0 or m17 < 1.030:
                        wp = int(np.argmax(np.abs(pulls)))
                        rec = {'c25': c_nm, 'M2': m_nm, 'xi_u': x_nm, 'ph': p_nm, 'maxQ': maxQ,
                               'chi2': round(chi2, 3), 'chi2_dof': round(chi2/17, 3),
                               'max17': round(m17, 4), 'max_pull': f"{NAMES17[wp]}({pulls[wp]:+.2f}s)"}
                        if chi2 < 35.0:
                            best_chi2.append(rec)
                        if m17 < 1.030:
                            best_m17.append(rec)

    best_chi2.sort(key=lambda d: d['chi2'])
    best_m17.sort(key=lambda d: d['max17'])

    # 1p scan: freeze (c25=lam6/10 or 15/28, M2=5*phi^3, xiu=14, best ph), free ONE param!
    top_1p = []
    if best_chi2:
        b0 = best_chi2[0]
        cv0 = dict(c25_pool)[b0['c25']]
        mv0 = dict(m2_pool)[b0['M2']](cv0)
        xv0 = dict(xi_pool)[b0['xi_u']](mv0, LAM38_P6/cv0)
        au0, ad0 = next((p[1], p[2]) for p in ph_pool if p[0] == b0['ph'])
        for fname, idx, p_init, bnds in [
            ('free_c25', 2, [cv0], ([0.45], [0.65])),
            ('free_M2',  0, [mv0], ([18.0], [25.0])),
            ('free_xiu', 1, [xv0], ([10.0], [20.0])),
            ('free_ad',  4, [ad0], ([0.1], [0.5])),
        ]:
            def rv(pv, i=idx):
                args = [mv0, xv0, cv0, au0, ad0]
                args[i] = float(pv[0])
                return eval_5p_phys(ts, B0s, Msss, tgt_16, *args)[3]
            opt = least_squares(rv, p_init, bounds=bnds, max_nfev=40)
            args = [mv0, xv0, cv0, au0, ad0]; args[idx] = float(opt.x[0])
            chi2, m17, _, pulls, _, _, _ = eval_5p_phys(ts, B0s, Msss, tgt_16, *args)
            wp = int(np.argmax(np.abs(pulls)))
            top_1p.append({'base': f"{b0['M2']}+{b0['xi_u']}+{b0['c25']}+{b0['ph']}",
                           'free': fname, 'val': round(float(opt.x[0]), 6),
                           'chi2': round(chi2, 3), 'chi2_dof': round(chi2/16, 3),
                           'max17': round(m17, 4), 'max_pull': f"{NAMES17[wp]}({pulls[wp]:+.2f}s)"})

    return {'worker': 'w4', 'time': round(time.time()-t0, 2), 'total_0p_evals': eval_cnt,
            'top_0p_by_chi2': best_chi2[:12], 'top_0p_by_max17': best_m17[:12], 'top_1p_from_best0p': top_1p}

# ==============================================================================
# WORKER 5: Single Master Parameter & Leave-One-Lock-Out Diagnostics
# ==============================================================================
def w5_single_master_parameter_unification_and_tension_diagnostics():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    bld = _make_tie_unpack(B0s, Msss, 'minus_inv_M1')

    # Master-1 (c25 drives B=lam6/c25, M2=2.1*B or 21, xiu=2/3*M2 or 14) + free phases (3p) or locked phases (1p)
    master_rows = []
    master_specs = [
        ('3p_master_c25_M2=2.1B_xi=2/3M2', [0.535, -0.5207, 0.3030], [0.4, -1, -1], [0.7, 1, 1],
         lambda p: bld((PHI_GOLD**2)*((2.1*LAM38_P6/p[0])**2), 2.1*LAM38_P6/p[0], p[0], LAM38_P6/p[0], (2/3)*(2.1*LAM38_P6/p[0]), math.pi, p[1], p[2], p[0])),
        ('3p_master_c25_M2=2.1B_xi=14', [0.535, -0.5207, 0.3030], [0.4, -1, -1], [0.7, 1, 1],
         lambda p: bld((PHI_GOLD**2)*((2.1*LAM38_P6/p[0])**2), 2.1*LAM38_P6/p[0], p[0], LAM38_P6/p[0], 14.0, math.pi, p[1], p[2], p[0])),
        ('3p_master_M2_B=M2/2.1_xi=2/3M2', [21.19, -0.5207, 0.3030], [18, -1, -1], [24, 1, 1],
         lambda p: bld((PHI_GOLD**2)*(p[0]**2), p[0], LAM38_P6/(p[0]/2.1), p[0]/2.1, (2/3)*p[0], math.pi, p[1], p[2], LAM38_P6/(p[0]/2.1))),
    ]
    for nm, p0, lo, hi, fn in master_specs:
        rc = _fit_tie_model(ts, B0s, Msss, tgt_16, p0, lo, hi, fn, SIGMA17_PDG, 300)
        wp = int(np.argmax(np.abs(rc['pulls'])))
        master_rows.append({'tag': nm, 'k': rc['k'], 'dof': rc['dof'], 'chi2': round(rc['chi2'], 3),
                            'chi2_dof': round(rc['chi2']/rc['dof'], 3), 'max17': round(rc['max17'], 4),
                            'max_pull': f"{NAMES17[wp]}({rc['pulls'][wp]:+.2f}s)", 'phys': rc['phys']})

    # Leave-one-lock-out sensitivity around clean 0p core (M2=5*phi^3, xiu=14, c25=lam6/10, ph=(-16,9,7)*pi/30)
    base_0p = (FIVE_PHI3, 14.0, LAM38_P6/10.0, -16/30, 9/30)
    _, m17_b, _, pulls_b, _, _, _ = eval_5p_phys(ts, B0s, Msss, tgt_16, *base_0p)
    chi2_b = float(np.sum(pulls_b**2))
    lolo = [{'released': 'NONE (0p base)', 'chi2': round(chi2_b, 2), 'max17': round(m17_b, 4),
             'val': '(-16,9,7)pi/30, B=10, 5phi^3, 14'}]
    for lbl, idx, v0, bnds in [
        ('release_au_pi', 3, base_0p[3], (-0.7, -0.3)),
        ('release_ad_pi', 4, base_0p[4], (0.1, 0.5)),
        ('release_c25',   2, base_0p[2], (0.4, 0.7)),
        ('release_M2',    0, base_0p[0], (18.0, 24.0)),
        ('release_xiu',   1, base_0p[1], (10.0, 20.0)),
    ]:
        def rv_r(pv, i=idx):
            args = list(base_0p); args[i] = float(pv[0])
            return eval_5p_phys(ts, B0s, Msss, tgt_16, *args)[3]
        opt = least_squares(rv_r, [v0], bounds=([bnds[0]], [bnds[1]]), max_nfev=60)
        args = list(base_0p); args[idx] = float(opt.x[0])
        c2, m17_r, _, pr, _, _, _ = eval_5p_phys(ts, B0s, Msss, tgt_16, *args)
        lolo.append({'released': lbl, 'chi2': round(c2, 2), 'max17': round(m17_r, 4), 'val': round(float(opt.x[0]), 6)})

    return {'worker': 'w5', 'time': round(time.time()-t0, 2), 'master_rows': master_rows, 'leave_one_lock_out': lolo}

# ==============================================================================
# WORKER 6: Mode k=8 vs Canonical G10_18@v0 vs No-G10 (cd=0) across 5p -> 0p
# ==============================================================================
def w6_canonical_operator_vs_mode8_vs_noG10_at_4p_to_0p():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx(('38', '25', '18'))
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    Mek18 = -B0s['18'] @ la.pinv(Msss['18']) @ B0s['18'].conj().T
    Uk18, sv18, _ = la.svd(Mek18)
    G20_18 = (Uk18*(1.0/np.maximum(sv18, 1e-120)**2)) @ Uk18.conj().T
    G10_18 = la.pinvh(0.5*(G20_18[:10,:10] + G20_18[:10,:10].conj().T))

    def eval_variant(M2, xiu, c25, au_pi, ad_pi, kind):
        M1 = (PHI_GOLD**2)*(M2**2); B = LAM38_P6/c25; tb = math.pi
        rn = neu_solve_from_basis(B0s, Msss, {'38':1.0, '25': c25})
        U10, Unu, r21, _ = rn; v0 = U10[:, 0]
        if kind == 'mode8':
            cd = -1.0 / M1
            vd = v0 + cd*U10[:, 8]; vd /= la.norm(vd)
        elif kind == 'G10_18':
            w = G10_18 @ v0; w -= np.vdot(v0, w)*v0; w /= la.norm(w)
            idx_m = int(np.argmax(np.abs(w))); w *= np.conj(w[idx_m])/abs(w[idx_m])
            cd = -1.0 / M1
            vd = v0 + cd*w; vd /= la.norm(vd)
        else:  # noG10
            vd = v0
        U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
        D5 = np.tensordot(vd, ts['TD'], (0, 0)); L5 = np.tensordot(v0, ts['TL'], (0, 0))
        s10 = np.array([1.0/M1, 1.0/M2, 1.0]); sdc = np.array([c25, 1.0/B, B])
        a3 = [au_pi*math.pi, ad_pi*math.pi, (-au_pi-ad_pi)*math.pi]
        Uc = (s10[:,None]*s10[None,:])*(U5[:3,:3] - xiu*np.exp(1j*a3[0])*U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3])
        Dc = (s10[:,None]*sdc[None,:])*(D5[:3,:3] - np.exp(1j*a3[1])*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3])
        Lc = s10[:,None]*(L5[:3,:3] - np.exp(1j*a3[2])*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3])
        _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt_16, tb)
        m17, _ = score17(f16, dck, NUFIT24['d_ckm'])
        dt = math.log(dck/NUFIT24['d_ckm']) if dck > 5 else -5.0-(5-dck)/50
        pulls = np.append(np.log(np.maximum(pr16/tgt_16, 1e-12))/SIGMA17_PDG[:16], dt/SIGMA17_PDG[16])
        return float(np.sum(pulls**2)), m17

    rows = []
    rungs = [
        ('5p', [21.19, 13.98, 0.5355, -0.521, 0.303], [15,8,0.4,-0.7,0.1], [30,22,0.7,-0.3,0.5], lambda p: tuple(p)),
        ('4p (M2=5phi3)', [13.98, 0.5355, -0.521, 0.303], [8,0.4,-0.7,0.1], [22,0.7,-0.3,0.5], lambda p: (FIVE_PHI3, p[0], p[1], p[2], p[3])),
        ('3p (+xiu=14)', [0.5355, -0.521, 0.303], [0.4,-0.7,0.1], [0.7,-0.3,0.5], lambda p: (FIVE_PHI3, 14.0, p[0], p[1], p[2])),
        ('2p (+c25=lam6/10)', [-0.521, 0.303], [-0.7,0.1], [-0.3,0.5], lambda p: (FIVE_PHI3, 14.0, LAM38_P6/10, p[0], p[1])),
        ('2p (+c25=15/28)', [-0.521, 0.303], [-0.7,0.1], [-0.3,0.5], lambda p: (FIVE_PHI3, 14.0, 15/28, p[0], p[1])),
    ]
    for rnm, p0, lo, hi, upk in rungs:
        rec = {'rung': rnm, 'k': len(p0)}
        for kd in ('mode8', 'G10_18', 'noG10'):
            def rv(pv, u=upk, k=kd):
                args = u(pv)
                # return 1-element vector? no return pulls cleanly:
                M1 = (PHI_GOLD**2)*(args[0]**2); B = LAM38_P6/args[2]; rn = neu_solve_from_basis(B0s, Msss, {'38':1., '25': args[2]})
                v0 = rn[0][:,0]
                if k == 'mode8': vd = v0 + (-1.0/M1)*rn[0][:,8]; vd /= la.norm(vd)
                elif k == 'G10_18':
                    w = G10_18@v0; w -= np.vdot(v0,w)*v0; w /= la.norm(w); im = int(np.argmax(np.abs(w))); w *= np.conj(w[im])/abs(w[im])
                    vd = v0 + (-1.0/M1)*w; vd /= la.norm(vd)
                else: vd = v0
                U5 = np.tensordot(np.conj(v0), ts['TU'], (0,0)); D5 = np.tensordot(vd, ts['TD'], (0,0)); L5 = np.tensordot(v0, ts['TL'], (0,0))
                s10 = np.array([1/M1, 1/args[0], 1.]); sdc = np.array([args[2], 1/B, B]); a3 = [args[3]*math.pi, args[4]*math.pi, (-args[3]-args[4])*math.pi]
                Uc = (s10[:,None]*s10[None,:])*(U5[:3,:3] - args[1]*np.exp(1j*a3[0])*U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3])
                Dc = (s10[:,None]*sdc[None,:])*(D5[:3,:3] - np.exp(1j*a3[1])*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3])
                Lc = s10[:,None]*(L5[:3,:3] - np.exp(1j*a3[2])*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3])
                _, f16, pr16, dck, _ = eval_from_mats(Uc, Dc, Lc, rn[1], rn[2], tgt_16, math.pi)
                dt = math.log(dck/NUFIT24['d_ckm']) if dck > 5 else -5.0-(5-dck)/50
                return np.append(np.log(np.maximum(pr16/tgt_16, 1e-12))/SIGMA17_PDG[:16], dt/SIGMA17_PDG[16])
            opt = least_squares(rv, p0, bounds=(lo, hi), max_nfev=240)
            c2, m17 = eval_variant(*upk(opt.x), kd)
            rec[f'{kd}_chi2'] = round(c2, 2); rec[f'{kd}_max17'] = round(m17, 4)
        rows.append(rec)
    return {'worker': 'w6', 'time': round(time.time()-t0, 2), 'rows': rows}

# ==============================================================================
# WORKER 7: Single-Scale Backward RGE M_t Audit (4p -> 3p -> 2p -> 1p -> 0p)
# ==============================================================================
def w7_single_scale_M_t_absolute_audit_4p_to_0p():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, (g1_16, g2_16, g3_16, lam_16, yt_16) = get_sm_3L_Mt(1e16, True)
    _, mMt_ref, _ = compute_msbar_at_MZ_Mt()
    V_ref = _ckm_pdg(NUFIT24['Vus'], NUFIT24['Vcb'], NUFIT24['Vub'], math.radians(NUFIT24['d_ckm']))
    vtd_vts_ref = float(abs(V_ref[2, 0]) / abs(V_ref[2, 1]))

    # Find top 0p & 1p clean phase candidates locally (fast)
    ph_pool = [p for p in build_clean_phase_pool((10, 12, 15, 16, 18, 20, 24, 25, 30, 48, 60))
               if abs(p[1] + 0.520) <= 0.025 and abs(p[2] - 0.303) <= 0.03]
    c_B10 = LAM38_P6 / 10.0
    cache = make_c25_cache(ts, B0s, Msss, [c_B10, 15/28])

    best_0p_b10 = min((eval_cached_0p(cache[c_B10], FIVE_PHI3, 14.0, c_B10, p[1], p[2], tgt_16)[0], p) for p in ph_pool)[1]
    best_0p_1528 = min((eval_cached_0p(cache[15/28], FIVE_PHI3, 14.0, 15/28, p[1], p[2], tgt_16)[0], p) for p in ph_pool)[1]

    # Fit 4p, 3p, 2p_B10, 2p_1528, 1p
    r4 = least_squares(lambda pv: eval_5p_phys(ts, B0s, Msss, tgt_16, FIVE_PHI3, pv[0], pv[1], pv[2], pv[3])[3],
                       [13.98, 0.5355, -0.521, 0.303], bounds=([8,0.4,-0.7,0.1],[22,0.7,-0.3,0.5]), max_nfev=300)
    r3 = least_squares(lambda pv: eval_5p_phys(ts, B0s, Msss, tgt_16, FIVE_PHI3, 14.0, pv[0], pv[1], pv[2])[3],
                       [0.5355, -0.521, 0.303], bounds=([0.4,-0.7,0.1],[0.7,-0.3,0.5]), max_nfev=250)
    r2_b10 = least_squares(lambda pv: eval_5p_phys(ts, B0s, Msss, tgt_16, FIVE_PHI3, 14.0, c_B10, pv[0], pv[1])[3],
                           [-0.521, 0.303], bounds=([-0.7,0.1],[-0.3,0.5]), max_nfev=200)
    r2_1528 = least_squares(lambda pv: eval_5p_phys(ts, B0s, Msss, tgt_16, FIVE_PHI3, 14.0, 15/28, pv[0], pv[1])[3],
                            [-0.521, 0.303], bounds=([-0.7,0.1],[-0.3,0.5]), max_nfev=200)
    r1 = least_squares(lambda pv: eval_5p_phys(ts, B0s, Msss, tgt_16, FIVE_PHI3, 14.0, pv[0], best_0p_b10[1], best_0p_b10[2])[3],
                       [c_B10], bounds=([0.45],[0.65]), max_nfev=50)

    models = [
        ('4p_gold (M2=5phi3)', 4, (FIVE_PHI3, float(r4.x[0]), float(r4.x[1]), float(r4.x[2]), float(r4.x[3]))),
        ('3p_gold (+xiu=14)', 3, (FIVE_PHI3, 14.0, float(r3.x[0]), float(r3.x[1]), float(r3.x[2]))),
        ('2p_B10 (+B=10)', 2, (FIVE_PHI3, 14.0, c_B10, float(r2_b10.x[0]), float(r2_b10.x[1]))),
        ('2p_1528 (+c25=15/28)', 2, (FIVE_PHI3, 14.0, 15/28, float(r2_1528.x[0]), float(r2_1528.x[1]))),
        (f'1p_gold ({best_0p_b10[0]})', 1, (FIVE_PHI3, 14.0, float(r1.x[0]), best_0p_b10[1], best_0p_b10[2])),
        (f'0p_B10 ({best_0p_b10[0]})', 0, (FIVE_PHI3, 14.0, c_B10, best_0p_b10[1], best_0p_b10[2])),
        (f'0p_1528 ({best_0p_1528[0]})', 0, (FIVE_PHI3, 14.0, 15/28, best_0p_1528[1], best_0p_1528[2])),
    ]

    reports = []
    for name, k, (M2, xiu, c25, au_pi, ad_pi) in models:
        M1 = (PHI_GOLD**2)*(M2**2); B = LAM38_P6/c25; cd = -1.0/M1
        rn = neu_solve_from_basis(B0s, Msss, {'38':1.0, '25': c25})
        U10, Unu, r21, evn = rn; v0 = U10[:, 0]
        vd = v0 + cd*U10[:, 8]; vd /= la.norm(vd)
        U5 = np.tensordot(np.conj(v0), ts['TU'], (0,0)); D5 = np.tensordot(vd, ts['TD'], (0,0)); L5 = np.tensordot(v0, ts['TL'], (0,0))
        s10 = np.array([1/M1, 1/M2, 1.]); sdc = np.array([c25, 1/B, B]); a3 = [au_pi*math.pi, ad_pi*math.pi, (-au_pi-ad_pi)*math.pi]
        Uc = (s10[:,None]*s10[None,:])*(U5[:3,:3] - xiu*np.exp(1j*a3[0])*U5[:3,3:5]@la.inv(U5[3:5,3:5])@U5[3:5,:3])
        Dc = (s10[:,None]*sdc[None,:])*(D5[:3,:3] - np.exp(1j*a3[1])*D5[:3,3:]@la.pinv(D5[3:,3:])@D5[3:,:3])
        Lc = s10[:,None]*(L5[:3,:3] - np.exp(1j*a3[2])*L5[:3,3:]@la.pinv(L5[3:,3:])@L5[3:,:3])

        sc_all = yt_16 / (la.svd(Uc, compute_uv=False)[0] * math.pi)
        Yu_uv, Yd_uv, Ye_uv = Uc * math.pi * sc_all, Dc * sc_all, (Lc * sc_all).conj().T
        scale_eV2 = NUFIT24['dm2_31'] / max(1e-30, evn[2] - evn[0])
        mnu_eV = np.sqrt(np.maximum(0.0, evn * scale_eV2))
        kap_uv = Unu.conj() @ np.diag(mnu_eV) @ Unu.conj().T

        _, _, _, Yu_Mt, Yd_Mt, Ye_Mt, kap_Mt, _ = _run_sm_rge(
            g1_16, g2_16, g3_16, Yu_uv, Yd_uv, Ye_uv, kap_uv, 1e16, MT_POLE, True, 220, lam_16
        )
        pr16_uv = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt_16, math.pi)[2]
        pr_Mt = _extract_tgt(Yu_Mt, Yd_Mt, Ye_Mt, kap_Mt, VEW_VAL, VEW_VAL)
        ref_r = np.array([mMt_ref['c']/mMt_ref['u'], mMt_ref['t']/mMt_ref['c'], mMt_ref['s']/mMt_ref['d'], mMt_ref['b']/mMt_ref['s'],
                          mMt_ref['mu']/mMt_ref['e'], mMt_ref['tau']/mMt_ref['mu'], mMt_ref['b']/mMt_ref['t'], mMt_ref['tau']/mMt_ref['b'],
                          NUFIT24['Vus'], NUFIT24['Vcb'], NUFIT24['Vub'], NUFIT24['J'],
                          NUFIT24['s2_12'], NUFIT24['s2_23'], NUFIT24['s2_13'], NUFIT24['dm2_21']/NUFIT24['dm2_31']])
        rge_chk = float(np.max(np.abs((pr_Mt / ref_r) / (pr16_uv / tgt_16) - 1.0)))
        assert rge_chk < 0.005, (name, rge_chk)

        eu, Uu_m = np.linalg.eigh(0.5*(Yu_Mt@Yu_Mt.conj().T+(Yu_Mt@Yu_Mt.conj().T).conj().T))
        ed, Ud_m = np.linalg.eigh(0.5*(Yd_Mt@Yd_Mt.conj().T+(Yd_Mt@Yd_Mt.conj().T).conj().T))
        el = np.linalg.eigvalsh(0.5*(Ye_Mt@Ye_Mt.conj().T+(Ye_Mt@Ye_Mt.conj().T).conj().T))
        mU = np.sqrt(np.maximum(eu, 0.))*VEW_VAL*1000.; mD = np.sqrt(np.maximum(ed, 0.))*VEW_VAL*1000.; mL = np.sqrt(np.maximum(el, 0.))*VEW_VAL*1000.
        V_Mt = Uu_m.conj().T @ Ud_m
        vtd_vts = float(abs(V_Mt[2,0])/abs(V_Mt[2,1]))

        abs_pcts = {q: round((float(mv)/float(mMt_ref[q]) - 1)*100, 3) for q, mv in
                    [('u',mU[0]),('c',mU[1]),('t',mU[2]),('d',mD[0]),('s',mD[1]),('b',mD[2]),('e',mL[0]),('mu',mL[1]),('tau',mL[2])]}
        comp_pcts = {
            't/u': round((mU[2]/mU[0]/(mMt_ref['t']/mMt_ref['u'])-1)*100, 3),
            'b/d': round((mD[2]/mD[0]/(mMt_ref['b']/mMt_ref['d'])-1)*100, 3),
            'tau/e': round((mL[2]/mL[0]/(mMt_ref['tau']/mMt_ref['e'])-1)*100, 3),
            't/e': round((mU[2]/mL[0]/(mMt_ref['t']/mMt_ref['e'])-1)*100, 3),
            'c/s': round((mU[1]/mD[1]/(mMt_ref['c']/mMt_ref['s'])-1)*100, 3),
            '|Vtd/Vts|': round((vtd_vts/vtd_vts_ref - 1)*100, 3),
        }
        chi2, m17, _, pulls, _, _, _ = eval_5p_phys(ts, B0s, Msss, tgt_16, M2, xiu, c25, au_pi, ad_pi)
        dof = max(1, 17 - k)
        wp = int(np.argmax(np.abs(pulls)))
        reports.append({
            'model': name, 'k': k, 'dof': dof, 'chi2': round(chi2, 3), 'chi2_dof': round(chi2/dof, 3),
            'max17': round(m17, 4), 'max_pull': f"{NAMES17[wp]}({pulls[wp]:+.2f}s)",
            'max_abs_mass_pct': round(max(abs(v) for v in abs_pcts.values()), 3),
            'max_compound_pct': round(max(abs(v) for v in comp_pcts.values()), 3),
            'abs_pcts': abs_pcts, 'comp_pcts': comp_pcts,
            'params': {'M2': round(M2, 5), 'xiu': round(xiu, 5), 'c25': round(c25, 5), 'au_pi': round(au_pi, 5), 'ad_pi': round(ad_pi, 5)},
        })
    return {'worker': 'w7', 'time': round(time.time()-t0, 2), 'reports': reports}

# ==============================================================================
# WORKER 8: Fake-Universe Null Controls for 4p -> 3p -> 2p -> 1p -> 0p
# ==============================================================================
def w8_null_control_4p_3p_2p_1p_0p():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx()
    tgt_16, _ = get_sm_3L_Mt(1e16, True)
    ph_pool = [p for p in build_clean_phase_pool((10, 12, 15, 16, 18, 20, 24, 25, 30, 48, 60))
               if abs(p[1] + 0.520) <= 0.025 and abs(p[2] - 0.303) <= 0.03]
    c_B10 = LAM38_P6 / 10.0
    cache_b10 = make_c25_cache(ts, B0s, Msss, [c_B10])[c_B10]
    best_ph = min((eval_cached_0p(cache_b10, FIVE_PHI3, 14.0, c_B10, p[1], p[2], tgt_16)[0], p) for p in ph_pool)[1]
    rng = np.random.default_rng(2060)

    def fit_target(tgt_u, dck_u):
        def ev(M2, xiu, c25, au, ad):
            M1 = (PHI_GOLD**2)*(M2**2); B = LAM38_P6/c25; rn = neu_solve_from_basis(B0s, Msss, {'38':1., '25': c25})
            ex9 = [-math.log(M1)/LN38_EXACT, -math.log(M2)/LN38_EXACT, math.log(c25)/LN38_EXACT,
                   -math.log(B)/LN38_EXACT, math.log(B)/LN38_EXACT, math.log(xiu)/LN38_EXACT, 0., 0., math.log(math.pi)/LN38_EXACT]
            _, f16, pr16, dck, _ = eval_exps(ts, rn, ex9, [au*math.pi, ad*math.pi, (-au-ad)*math.pi], tgt_u, (8, -1/M1, 0.))
            dt = math.log(dck/dck_u) if dck > 5 else -5.0-(5-dck)/50
            return np.append(np.log(np.maximum(pr16/tgt_u, 1e-12))/SIGMA17_PDG[:16], dt/SIGMA17_PDG[16])
        r4 = least_squares(lambda p: ev(FIVE_PHI3, p[0], p[1], p[2], p[3]), [13.98, 0.5355, -0.521, 0.303],
                           bounds=([6,0.35,-0.9,-0.5],[25,0.75,0.0,0.8]), max_nfev=160)
        r3 = least_squares(lambda p: ev(FIVE_PHI3, 14.0, p[0], p[1], p[2]), [0.5355, -0.521, 0.303],
                           bounds=([0.35,-0.9,-0.5],[0.75,0.0,0.8]), max_nfev=150)
        r2 = least_squares(lambda p: ev(FIVE_PHI3, 14.0, c_B10, p[0], p[1]), [-0.521, 0.303],
                           bounds=([-0.9,-0.5],[0.0,0.8]), max_nfev=120)
        r1 = least_squares(lambda p: ev(FIVE_PHI3, 14.0, p[0], best_ph[1], best_ph[2]), [c_B10],
                           bounds=([0.35],[0.75]), max_nfev=40)
        c0 = float(np.sum(ev(FIVE_PHI3, 14.0, c_B10, best_ph[1], best_ph[2])**2))
        return {'4p': round(float(np.sum(r4.fun**2)), 2), '3p': round(float(np.sum(r3.fun**2)), 2),
                '2p': round(float(np.sum(r2.fun**2)), 2), '1p': round(float(np.sum(r1.fun**2)), 2),
                '0p': round(c0, 2)}

    summary = {'0p_formula': f'M2=5phi3, xiu=14, c25=lam6/10, ph={best_ph[0]}',
               'nature': fit_target(tgt_16, NUFIT24['d_ckm'])}
    for btag, amp in [('fake_pm15pct', 0.15), ('fake_pm30pct', 0.30)]:
        trials_fit = []
        trials_0p = []
        for idx in range(50):
            m = np.exp(rng.uniform(-amp, amp, size=17))
            tgt_u, dck_u = tgt_16 * m[:16], float(NUFIT24['d_ckm'] * m[16])
            c0, m17_0, _, _, _ = eval_cached_0p(cache_b10, FIVE_PHI3, 14.0, c_B10, best_ph[1], best_ph[2], tgt_u, dck_u)
            trials_0p.append((round(c0, 2), round(m17_0, 4)))
            if idx < 6:
                trials_fit.append(fit_target(tgt_u, dck_u))
        c0_vals = [t[0] for t in trials_0p]; m0_vals = [t[1] for t in trials_0p]
        summary[btag] = {
            **{k: [round(min(t[k] for t in trials_fit), 2),
                   round(float(np.median([t[k] for t in trials_fit])), 2),
                   round(max(t[k] for t in trials_fit), 2)] for k in ('4p', '3p', '2p', '1p')},
            '0p_50trials_chi2_min_med_max': [min(c0_vals), round(float(np.median(c0_vals)), 2), max(c0_vals)],
            '0p_50trials_max17_min_med': [min(m0_vals), round(float(np.median(m0_vals)), 4)],
        }
    return {'worker': 'w8', 'time': round(time.time()-t0, 2), 'summary': summary}

# ==============================================================================
# MAIN: Run all 8 workers across 8 P-cores
# ==============================================================================
def main():
    t0 = time.time()
    workers = [
        w1_5p_covariance_and_4p_single_locks,
        w2_4p_to_3p_and_2p_scale_locks,
        w3_systematic_phase_sweep_3p_1p_0p,
        w4_fast_exhaustive_0p_and_1p_equation_hunt,
        w5_single_master_parameter_unification_and_tension_diagnostics,
        w6_canonical_operator_vs_mode8_vs_noG10_at_4p_to_0p,
        w7_single_scale_M_t_absolute_audit_4p_to_0p,
        w8_null_control_4p_3p_2p_1p_0p,
    ]
    out = {}
    with ProcessPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(fn): fn.__name__ for fn in workers}
        for fut in as_completed(futs):
            res = fut.result()
            out[res['worker']] = res

    print(f"RUN 2060 COMPLETED IN {time.time() - t0:.2f}s")
    for k in sorted(out.keys()):
        print("=" * 80)
        print(f"=== {k} ({out[k]['time']}s) ===")
        print(json.dumps(out[k], indent=2))

if __name__ == '__main__':
    main()
