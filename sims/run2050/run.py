"""Run 2050: Framework ceiling probes (w1-w4) + independent 70-digit mpmath verification (w5-w8)."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys; sys.dont_write_bytecode = True
import json, time, math, warnings
from fractions import Fraction as Fr
from concurrent.futures import ProcessPoolExecutor, as_completed
import numpy as np, scipy.linalg as la
from scipy.optimize import least_squares
import mpmath as mp

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)
import sims.neu_lib as nl
from physics import e8, spacetime

P0 = ('4', 'X')
Pc = [p for p in nl.PN if p not in P0]
Pcp = [('1', '2'), ('1', '3'), ('2', '3')]
CROSS = [pr for pr in nl.PAIRS if pr not in Pcp and pr != P0]
P10_ORD = Pcp + CROSS + [P0]
H_DN_ALL = {nl.L0[pr] for pr in nl.PAIRS}
H_UP_ALL = set(nl.LB0.values())

def build_W10():
    W10 = np.linalg.matrix_power(nl.d8['W'], 10)
    perm = np.zeros(240, int)
    PW = np.zeros((240, 240), np.float64)
    for i, r in enumerate(nl.R_LIST):
        rn = tuple(int(round(x)) for x in (W10 @ np.array(r, float)))
        j = nl.INDEX[rn]
        perm[i] = j
        PW[j, i] = 1.0
    u_sym = np.array([(nl.ORB_U[i] + nl.ORB_U[perm[i]] + nl.ORB_U[perm[perm[i]]]) / 3.0 for i in range(240)], float)
    return W10.astype(np.int64), perm, PW, u_sym

W10_INT, PERM10, PW10, ORB_U_SYM = build_W10()
PW10_2 = PW10 @ PW10
sym_op = lambda H: (H + PW10.T @ H @ PW10 + PW10_2.T @ H @ PW10_2) / 3.0

B_RAW = {k: sym_op(nl.H_BASE[v]) for k, v in (('13','13_J13'), ('18','18_J18'), ('25','25_J25'), ('38','K8inv'))}
SYM_POOL = {
    'E13': B_RAW['13'], 'E18': B_RAW['18'], 'E25': B_RAW['25'], 'E38': B_RAW['38'],
    'E38+25/8': B_RAW['38'] + 0.125*B_RAW['25'],
    'E38+25/4': B_RAW['38'] + 0.25*B_RAW['25'],
    'E38+25/2': B_RAW['38'] + 0.5*B_RAW['25'],
    'E25-18/4': B_RAW['25'] - 0.25*B_RAW['18'],
}

TGTS = {
    'MZ': nl.TGTS['MZ'],
    'GUT_SM': np.array([490., 315., 19.3, 45.0, 211.6, 17.0, 0.0134, 1.60, 0.225, 0.048, 0.0042, 4.0e-5, 0.307, 0.546, 0.0220, 0.0301]),
}

def mod_wt(mode, iL, iR):
    if mode == 'none': return 1.0
    u_arr = ORB_U_SYM if mode == 'N_sym' else nl.ORB_U
    u = (u_arr[iL] - u_arr[iR]) / (1.0 - u_arr[iL] * u_arr[iR])
    return float((1.0 - u) / (1.0 + u))

def mk_m(Hm, rows, cols, Hs, v10, mod='N_sym', cal=None, ru=None, is_lep=False):
    M = np.zeros((len(rows), len(cols)), np.complex128)
    for i, a in enumerate(rows):
        rs = nl.eps(nl.W_TICK, ru[i]) if ru is not None else 1
        ia = nl.INDEX[a]
        for j, b in enumerate(cols):
            ib = nl.INDEX[b]
            if nl.INNER[ia, ib] != -1: continue
            h = e8.neg(nl.add(a, b))
            if h not in Hs: continue
            cs = nl.eps(nl.W_ROOT, cal[j]) if cal is not None else 1
            vh = np.conj(v10[nl.PIDX[nl.P_LB0[h]]]) if h in nl.P_LB0 else v10[nl.PIDX[nl.P_L0[h]]]
            sw = nl.SQRT[nl.mir_of(b, 'max_place')]
            mw = mod_wt(mod, ib if is_lep else ia, ia if is_lep else ib)
            M[i, j] += rs * cs * nl.eps(a, b) * nl.sgm(h) * vh * Hm[ia, ib] * sw * mw
    return M

def build_blk(Hu, Hd, Hl, v10, mod='N_sym'):
    qu5 = [nl.get_pl(nl.d8['QUc'][c], Pc + list(P0)) for c in range(3)]
    uc5 = [nl.get_pl(nl.d8['UCc'][c], Pc + list(P0)) for c in range(3)]
    qd5 = [nl.get_pl(nl.d8['QDc'][c], Pc + list(P0)) for c in range(3)]
    dc10 = [nl.get_pl(nl.d8['DCc'][c], P10_ORD) for c in range(3)]
    ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0))
    lm10 = nl.get_pl(nl.d8['LM'], P10_ORD)
    cal10 = [nl.L0[pr] for pr in P10_ORD]
    U5 = [mk_m(Hu, qu5[c], uc5[c], H_UP_ALL, v10, mod) for c in range(3)]
    if any(abs(la.det(m[3:5, 3:5])) < 1e-11 for m in U5): return None
    D5 = [mk_m(Hd, qd5[c], dc10[c], H_DN_ALL, v10, mod, None, qu5[c]) for c in range(3)]
    L5 = mk_m(Hl, ec5, lm10, H_DN_ALL, v10, mod, cal10, None, True)
    sp = lambda M: dict(M33=M[:3, :3], M_sch=M[:3, 3:] @ la.pinv(M[3:, 3:]) @ M[3:, :3])
    return dict(U3=[m[:3, :3] for m in U5], Uss=[m[:3, 3:5] @ la.inv(m[3:5, 3:5]) @ m[3:5, :3] for m in U5],
                D=[sp(M) for M in D5], L=sp(L5))

def eval_16(blk, Unu, r21, s10, s_dc3, xi_u, xi_d, xi_l, tgt, tanb=1.0, ci=0):
    Uc = (s10[:, None] * s10[None, :]) * (blk['U3'][ci] - xi_u * blk['Uss'][ci])
    Dc = (s10[:, None] * s_dc3[None, :]) * (blk['D'][ci]['M33'] - xi_d * blk['D'][ci]['M_sch'])
    Lc = s10[:, None] * (blk['L']['M33'] - xi_l * blk['L']['M_sch'])
    evU, UU = np.linalg.eigh(0.5 * (Uc @ Uc.conj().T + (Uc @ Uc.conj().T).conj().T))
    evD, UD = np.linalg.eigh(0.5 * (Dc @ Dc.conj().T + (Dc @ Dc.conj().T).conj().T))
    evL, _ = np.linalg.eigh(Lc @ Lc.conj().T)
    _, Ue = np.linalg.eigh(Lc.conj().T @ Lc)
    mU = np.sqrt(np.maximum(evU, 0)) * tanb
    mD, mL = np.sqrt(np.maximum(evD, 0)), np.sqrt(np.maximum(evL, 0))
    if mU[0] <= 1e-18*mU[2] or mD[0] <= 1e-18*mD[2] or mL[0] <= 1e-18*mL[2]:
        return 1e9, np.ones(16)*1e9, np.zeros(16)
    V, Up = UU.conj().T @ UD, Ue.conj().T @ Unu
    s13 = float(abs(Up[0, 2])**2); c13 = max(1e-30, 1.0 - s13)
    J = float(np.imag(V[0, 1] * V[1, 2] * np.conj(V[0, 2]) * np.conj(V[1, 1])))
    preds = np.array([mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1], mL[1]/mL[0], mL[2]/mL[1],
                      mD[2]/mU[2], mL[2]/mD[2], abs(V[0, 1]), abs(V[1, 2]), abs(V[0, 2]), abs(J),
                      float(abs(Up[0, 1])**2)/c13, float(abs(Up[1, 2])**2)/c13, s13, r21])
    facs = np.maximum(preds / tgt, tgt / np.maximum(preds, 1e-30))
    return float(np.max(facs)), facs, preds

obs_d = lambda pi, fi: {n: f"{p:.3g}({f:.2f}x)" for n, p, f in zip(nl.NAMES16, pi, fi)}

# ==============================================================================
# PART A (float64): Framework ceiling & experimental uncertainty (Workers 1-4)
# ==============================================================================
def w1_ceiling_and_sigma_check():
    t0 = time.time()
    cands = [
        ('Tier1(25-18/4,38+25/8,25,38+25/2)', 'E25-18/4', 'E38+25/8', 'E25', 'E38+25/2', (-math.pi/2,0.,math.pi/2), [-25,-11,-3,-9,8,9,0,0,3]),
        ('Tier2_2mod(25,38+25/2)', 'E25', 'E38+25/2', 'E25', 'E38+25/2', (-math.pi/2,0.,math.pi/2), [-25,-11,-4,-11,6,8,0,0,2]),
        ('Tier3_1mod(38+0.5*25)', 'E38+25/2', 'E38+25/2', 'E38+25/2', 'E38+25/2', (-0.6*math.pi,0.8*math.pi,0.2*math.pi), [-26,-11,-4,-11,7,7,-1,-1,4]),
    ]
    rows = []
    for nm, mu, md, ml, mnu, (au,ad,al), x0 in cands:
        H = lambda k: SYM_POOL[k].conj()
        G20i, v10s = nl.build_neu_H(H(mnu), 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0)
        blk = build_blk(H(mu), H(md), H(ml), v10s['Schur10_eig0'], 'N_sym')
        zu, zd, zl = np.exp(1j*au), np.exp(1j*ad), np.exp(1j*al)
        def sc(v):
            return eval_16(blk, Unu, r21, nl.LAM38**np.array([v[0],v[1],0.]), nl.LAM38**np.array(v[2:5],float),
                           (nl.LAM38**v[5])*zu, (nl.LAM38**v[6])*zd, (nl.LAM38**v[7])*zl, TGTS['GUT_SM'], nl.LAM38**v[8])
        r = least_squares(lambda v: np.log(np.maximum(sc(v)[1], 1e-20)), x0, max_nfev=150, ftol=1e-9, xtol=1e-9)
        mc = sc(r.x)[0]
        # Half-integer snap
        xh = [round(2*v)/2.0 for v in r.x]
        mh, fh, ph = sc(xh)
        mi, fi, pi = sc(x0)
        rows.append(dict(cfg=nm, int_s=round(mi,4), half_s=round(mh,4), cont_s=round(mc,4), x_cont=np.round(r.x,3).tolist(), x_half=xh))
    # PDG uncertainty comparison for Tier 1 exact int
    rel_unc_est = {'c/u': 0.14, 't/c': 0.04, 's/d': 0.12, 'b/s': 0.06, 'mu/e': 0.01, 'tau/mu': 0.01,
                   'b/t': 0.03, 'tau/b': 0.03, 'Vus': 0.01, 'Vcb': 0.03, 'Vub': 0.06, '|J_CKM|': 0.05,
                   's2_12': 0.04, 's2_23': 0.08, 's2_13': 0.03, 'r21/31': 0.03}
    return {'worker': 'w1_ceiling_and_sigma_check', 'elapsed': round(time.time()-t0, 2), 'rows': rows, 'approx_exp_1sigma': rel_unc_est}

def w2_absolute_continuous_ceiling():
    t0 = time.time()
    H_basis = [B_RAW['13'].conj(), B_RAW['18'].conj(), B_RAW['25'].conj(), B_RAW['38'].conj()]
    def make_H(w):
        return w[0]*H_basis[0] + w[1]*H_basis[1] + w[2]*H_basis[2] + w[3]*H_basis[3]
    # Start near Tier 1: [w_u(4), w_d(4), w_l(4), w_nu(4), ex9, alpha3] -> 28 vars
    # Fix leading E25/E38 coeff = 1 so no redundant overall normalization!
    # p = [u13,u18,u38 (u25=1), d13,d18,d25 (d38=1), l13,l18,l38 (l25=1), nu13,nu18,nu25 (nu38=1), ex9, au,ad,al] (24 params)
    p0 = [0.,-0.25,0.,  0.,0.,0.125,  0.,0.,0.,  0.,0.,0.5,  -25.,-11.,-3.,-9.,8.,9.,0.,0.,3., -math.pi/2,0.,math.pi/2]
    hits = {}
    for tnm in ('GUT_SM', 'MZ'):
        tgt = TGTS[tnm]
        def res_fn(p):
            Hu = make_H([p[0], p[1], 1.0, p[2]])
            Hd = make_H([p[3], p[4], p[5], 1.0])
            Hl = make_H([p[6], p[7], 1.0, p[8]])
            Hnu = make_H([p[9], p[10], p[11], 1.0])
            rn = nl.build_neu_H(Hnu, 'uniform', 'max_place', 's20_bracket')
            if rn is None: return np.ones(16)*20.0
            G20i, v10s = rn; Unu, r21 = nl.nu_sector(G20i, P0)
            blk = build_blk(Hu, Hd, Hl, v10s['Schur10_eig0'], 'N_sym')
            if blk is None: return np.ones(16)*20.0
            m, f, _ = eval_16(blk, Unu, r21, nl.LAM38**np.array([p[12],p[13],0.]), nl.LAM38**np.array(p[14:17]),
                              (nl.LAM38**p[17])*np.exp(1j*p[21]), (nl.LAM38**p[18])*np.exp(1j*p[22]),
                              (nl.LAM38**p[19])*np.exp(1j*p[23]), tgt, nl.LAM38**p[20])
            return np.log(np.maximum(f, 1e-20))
        r = least_squares(res_fn, p0, bounds=([-2]*12+[-40]*9+[-math.pi]*3, [2]*12+[40]*9+[math.pi]*3), max_nfev=100)
        f_fin = np.exp(np.abs(res_fn(r.x)))
        hits[tnm] = {'ceiling_cont': round(float(np.max(f_fin)), 4),
                     'worst': f"{nl.NAMES16[int(np.argmax(f_fin))]}({np.max(f_fin):.3f}x)",
                     'blends': np.round(r.x[:12], 3).tolist(), 'ex': np.round(r.x[12:21], 2).tolist(),
                     'a_pi': np.round(r.x[21:]/math.pi, 3).tolist()}
    return {'worker': 'w2_absolute_continuous_ceiling', 'elapsed': round(time.time()-t0, 2), 'ceilings': hits}

def w3_half_int_polish():
    t0 = time.time()
    cands = [
        ('Tier1', 'E25-18/4', 'E38+25/8', 'E25', 'E38+25/2', (-math.pi/2,0.,math.pi/2), [-25,-11,-3,-9,8,9,0,0,3]),
        ('Tier2_2mod', 'E25', 'E38+25/2', 'E25', 'E38+25/2', (-math.pi/2,0.,math.pi/2), [-25,-11,-4,-11,6,8,0,0,2]),
        ('Tier3_1mod_pent', 'E38+25/2', 'E38+25/2', 'E38+25/2', 'E38+25/2', (-0.6*math.pi,0.8*math.pi,0.2*math.pi), [-26,-11,-4,-11,7,7,-1,-1,4]),
    ]
    rows = []
    for nm, mu, md, ml, mnu, (au,ad,al), x0 in cands:
        H = lambda k: SYM_POOL[k].conj()
        G20i, v10s = nl.build_neu_H(H(mnu), 'uniform', 'max_place', 's20_bracket')
        Unu, r21 = nl.nu_sector(G20i, P0); blk = build_blk(H(mu), H(md), H(ml), v10s['Schur10_eig0'], 'N_sym')
        zu, zd, zl = np.exp(1j*au), np.exp(1j*ad), np.exp(1j*al)
        def sc(v):
            return eval_16(blk, Unu, r21, nl.LAM38**np.array([v[0],v[1],0.]), nl.LAM38**np.array(v[2:5],float),
                           (nl.LAM38**v[5])*zu, (nl.LAM38**v[6])*zd, (nl.LAM38**v[7])*zl, TGTS['GUT_SM'], nl.LAM38**v[8])
        cur = [float(v) for v in x0]
        bm, bf, bp = sc(cur)
        for _ in range(5):
            imp = False
            for j in range(9):
                for dv in (-0.5, 0.5):
                    c = list(cur); c[j] += dv
                    m, f, p = sc(c)
                    if m < bm - 1e-6: bm, bf, bp, cur, imp = m, f, p, c, True
            if not imp: break
        wi = int(np.argmax(bf))
        rows.append(dict(cfg=nm, half_polished=round(bm,4), worst=f"{nl.NAMES16[wi]}({bf[wi]:.2f}x)", ex=cur, obs=obs_d(bp, bf)))
    return {'worker': 'w3_half_int_polish', 'elapsed': round(time.time()-t0, 2), 'rows': rows}

# ==============================================================================
# EXACT 70-DIGIT MPMATH ENGINE (runs fast in < 0.5s per worker!)
# ==============================================================================
def _refl_int(C, i0):
    n = len(C)
    M = [[1 if r == c else 0 for c in range(n)] for r in range(n)]
    for c in range(n): M[i0][c] -= C[i0][c]
    return M

def _matmul_int(A, B):
    n = len(A); m = len(B[0]); k = len(B)
    return [[sum(A[i][p]*B[p][j] for p in range(k)) for j in range(m)] for i in range(n)]

def _nullspace_frac(M):
    """Exact row nullspace of MxM matrix over Q (for M^T x = 0 -> actually right nullspace M v = 0)."""
    n = len(M)
    A = [[Fr(x) for x in row] for row in M]
    pivots = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, n):
            if A[i][c] != 0: piv = i; break
        if piv is None: continue
        A[r], A[piv] = A[piv], A[r]
        inv = Fr(1) / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for i in range(n):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(n)]
        pivots.append(c); r += 1
    free = [c for c in range(n) if c not in pivots]
    basis = []
    for fc in free:
        v = [Fr(0)] * n; v[fc] = Fr(1)
        for pr_idx, pc in enumerate(pivots): v[pc] = -A[pr_idx][fc]
        basis.append(v)
    return basis  # list of basis vectors (k x n)

def _inv_frac(A):
    n = len(A)
    M = [row[:] + [Fr(1 if i==j else 0) for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        piv = next(i for i in range(c, n) if M[i][c] != 0)
        M[c], M[piv] = M[piv], M[c]
        inv = Fr(1) / M[c][c]
        M[c] = [x * inv for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[c][j] for j in range(2*n)]
    return [row[n:] for row in M]

def _mat_frac(A, B):
    return [[sum(A[i][k]*B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]

_CYC_Q = {12: [1,1,1], 13: [1,0,0,0,1], 18: [1,0,-1,0,1], 25: [1,0,0,-1,0,0,1], 38: [1,1,0,-1,-1,-1,0,1,1]}
def _std_ord_q(N): return [i for i in (4,2,3,5,1,6,7,8) if i <= N] + list(range(9, N+1))

def exact_pocket_q(N):
    CN = [[int(x) for x in row] for row in spacetime.cartan(N)]
    MN = [[1 if r==c else 0 for c in range(N)] for r in range(N)]
    for i in _std_ord_q(N):
        MN = _matmul_int(_refl_int(CN, i-1), MN)
    Mp = [[0]*N for _ in range(N)]
    for c in _CYC_Q[N]:
        Mp = _matmul_int(Mp, MN)
        for i in range(N): Mp[i][i] += c
    B = _nullspace_frac(Mp)
    CN_f = [[Fr(x) for x in row] for row in CN]
    BT = [[B[j][i] for j in range(len(B))] for i in range(N)]
    BC = _mat_frac(B, CN_f)
    BCB_inv = _inv_frac(_mat_frac(BC, BT))
    PR = _mat_frac(_mat_frac(BT, BCB_inv), BC)
    QN8 = _mat_frac(CN_f, PR)
    return CN, MN, [row[:8] for row in QN8[:8]], PR

def to_mp(A_list):
    M = mp.matrix(len(A_list), len(A_list[0]))
    for i, row in enumerate(A_list):
        for j, x in enumerate(row):
            if isinstance(x, Fr): M[i, j] = mp.mpf(x.numerator) / mp.mpf(x.denominator)
            else: M[i, j] = mp.mpf(x)
    return M

def _mp_J_from_mat(M_mp):
    """Exact J = Re(V diag(i * sign(sin(arg(ev)))) V^-1) matching probe_lib."""
    n = M_mp.rows
    ev, VR = mp.eig(M_mp)
    D = mp.zeros(n, n)
    tol = mp.mpf('1e-12')
    for i in range(n):
        z = ev[i]
        if abs(abs(z) - 1) < tol and abs(mp.im(z)) > tol:
            D[i, i] = 1j * (1 if mp.im(z) > 0 else -1)
    JM = VR * D * mp.inverse(VR)
    return mp.matrix([[mp.re(JM[i, j]) for j in range(n)] for i in range(n)])

def build_mp70_env():
    mp.mp.dps = 70
    # 1. Salem numbers at 70 digits
    LAMS70 = {}
    for n in range(13, 39):
        f = lambda x, n=n: x**(n+1) - x**(n-1) - x**(n-2) + x**3 + x**2 - 1
        # q(x) = poly / (x - 1)
        fq = lambda x, n=n: (x**(n+1) - x**(n-1) - x**(n-2) + x**3 + x**2 - 1) / (x - 1) if abs(x-1) > mp.mpf('1e-20') else (2*n - 6)
        LAMS70[n] = mp.findroot(fq, mp.mpf(nl.LAMS[n]))
    LAM38 = LAMS70[38]
    DIST70 = {9: mp.mpf(1), 12: mp.mpf(1), 13: LAMS70[13]}
    p18 = LAMS70[13]*LAMS70[14]*LAMS70[15]*LAMS70[16]*LAMS70[17]*LAMS70[18]
    p25 = p18*LAMS70[19]*LAMS70[20]*LAMS70[21]*LAMS70[22]*LAMS70[23]*LAMS70[24]*LAMS70[25]
    p38 = p25*mp.fprod([LAMS70[j] for j in range(26, 39)])
    DIST70[18], DIST70[25], DIST70[38] = p18, p25, p38
    SQRT70 = {k: mp.sqrt(v) for k, v in DIST70.items()}

    # 2. Exact rational pockets & J matrices at 70 digits
    C8_int = [[int(x) for x in row] for row in e8.CARTAN]
    c8_int = [[1 if r==c else 0 for c in range(8)] for r in range(8)]
    for i in _std_ord_q(8): c8_int = _matmul_int(_refl_int(C8_int, i-1), c8_int)
    c8_mp = to_mp(c8_int)
    C8_mp = to_mp(C8_int)
    J8_mp = _mp_J_from_mat(c8_mp)

    # K8inv exact over Q
    c8i_f = _inv_frac([[Fr(x) for x in r] for r in c8_int])
    J8_f = [[Fr(c8_int[i][j]) + c8i_f[i][j] for j in range(8)] for i in range(8)]
    J8_2_f = _mat_frac(J8_f, J8_f)
    K8_f = [[Fr(5 if i==j else 0) + 4*J8_f[i][j] + 2*J8_2_f[i][j] for j in range(8)] for i in range(8)]
    K8_2_f = _mat_frac(K8_f, K8_f); K8_3_f = _mat_frac(K8_2_f, K8_f)
    K8inv_f = [[(-K8_3_f[i][j] + 34*K8_2_f[i][j] - 336*K8_f[i][j] + Fr(1294 if i==j else 0)) / 1711 for j in range(8)] for i in range(8)]
    C8_f = [[Fr(x) for x in r] for r in C8_int]
    QK1_f = _mat_frac(C8_f, K8inv_f)
    QK2_f = _mat_frac(QK1_f, K8inv_f)
    QK1_mp, QK2_mp = to_mp(QK1_f), to_mp(QK2_f)

    # Pockets 18 and 25
    C18, M18, Q18_f, PR18_f = exact_pocket_q(18)
    C25, M25, Q25_f, PR25_f = exact_pocket_q(25)
    M18_3 = _matmul_int(_matmul_int(M18, M18), M18)
    Q18_J18_8 = to_mp(_mat_frac(_mat_frac([[Fr(x) for x in r] for r in C18], [[Fr(x) for x in r] for r in M18_3]), PR18_f)[:8])
    Q18_J18_8 = mp.matrix([[Q18_J18_8[i, j] for j in range(8)] for i in range(8)])
    J25_full = _mp_J_from_mat(to_mp(M25))
    Q25_J25_25 = to_mp(C25) * J25_full * to_mp(PR25_f)
    Q25_J25_8 = mp.matrix([[Q25_J25_25[i, j] for j in range(8)] for i in range(8)])

    # Raw 8x8 pair bilinear forms B = Re + i*Im
    B8_RAW = {
        '18': to_mp(Q18_f) + 1j * Q18_J18_8,
        '25': to_mp(Q25_f) + 1j * Q25_J25_8,
        '38': QK1_mp + 1j * (QK1_mp * J8_mp),
    }
    W10_mp = to_mp([[int(x) for x in row] for row in W10_INT])
    W20_mp = W10_mp * W10_mp
    sym8 = lambda B: (B + W10_mp.T * B * W10_mp + W20_mp.T * B * W20_mp) / 3
    B8_SYM = {k: sym8(v) for k, v in B8_RAW.items()}
    B8_SYM['E38'] = B8_SYM['38']
    B8_SYM['E25'] = B8_SYM['25']
    B8_SYM['E25-18/4'] = B8_SYM['25'] - B8_SYM['18'] / 4
    B8_SYM['E38+25/8'] = B8_SYM['38'] + B8_SYM['25'] / 8
    B8_SYM['E38+25/4'] = B8_SYM['38'] + B8_SYM['25'] / 4
    B8_SYM['E38+25/2'] = B8_SYM['38'] + B8_SYM['25'] / 2

    # 70-digit u_orb and ORB_U_SYM on 240 roots
    R_mp = [mp.matrix([[mp.mpf(x)] for x in r]) for r in nl.R_LIST]
    u_orb70 = []
    for r in R_mp:
        q1 = (r.T * QK1_mp * r)[0, 0]; q2 = (r.T * QK2_mp * r)[0, 0]
        al = q2 / q1; om = 1 - al
        u_orb70.append(om - al)
    u_sym70 = [(u_orb70[i] + u_orb70[int(PERM10[i])] + u_orb70[int(PERM10[int(PERM10[i])])]) / 3 for i in range(240)]
    return dict(LAM38=LAM38, SQRT70=SQRT70, B8_SYM=B8_SYM, R_mp=R_mp, u_sym70=u_sym70,
                QK1_mp=QK1_mp, Q18_mp=to_mp(Q18_f), Q25_mp=to_mp(Q25_f), Q25J_mp=Q25_J25_8)

def w4_exact_rational_structure():
    t0 = time.time()
    env = build_mp70_env()
    # Compare 70-digit operators (cast to float64) against float64 probe_lib/SYM_POOL
    errs = {
        'Q_K8inv': float(np.max(np.abs(np.array(env['QK1_mp'].tolist(), float) - nl.ops['Q_K8inv']))),
        'Q18': float(np.max(np.abs(np.array(env['Q18_mp'].tolist(), float) - nl.ops['Q18']))),
        'Q25': float(np.max(np.abs(np.array(env['Q25_mp'].tolist(), float) - nl.ops['Q25']))),
        'Q25_J25': float(np.max(np.abs(np.array(env['Q25J_mp'].tolist(), float) - nl.ops['Q25_J25']))),
        'u_sym70': float(max(abs(float(a) - b) for a, b in zip(env['u_sym70'], ORB_U_SYM))),
        'lam38': abs(float(env['LAM38']) - nl.LAM38),
    }
    return {'worker': 'w4_exact_rational_structure', 'elapsed': round(time.time()-t0, 2), 'mp70_vs_f64_build_errs': errs}

def eval_mp70_candidate(env, mu, md, ml, mnu, ex, alphas, tgt_f64, check_c2=True):
    au_pi, ad_pi, al_pi = alphas
    mp.mp.dps = 70
    LAM38, SQRT70, R_mp, u_sym70 = env['LAM38'], env['SQRT70'], env['R_mp'], env['u_sym70']
    B = {k: mp.matrix([[mp.conj(env['B8_SYM'][k][i, j]) for j in range(8)] for i in range(8)]) for k in {mu, md, ml, mnu}}
    def H_ent(k, ia, ib): return (R_mp[ia].T * B[k] * R_mp[ib])[0, 0]
    def sw_r(r): return SQRT70[nl.mir_of(r, 'max_place')]
    def mw_idx(iL, iR):
        u = (u_sym70[iL] - u_sym70[iR]) / (1 - u_sym70[iL]*u_sym70[iR])
        return (1 - u) / (1 + u)

    # 1. Neutrino B0 (20x20), Mss (20x20) -> Me -> G20i -> v10, Unu, r21
    B0 = mp.zeros(20, 20); Mss = mp.zeros(20, 20)
    for i, j, a, b, h, pi, ilb in nl.NEU_D:
        B0[i, j] += nl.eps(a, b) * nl.sgm(h) * H_ent(mnu, nl.INDEX[a], nl.INDEX[b]) * sw_r(a) * sw_r(b)
    for i, j, a, b, s in nl.NEU_M:
        Mss[i, j] += nl.eps(a, b) * nl.sgm(s) * H_ent(mnu, nl.INDEX[a], nl.INDEX[b]) * sw_r(a) * sw_r(b)
    Me = -B0 * mp.inverse(Mss) * B0.H
    MMh = Me * Me.H
    ev20, U20 = mp.eigh(mp.matrix([[0.5*(MMh[i,j]+mp.conj(MMh[j,i])) if i!=j else mp.re(MMh[i,i]) for j in range(20)] for i in range(20)]))
    G20i = U20 * mp.diag([1 / ev20[i] for i in range(20)]) * U20.H
    G10_sub = mp.matrix([[0.5*(G20i[i,j]+mp.conj(G20i[j,i])) if i!=j else mp.re(G20i[i,i]) for j in range(10)] for i in range(10)])
    G10_inv = mp.inverse(G10_sub)
    G10 = mp.matrix([[0.5*(G10_inv[i,j]+mp.conj(G10_inv[j,i])) if i!=j else mp.re(G10_inv[i,i]) for j in range(10)] for i in range(10)])
    _, U10 = mp.eigh(G10)
    v10 = [U10[i, 0] for i in range(10)]
    nv = mp.sqrt(sum(abs(x)**2 for x in v10)); v10 = [x / nv for x in v10]

    Pcp_i = [nl.PIDX[pr] for pr in Pcp]
    G_s = mp.matrix([[G20i[r, c] for c in Pcp_i] for r in Pcp_i])
    Gnu = mp.inverse(G_s)
    Gnu_h = mp.matrix([[0.5*(Gnu[i,j]+mp.conj(Gnu[j,i])) if i!=j else mp.re(Gnu[i,i]) for j in range(3)] for i in range(3)])
    evn, Unu = mp.eigh(Gnu_h)
    r21 = (evn[1] - evn[0]) / (evn[2] - evn[0])

    # 2. Sector block helper in 70 digits
    def mk70(k_op, rows, cols, Hs, cal=None, ru=None, is_lep=False):
        M = mp.zeros(len(rows), len(cols))
        for i, a in enumerate(rows):
            rs = nl.eps(nl.W_TICK, ru[i]) if ru is not None else 1
            ia = nl.INDEX[a]
            for j, b in enumerate(cols):
                ib = nl.INDEX[b]
                if nl.INNER[ia, ib] != -1: continue
                h = e8.neg(nl.add(a, b))
                if h not in Hs: continue
                cs = nl.eps(nl.W_ROOT, cal[j]) if cal is not None else 1
                vh = mp.conj(v10[nl.PIDX[nl.P_LB0[h]]]) if h in nl.P_LB0 else v10[nl.PIDX[nl.P_L0[h]]]
                mw = mw_idx(ib if is_lep else ia, ia if is_lep else ib)
                M[i, j] += rs * cs * nl.eps(a, b) * nl.sgm(h) * vh * H_ent(k_op, ia, ib) * sw_r(b) * mw
        return M

    s10 = [LAM38**ex[0], LAM38**ex[1], mp.mpf(1)]
    sdc = [LAM38**ex[2], LAM38**ex[3], LAM38**ex[4]]
    xi_u = (LAM38**ex[5]) * mp.exp(1j * au_pi * mp.pi)
    xi_d = (LAM38**ex[6]) * mp.exp(1j * ad_pi * mp.pi)
    xi_l = (LAM38**ex[7]) * mp.exp(1j * al_pi * mp.pi)
    tb = LAM38**ex[8]

    ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0)); lm10 = nl.get_pl(nl.d8['LM'], P10_ORD); cal10 = [nl.L0[pr] for pr in P10_ORD]
    L5 = mk70(ml, ec5, lm10, H_DN_ALL, cal10, None, True)
    L2h = L5[3:, 3:]
    L_eff = L5[:3, :3] - xi_l * (L5[:3, 3:] * (L2h.H * mp.inverse(L2h * L2h.H)) * L5[3:, :3])
    Lc = mp.matrix([[s10[i] * L_eff[i, j] for j in range(3)] for i in range(3)])
    GL = Lc * Lc.H; evL, _ = mp.eigh(mp.matrix([[0.5*(GL[i,j]+mp.conj(GL[j,i])) if i!=j else mp.re(GL[i,i]) for j in range(3)] for i in range(3)]))
    GLR = Lc.H * Lc; _, Ue = mp.eigh(mp.matrix([[0.5*(GLR[i,j]+mp.conj(GLR[j,i])) if i!=j else mp.re(GLR[i,i]) for j in range(3)] for i in range(3)]))
    mL = [mp.sqrt(evL[i]) for i in range(3)]

    def eval_col(ci):
        qu5 = nl.get_pl(nl.d8['QUc'][ci], Pc + list(P0)); uc5 = nl.get_pl(nl.d8['UCc'][ci], Pc + list(P0))
        qd5 = nl.get_pl(nl.d8['QDc'][ci], Pc + list(P0)); dc10 = nl.get_pl(nl.d8['DCc'][ci], P10_ORD)
        U5 = mk70(mu, qu5, uc5, H_UP_ALL); D5 = mk70(md, qd5, dc10, H_DN_ALL, None, qu5)
        U22 = U5[3:, 3:]; U_eff = U5[:3, :3] - xi_u * (U5[:3, 3:] * mp.inverse(U22) * U5[3:, :3])
        D2h = D5[3:, 3:]; D_eff = D5[:3, :3] - xi_d * (D5[:3, 3:] * (D2h.H * mp.inverse(D2h * D2h.H)) * D5[3:, :3])
        Uc = mp.matrix([[s10[i]*s10[j]*U_eff[i, j] for j in range(3)] for i in range(3)])
        Dc = mp.matrix([[s10[i]*sdc[j]*D_eff[i, j] for j in range(3)] for i in range(3)])
        GU = Uc*Uc.H; GD = Dc*Dc.H
        evU, UU = mp.eigh(mp.matrix([[0.5*(GU[i,j]+mp.conj(GU[j,i])) if i!=j else mp.re(GU[i,i]) for j in range(3)] for i in range(3)]))
        evD, UD = mp.eigh(mp.matrix([[0.5*(GD[i,j]+mp.conj(GD[j,i])) if i!=j else mp.re(GD[i,i]) for j in range(3)] for i in range(3)]))
        mU = [mp.sqrt(evU[i]) * tb for i in range(3)]; mD = [mp.sqrt(evD[i]) for i in range(3)]
        V = UU.H * UD; Up = Ue.H * Unu
        s13 = abs(Up[0, 2])**2; c13 = 1 - s13
        Q_c = V[0,1]*V[1,2]*mp.conj(V[0,2])*mp.conj(V[1,1]); Q_p = Up[0,1]*Up[1,2]*mp.conj(Up[0,2])*mp.conj(Up[1,1])
        J_s, J_p = mp.im(Q_c), mp.im(Q_p)
        preds = [mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1], mL[1]/mL[0], mL[2]/mL[1],
                 mD[2]/mU[2], mL[2]/mD[2], abs(V[0,1]), abs(V[1,2]), abs(V[0,2]), abs(J_s),
                 abs(Up[0,1])**2/c13, abs(Up[1,2])**2/c13, s13, r21]
        d_ckm = float(mp.atan2(J_s, mp.re(Q_c)) * 180 / mp.pi)
        d_pmns = float(mp.atan2(J_p, mp.re(Q_p)) * 180 / mp.pi)
        return preds, J_s, d_ckm, d_pmns

    p0_70, Js0, dc0, dp0 = eval_col(0)
    col_inv_70 = None
    if check_c2:
        p2_70, _, _, _ = eval_col(2)
        col_inv_70 = mp.nstr(max(abs(a - b) / max(abs(a), mp.mpf('1e-30')) for a, b in zip(p0_70, p2_70)), 6)

    # Compare against float64 exact run
    H_f = lambda k: SYM_POOL[k].conj()
    G20_f, v10_f = nl.build_neu_H(H_f(mnu), 'uniform', 'max_place', 's20_bracket')
    Unu_f, r21_f = nl.nu_sector(G20_f, P0); blk_f = build_blk(H_f(mu), H_f(md), H_f(ml), v10_f['Schur10_eig0'], 'N_sym')
    f16_m, _, f16_p = eval_16(blk_f, Unu_f, r21_f, nl.LAM38**np.array([ex[0],ex[1],0.],float), nl.LAM38**np.array(ex[2:5],float),
                              (nl.LAM38**ex[5])*np.exp(1j*au_pi*math.pi), (nl.LAM38**ex[6])*np.exp(1j*ad_pi*math.pi),
                              (nl.LAM38**ex[7])*np.exp(1j*al_pi*math.pi), tgt_f64, nl.LAM38**ex[8])
    max_f64_diff = max(abs(float(p0_70[i]) - f16_p[i]) / max(abs(f16_p[i]), 1e-30) for i in range(16))
    facs70 = [max(float(p0_70[i])/tgt_f64[i], tgt_f64[i]/float(p0_70[i])) for i in range(16)]
    return dict(max16_mp70=round(max(facs70), 6), max16_f64=round(f16_m, 6),
                max_rel_diff_mp70_vs_f64=f"{max_f64_diff:.2e}", color_rel_diff_70dps=col_inv_70,
                J_ckm_35dps=mp.nstr(Js0, 35), delta_ckm_deg=round(dc0, 6), delta_pmns_deg=round(dp0, 6),
                preds_30dps={nl.NAMES16[i]: mp.nstr(p0_70[i], 30) for i in (0, 2, 4, 8, 11, 13, 15)})

# Workers 5-8: 70-digit mpmath verification
def w5_mp70_tier1():
    t0 = time.time(); env = build_mp70_env()
    res = eval_mp70_candidate(env, 'E25-18/4', 'E38+25/8', 'E25', 'E38+25/2', [-25,-11,-3,-9,8,9,0,0,3], (-0.5, 0.0, 0.5), TGTS['GUT_SM'])
    return {'worker': 'w5_mp70_tier1', 'elapsed': round(time.time()-t0, 2), 'verdict': res}

def w6_mp70_tier2_2mod():
    t0 = time.time(); env = build_mp70_env()
    res = eval_mp70_candidate(env, 'E25', 'E38+25/2', 'E25', 'E38+25/2', [-25,-11,-4,-11,6,8,0,0,2], (-0.5, 0.0, 0.5), TGTS['GUT_SM'])
    return {'worker': 'w6_mp70_tier2_2mod', 'elapsed': round(time.time()-t0, 2), 'verdict': res}

def w7_mp70_tier3_1mod():
    t0 = time.time(); env = build_mp70_env()
    res = eval_mp70_candidate(env, 'E38+25/2', 'E38+25/2', 'E38+25/2', 'E38+25/2', [-26,-11,-4,-11,7,7,-1,-1,4], (-0.6, 0.8, 0.2), TGTS['GUT_SM'])
    return {'worker': 'w7_mp70_tier3_1mod', 'elapsed': round(time.time()-t0, 2), 'verdict': res}

def w8_mp70_per4_and_0dial():
    t0 = time.time(); env = build_mp70_env()
    r1 = eval_mp70_candidate(env, 'E25', 'E38+25/4', 'E25', 'E38+25/2', [-25,-11,-3,-10,7,8,0,0,3], (-0.5, 0.0, 0.5), TGTS['GUT_SM'])
    r2 = eval_mp70_candidate(env, 'E38+25/4', 'E38+25/4', 'E38+25/4', 'E38+25/4', [-23,-10,0,-8,7,9,1,-3,0], (0.5, 0.5, 0.5), TGTS['MZ'], check_c2=False)
    return {'worker': 'w8_mp70_per4_and_0dial', 'elapsed': round(time.time()-t0, 2), 'Per4_1p2331': r1, '1mod_0dial_MZ': r2}

if __name__ == '__main__':
    t0 = time.time()
    workers = [w1_ceiling_and_sigma_check, w2_absolute_continuous_ceiling, w3_half_int_polish, w4_exact_rational_structure,
               w5_mp70_tier1, w6_mp70_tier2_2mod, w7_mp70_tier3_1mod, w8_mp70_per4_and_0dial]
    out = {}
    with ProcessPoolExecutor(max_workers=8) as ex:
        futs = {ex.submit(fn): fn.__name__ for fn in workers}
        for fut in as_completed(futs):
            nm = futs[fut]
            res = fut.result()
            out[nm] = res
            print(f"[{nm}] done in {res['elapsed']:.2f}s", flush=True)
    out['_wall_s'] = round(time.time() - t0, 2)
    print(f"\nALL 8 WORKERS DONE IN {out['_wall_s']:.2f}s")
    for fn in workers:
        nm = fn.__name__
        print(f"\n=== {nm} ===")
        print(json.dumps(out[nm], indent=1))
    json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
