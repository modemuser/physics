"""Run 2031: Unified multi-storey H_tower in BOTH M_nu and charged sectors + U_tr/U_c0/omega + 3-4 param structural laws."""
import sys; sys.dont_write_bytecode = True
import os, json, time, itertools, math, warnings
from fractions import Fraction as Fr
import numpy as np, scipy.linalg as la
from scipy.optimize import least_squares

warnings.filterwarnings('ignore')
T0 = time.time()
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import sims.probe_lib as pl
from physics import e8

d8 = pl.load_e8()
ops = pl.load_tower_ops(d8)
R_LIST, R_ARR, INNER, INDEX = d8['ROOTS'], d8['R_ARR'], d8['INNER'], d8['INDEX']
PN, PAIRS, IDX, OMEGA_C = pl.PN, pl.PAIRS, pl.IDX, pl.OMEGA_C
L0, LB0, TL, W_TICK = d8['L0'], d8['LB0'], d8['TL'], d8['W_TICK']
eps, sgm = pl.eps0, pl.sgm0
add, sub = lambda a, b: tuple(x + y for x, y in zip(a, b)), lambda a, b: tuple(x - y for x, y in zip(a, b))

def _salem(n):
    c = np.zeros(n + 2); c[0], c[2], c[3], c[-4], c[-3], c[-1] = 1, -1, -1, 1, 1, -1
    q, _ = np.polydiv(c, [1, -1])
    return float(max(r.real for r in np.roots(q) if abs(r.imag) < 1e-8))

LAMS = {n: _salem(n) for n in range(13, 39)}
DIST = {9: 1.0, 12: 1.0, 13: LAMS[13],
        18: math.prod(LAMS[j] for j in range(13, 19)),
        25: math.prod(LAMS[j] for j in range(13, 26)),
        38: math.prod(LAMS[j] for j in range(13, 39))}
SQRT = {k: math.sqrt(v) for k, v in DIST.items()}
LAM38 = ops['lam38']
PMIR = {'3': 9, '2': 13, '1': 18, 'X': 25, '4': 38}
R_ST = {r: max(i + 1 for i in range(8) if r[i] != 0) for r in R_LIST}
S_MIR = {1: 9, 2: 9, 3: 9, 4: 9, 5: 13, 6: 18, 7: 25, 8: 38}
mir_of = lambda r, rl: S_MIR[R_ST[r]] if rl == 'root_storey' else max(PMIR[p] for p in d8['places'][r])

L0_L, LB0_L = [L0[p] for p in PAIRS], [LB0[p] for p in PAIRS]
S20_L = sorted([r for r in R_LIST if TL[r].kind == 'nu^c/singlet'], key=lambda r: [IDX[p] for p in d8['places'][r]])
P_L0, P_LB0, PIDX = {L0[p]: p for p in PAIRS}, {LB0[p]: p for p in PAIRS}, {p: i for i, p in enumerate(PAIRS)}
LM_P = {d8['places'][r]: r for r in d8['LM']}
W_ROOT = next(iter({sub(LM_P[p], L0[p]) for p in PAIRS}))
NEU_D = [(i, j, a, b, e8.neg(add(a, b)), PIDX[P_L0.get(e8.neg(add(a, b)), P_LB0.get(e8.neg(add(a, b))))],
          e8.neg(add(a, b)) in P_LB0)
         for i, a in enumerate(L0_L + LB0_L) for j, b in enumerate(S20_L) if e8.inner(a, b) == -1]
S20_I = {r: j for j, r in enumerate(S20_L)}
NEU_M = [(i, j, a, b, e8.neg(add(a, b)))
         for i, a in enumerate(S20_L) for j, b in enumerate(S20_L)
         if e8.inner(a, b) == -1 and e8.neg(add(a, b)) in S20_I]

BASE_OPS = ('K8inv', '25_J25', '18_J18', '13_J13', 'Q18_skew')
H_BASE = {nm: (R_ARR @ (ops['pair_ops'][nm][0] + 1j * ops['pair_ops'][nm][1]) @ R_ARR.T) for nm in BASE_OPS}

def make_H(c25, c18, c13, c18s=0.0):
    return H_BASE['K8inv'] + c25*H_BASE['25_J25'] + c18*H_BASE['18_J18'] + c13*H_BASE['13_J13'] + c18s*H_BASE['Q18_skew']

def _tgts(M):
    return np.array([M['c']/M['u'], M['t']/M['c'], M['s']/M['d'], M['b']/M['s'],
                     M['mu']/M['e'], M['tau']/M['mu'], M['b']/M['t'], M['tau']/M['b']], float)
CKM_T = np.array([pl.PDG_CKM['Vus'], pl.PDG_CKM['Vcb'], pl.PDG_CKM['Vub'], pl.PDG_CKM['J']])
NU_T = np.array([pl.PDG_PMNS['s2_12'], pl.PDG_PMNS['s2_23'], pl.PDG_PMNS['s2_13'], pl.PDG_PMNS['r21_31']])
TGTS = {'PDG': np.concatenate([_tgts(pl.PDG_MASSES), CKM_T, NU_T]),
        'MZ': np.concatenate([_tgts(pl.MZ_MASSES), CKM_T, NU_T])}
NAMES16 = ['c/u', 't/c', 's/d', 'b/s', 'mu/e', 'tau/mu', 'b/t', 'tau/b',
           'Vus', 'Vcb', 'Vub', '|J_CKM|', 's2_12', 's2_23', 's2_13', 'r21/31']

ORB_U, A38, W38 = ops['u_orb'], ops['alpha_orb'], ops['omega_orb']
def mod_wt(mode, iL, iR, p_obs=0.0):
    if mode == 'none': w = 1.0
    elif mode in ('N', 'psi2', 'sech2'):
        u = (ORB_U[iL] - ORB_U[iR]) / (1.0 - ORB_U[iL] * ORB_U[iR])
        w = (1.0 + u)**2 if mode == 'psi2' else (max(1e-30, 1.0 - u*u) if mode == 'sech2' else (1.0 - u) / (1.0 + u))
    else: w = 1.0
    if p_obs != 0.0:
        w *= ((A38[iL] * W38[iL]) * (A38[iR] * W38[iR])) ** p_obs
    return float(w)

def build_neu_H(Hm, bg='uniform', lr='max_place', mss='s20_bracket'):
    w10 = np.ones(10, np.complex128) if bg == 'uniform' else np.array(
        [DIST[mir_of(L0[p], 'max_place' if bg == 'h_mir_max' else 'root_storey')] for p in PAIRS], np.complex128)
    B0 = np.zeros((20, 20), np.complex128)
    for i, j, a, b, h, pi, ilb in NEU_D:
        w = (SQRT[mir_of(a, lr)] * SQRT[mir_of(b, lr)]) if lr else 1.0
        B0[i, j] += eps(a, b) * sgm(h) * (np.conj(w10[pi]) if ilb else w10[pi]) * Hm[INDEX[a], INDEX[b]] * w
    if mss == 'none':
        Me = B0
    else:
        Mss = np.zeros((20, 20), np.complex128)
        for i, j, a, b, s in NEU_M:
            w = (SQRT[mir_of(a, lr)] * SQRT[mir_of(b, lr)]) if lr else 1.0
            Mss[i, j] += eps(a, b) * sgm(s) * Hm[INDEX[a], INDEX[b]] * w
        if np.linalg.cond(Mss) > 1e11: return None
        Me = -B0 @ la.inv(Mss) @ B0.conj().T
    U, sv, _ = la.svd(Me)
    G20i = (U * (1.0 / np.maximum(sv, 1e-120)**2)) @ U.conj().T
    G10 = la.pinvh(0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T))
    _, U10 = np.linalg.eigh(0.5 * (G10 + G10.conj().T))
    return G20i, {'bg': w10 / la.norm(w10), 'Schur10_eig0': U10[:, 0] / la.norm(U10[:, 0])}

get_pl = lambda pool, pls: [[r for r in pool if d8['places'][r] == (pl if isinstance(pl, tuple) else (pl,))][0] for pl in pls]
H_UP_ALL = set(LB0.values())

def build_blocks_H(Hm, P, lr, v10, mod='N', p_obs=0.0):
    Pc = [p for p in PN if p not in P]; Pcp = [tuple(c) for c in itertools.combinations(Pc, 2)]
    H_dn = {L0[P]} | {L0[pr] for pr in Pcp}
    def mk(rows, cols, Hs, cal=None, ru=None, is_lep=False):
        M = np.zeros((len(rows), len(cols)), np.complex128)
        for i, a in enumerate(rows):
            rs = eps(W_TICK, ru[i]) if ru is not None else 1; ia = INDEX[a]
            for j, b in enumerate(cols):
                ib = INDEX[b]
                if INNER[ia, ib] != -1: continue
                h = e8.neg(add(a, b))
                if h not in Hs: continue
                cs = eps(W_ROOT, cal[j]) if cal is not None else 1
                vh = np.conj(v10[PIDX[P_LB0[h]]]) if h in P_LB0 else v10[PIDX[P_L0[h]]]
                sw = SQRT[mir_of(b, lr)] if lr else 1.0
                mw = mod_wt(mod, ib if is_lep else ia, ia if is_lep else ib, p_obs)
                M[i, j] += rs * cs * eps(a, b) * sgm(h) * vh * Hm[ia, ib] * sw * mw
        return M
    qu5 = [get_pl(d8['QUc'][c], Pc + list(P)) for c in range(3)]
    uc5 = [get_pl(d8['UCc'][c], Pc + list(P)) for c in range(3)]
    qd3 = [get_pl(d8['QDc'][c], Pc) for c in range(3)]
    dc4 = [get_pl(d8['DCc'][c], Pcp + [P]) for c in range(3)]
    U5 = [mk(qu5[c], uc5[c], H_UP_ALL) for c in range(3)]
    if any(abs(la.det(m[3:5, 3:5])) < 1e-11 for m in U5): return None
    Dw0 = [mk(qd3[c], dc4[c], H_dn, None, qu5[c][:3]) for c in range(3)]
    Lw0 = mk(get_pl(d8['EC'], Pc), get_pl(d8['LM'], Pcp + [P]), H_dn, [L0[pr] for pr in Pcp + [P]], None, True)
    return dict(U3=[m[:3, :3] for m in U5], Uss=[m[:3, 3:5]@la.inv(m[3:5, 3:5])@m[3:5, :3] for m in U5],
                Dw0=Dw0, Lw0=Lw0, Ls0=Lw0[:, :3], Pc=Pc, Pcp=Pcp, P=P)

def eval_unified(Hm, P, bg, lr, mss, vs, mod, ex, ut='U_c0', tgt=TGTS['PDG'], p_obs=0.0, gen_tilt=None):
    neu = build_neu_H(Hm, bg, lr, mss)
    if neu is None: return 1e9, np.ones(16)*1e9, np.zeros(16)
    G20i, v10s = neu
    Pc = [p for p in PN if p not in P]; Pcp = [tuple(c) for c in itertools.combinations(Pc, 2)]
    Gnu = la.inv(G20i[np.ix_([PIDX[pr] for pr in Pcp], [PIDX[pr] for pr in Pcp])])
    evn, Unu = np.linalg.eigh(0.5*(Gnu + Gnu.conj().T))
    r21 = float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))
    blk = build_blocks_H(Hm, P, lr, v10s[vs], mod, p_obs)
    if blk is None: return 1e9, np.ones(16)*1e9, np.zeros(16)
    return eval_scales(blk, Unu, r21, ex, ut, tgt, gen_tilt)

def eval_scales(blk, Unu, r21, ex, ut='U_c0', tgt=TGTS['PDG'], gen_tilt=None):
    s10 = LAM38**np.array([ex[0], ex[1], 0.0])
    s5b = LAM38**np.array(ex[2:6], float)
    xi4 = LAM38**float(ex[6])
    Uc = [(s10[:, None]*s10[None, :])*(blk['U3'][c] - xi4*blk['Uss'][c]) for c in range(3)]
    Dc = [s10[:, None]*blk['Dw0'][c]*s5b[None, :] for c in range(3)]
    if ut == 'U_tr':
        GU = sum(U @ U.conj().T for U in Uc); GD = sum(D @ D.conj().T for D in Dc)
    elif ut == 'U_c0':
        GU = Uc[0] @ Uc[0].conj().T; GD = sum(D @ D.conj().T for D in Dc)
    else:
        Uo = Uc[0] + OMEGA_C*Uc[1] + (OMEGA_C**2)*Uc[2]
        Do = Dc[0] + OMEGA_C*Dc[1] + (OMEGA_C**2)*Dc[2]
        GU = Uo @ Uo.conj().T; GD = Do @ Do.conj().T
    evU, UU = np.linalg.eigh(0.5*(GU + GU.conj().T))
    evD, UD = np.linalg.eigh(0.5*(GD + GD.conj().T))
    Ls = s10[:, None] * blk['Ls0'] * s5b[:3][None, :]
    _, Ue = np.linalg.eigh(Ls.conj().T @ Ls)
    Lm = s10[:, None] * blk['Lw0'] * s5b[None, :]
    evL, _ = np.linalg.eigh(Lm @ Lm.conj().T)
    mU, mD, mL = np.sqrt(np.maximum(evU, 0)), np.sqrt(np.maximum(evD, 0)), np.sqrt(np.maximum(evL, 0))
    if gen_tilt is not None:
        mU, mD, mL = mU * gen_tilt, mD * gen_tilt, mL * gen_tilt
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

# === PART 1a: Canonical unified H_tower combinations across P, Schur10/bg, N/sech2/none, and (U_tr, U_c0, omega) ===
CANON_H = [
    ('K8inv', (0.0, 0.0, 0.0, 0.0)),
    ('K8inv+25', (1.0, 0.0, 0.0, 0.0)),
    ('K8inv+1/4*25', (0.25, 0.0, 0.0, 0.0)),
    ('K8inv+1/3*25', (1/3, 0.0, 0.0, 0.0)),
    ('K8inv+1/2*25', (0.5, 0.0, 0.0, 0.0)),
    ('K8inv-3/2*18', (0.0, -1.5, 0.0, 0.0)),
    ('K8inv+1/4*25-1/2*18', (0.25, -0.5, 0.0, 0.0)),
    ('K8inv+1/3*25+1/3*18+1/3*13', (1/3, 1/3, 1/3, 0.0)),
    ('K8inv+25+18+13', (1.0, 1.0, 1.0, 0.0)),
    ('K8inv+1/4*25-1/2*Q18s', (0.25, 0.0, 0.0, -0.5)),
]
p1a_cands = []
for hname, coeffs in CANON_H:
    Hm = make_H(*coeffs)
    for bg, mss in (('uniform', 's20_bracket'), ('h_mir_root', 'none')):
        neu = build_neu_H(Hm, bg, 'max_place', mss)
        if neu is None: continue
        G20i, v10s = neu
        for P in (('4', 'X'), ('2', '4'), ('3', '4'), ('1', '4')):
            Pc = [p for p in PN if p not in P]; Pcp = [tuple(c) for c in itertools.combinations(Pc, 2)]
            Gnu = la.inv(G20i[np.ix_([PIDX[pr] for pr in Pcp], [PIDX[pr] for pr in Pcp])])
            evn, Unu = np.linalg.eigh(0.5*(Gnu + Gnu.conj().T))
            r21 = float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))
            for vs in ('Schur10_eig0', 'bg'):
                blk = build_blocks_H(Hm, P, 'max_place', v10s[vs], 'N')
                if blk is None: continue
                _, Ue = np.linalg.eigh(blk['Ls0'].conj().T @ blk['Ls0'])
                Up = Ue.conj().T @ Unu; s13 = float(abs(Up[0, 2])**2); c13 = max(1e-30, 1.0 - s13)
                fp = max(pl._fac(float(abs(Up[0, 1])**2)/c13, pl.PDG_PMNS['s2_12']),
                         pl._fac(float(abs(Up[1, 2])**2)/c13, pl.PDG_PMNS['s2_23']),
                         pl._fac(s13, pl.PDG_PMNS['s2_13']), pl._fac(r21, pl.PDG_PMNS['r21_31']))
                if fp <= 2.35:
                    p1a_cands.append((fp, hname, coeffs, bg, mss, P, vs, Unu, r21, blk))

p1a_res = {ut: [] for ut in ('U_tr', 'U_c0', 'omega')}
for fp, hname, coeffs, bg, mss, P, vs, Unu, r21, blk in p1a_cands:
    for ut in ('U_tr', 'U_c0', 'omega'):
        res = least_squares(lambda x: np.log(np.maximum(eval_scales(blk, Unu, r21, x, ut, TGTS['PDG'])[1], 1e-20)),
                            [-24., -14., -17., -4., -28., -26., 2.], bounds=([-32]*6 + [-20], [32]*6 + [20]), max_nfev=35, ftol=1e-4, xtol=1e-4)
        m, f, _ = eval_scales(blk, Unu, r21, res.x, ut, TGTS['PDG'])
        p1a_res[ut].append((m, hname, coeffs, bg, mss, P, vs, list(np.round(res.x, 3)), f))

print(f"=== PART 1a: Canonical Unified H_tower ({len(p1a_cands)} PMNS<=2.35x cands, {time.time()-T0:.2f}s) ===")
for ut in ('U_tr', 'U_c0', 'omega'):
    p1a_res[ut].sort(key=lambda r: r[0])
    r = p1a_res[ut][0]
    wi = int(np.argmax(r[8]))
    print(f"  {ut:5s}: best={r[0]:.4f}x | {r[1]} ({r[3]}/{r[4]}/P={''.join(r[5])}/{r[6]}) | worst={NAMES16[wi]}({r[8][wi]:.2f}x)")

# === PART 1b: Joint continuous optimization of unified H(c25, c18, c13, c18s) + 7 scales in BOTH M_nu & charged ===
p1b_res = {}
for ut in ('U_tr', 'U_c0', 'omega'):
    best_r, best_d = None, None
    for cand in p1a_res[ut][:4]:
        _, hname, coeffs, bg, mss, P, vs, x0, _ = cand
        for mod in ('N', 'sech2'):
            z0 = list(coeffs) + list(x0)
            res = least_squares(
                lambda z: np.log(np.maximum(eval_unified(make_H(*z[:4]), P, bg, 'max_place', mss, vs, mod, z[4:], ut, TGTS['PDG'])[1], 1e-20)),
                z0, bounds=([-3.0]*4 + [-45]*6 + [-20], [3.0]*4 + [45]*6 + [20]), max_nfev=65, ftol=1e-4, xtol=1e-4)
            mc, fc, pc = eval_unified(make_H(*res.x[:4]), P, bg, 'max_place', mss, vs, mod, res.x[4:], ut, TGTS['PDG'])
            # Snap coefficients to rational with denom<=4 (also try 0 if small) and polish integer exponents
            def _snap(v):
                cands = [float(Fr(round(v*d), d)) for d in (1, 2, 3, 4)]
                if abs(v) < 0.15: cands.append(0.0)
                return min(cands, key=lambda c: abs(c - v))
            cr = [_snap(v) for v in res.x[:4]]
            xr = [int(round(v)) for v in res.x[4:]]
            Hm_r = make_H(*cr)
            mi, fi, pi = eval_unified(Hm_r, P, bg, 'max_place', mss, vs, mod, xr, ut, TGTS['PDG'])
            for _ in range(2):
                for i in range(7):
                    for d in (-1, 1):
                        c = list(xr); c[i] += d
                        cm, cf, cp = eval_unified(Hm_r, P, bg, 'max_place', mss, vs, mod, c, ut, TGTS['PDG'])
                        if cm < mi: xr, mi, fi, pi = c, cm, cf, cp
            mz, _, _ = eval_unified(Hm_r, P, bg, 'max_place', mss, vs, mod, xr, ut, TGTS['MZ'])
            rec = (mc, mi, mz, ut, cr, bg, mss, ''.join(P), vs, mod, xr, fi, pi, list(np.round(res.x[:4], 4)))
            if best_r is None or mc < best_r[0]: best_r = rec
            if best_d is None or mi < best_d[1]: best_d = rec
    p1b_res[ut] = dict(cont=best_r, disc=best_d)

print(f"\n=== PART 1b: Joint Unified H_tower Optimization (BOTH M_nu & charged updated, {time.time()-T0:.2f}s) ===")
for ut in ('U_tr', 'U_c0', 'omega'):
    rc, rd = p1b_res[ut]['cont'], p1b_res[ut]['disc']
    wi = int(np.argmax(rd[11]))
    print(f"  {ut:5s} cont={rc[0]:.4f}x c={rc[13]} | discPDG={rd[1]:.4f}x MZ={rd[2]:.4f}x | c_rat={[str(Fr(v).limit_denominator(4)) for v in rd[4]]} P={rd[7]} mod={rd[9]} worst={NAMES16[wi]}({rd[11][wi]:.2f}x) ex={rd[10]}")
    if ut in ('U_tr', 'U_c0'):
        print(f"    {ut} discrete 16-obs:", {n: f"{v:.4g}({f:.2f}x)" for n, v, f in zip(NAMES16, rd[12], rd[11])})

# === PART 2: Structural 3-4 Param Laws vs 7 Free Exponents ===
print(f"\n=== PART 2: 3-4 Parameter Structural Tower Laws vs 7-Param Floor ({time.time()-T0:.2f}s) ===")
ST_MAP = {'3': 9, '2': 13, '1': 18, 'X': 25, '4': 38}
LN38 = ops['ln_lam38']
p2_res = []
for ut in ('U_c0', 'U_tr'):
    rd = p1b_res[ut]['disc']
    cr, bg, mss, P_str, vs, mod = rd[4], rd[5], rd[6], rd[7], rd[8], rd[9]
    P = tuple(P_str); Hm = make_H(*cr)
    G20i, v10s = build_neu_H(Hm, bg, 'max_place', mss)
    Pc = [p for p in PN if p not in P]; Pcp = [tuple(c) for c in itertools.combinations(Pc, 2)]
    Gnu = la.inv(G20i[np.ix_([PIDX[pr] for pr in Pcp], [PIDX[pr] for pr in Pcp])])
    evn, Unu = np.linalg.eigh(0.5*(Gnu + Gnu.conj().T)); r21 = float((evn[1]-evn[0])/max(1e-30, evn[2]-evn[0]))
    blk = build_blocks_H(Hm, P, 'max_place', v10s[vs], mod)
    d10 = np.array([math.log(DIST[ST_MAP[p]]) / LN38 for p in Pc])
    d10 = d10 - d10[2]
    for mtag, fn in (('max', lambda pr: max(ST_MAP[pr[0]], ST_MAP[pr[1]])),
                     ('min', lambda pr: min(ST_MAP[pr[0]], ST_MAP[pr[1]])),
                     ('sum', lambda pr: ST_MAP[pr[0]] + ST_MAP[pr[1]])):
        d5 = np.array([(math.log(DIST[fn(pr)])/LN38 if fn(pr) in DIST else (math.log(DIST[ST_MAP[pr[0]]]*DIST[ST_MAP[pr[1]]])/LN38)) for pr in Pcp + [P]])
        # Law 1 (3 params: a10, a5b, k_xi)
        def _ex_law1(p): return [p[0]*d10[0], p[0]*d10[1], p[1]*d5[0], p[1]*d5[1], p[1]*d5[2], p[1]*d5[3], p[2]]
        r1 = least_squares(lambda p: np.log(np.maximum(eval_scales(blk, Unu, r21, _ex_law1(p), ut, TGTS['PDG'])[1], 1e-20)),
                           [1.0, 1.0, 2.0], bounds=([-3, -3, -20], [3, 3, 20]), max_nfev=45)
        m1, _, _ = eval_scales(blk, Unu, r21, _ex_law1(r1.x), ut, TGTS['PDG'])
        p2_res.append((m1, ut, f"Law1_DIST_{mtag} (3p)", list(np.round(r1.x, 3))))
    # Law 2 (3p DIST_max + 1p p_obs on roots)
    d5m = np.array([math.log(DIST[max(ST_MAP[pr[0]], ST_MAP[pr[1]])]) / LN38 for pr in Pcp + [P]])
    r2 = least_squares(lambda p: np.log(np.maximum(eval_unified(Hm, P, bg, 'max_place', mss, vs, mod, [p[0]*d10[0], p[0]*d10[1], p[1]*d5m[0], p[1]*d5m[1], p[1]*d5m[2], p[1]*d5m[3], p[2]], ut, TGTS['PDG'], p[3])[1], 1e-20)),
                       [1.0, 1.0, 2.0, 0.0], bounds=([-3, -3, -20, -3], [3, 3, 20, 3]), max_nfev=45)
    m2, _, _ = eval_unified(Hm, P, bg, 'max_place', mss, vs, mod, [r2.x[0]*d10[0], r2.x[0]*d10[1], r2.x[1]*d5m[0], r2.x[1]*d5m[1], r2.x[1]*d5m[2], r2.x[1]*d5m[3], r2.x[2]], ut, TGTS['PDG'], r2.x[3])
    p2_res.append((m2, ut, "Law2_DIST_max+p_obs (4p)", list(np.round(r2.x, 3))))
    # Law 3 (free 7 scales + 1p Koide/Brannen gen tilt abs(1 + sqrt(2)*cos(th + k*2/9)))
    r3 = least_squares(lambda p: np.log(np.maximum(eval_scales(blk, Unu, r21, p[:7], ut, TGTS['PDG'], np.abs(1 + math.sqrt(2)*np.cos(p[7] + np.arange(3)*(2/9))))[1], 1e-20)),
                       list(rd[10]) + [0.0], bounds=([-45]*6 + [-20, -math.pi], [45]*6 + [20, math.pi]), max_nfev=50)
    gt3 = np.abs(1 + math.sqrt(2)*np.cos(r3.x[7] + np.arange(3)*(2/9)))
    m3, _, _ = eval_scales(blk, Unu, r21, r3.x[:7], ut, TGTS['PDG'], gt3)
    p2_res.append((m3, ut, "Law3_Brannen_2/9_tilt (7p+1)", list(np.round(r3.x[7:], 3))))

p2_res.sort(key=lambda r: r[0])
for r in p2_res:
    print(f"  max16={r[0]:.4f}x | {r[1]:5s} | {r[2]:28s} | params={r[3]}")
print(f"\nElapsed: {time.time()-T0:.2f}s")

json.dump({
    'elapsed_s': round(time.time() - T0, 2),
    'p1a_best': {ut: dict(max16=round(p1a_res[ut][0][0], 4), name=p1a_res[ut][0][1], P=''.join(p1a_res[ut][0][5]), ex=p1a_res[ut][0][7]) for ut in p1a_res},
    'p1b_best': {ut: dict(cont=round(v['cont'][0], 4), cont_c=v['cont'][13], disc_pdg=round(v['disc'][1], 4), disc_mz=round(v['disc'][2], 4), c_rat=v['disc'][4], P=v['disc'][7], mod=v['disc'][9], ex=v['disc'][10], facs=[round(float(x), 3) for x in v['disc'][11]], preds=[float(x) for x in v['disc'][12]]) for ut, v in p1b_res.items()},
    'p2_res': [(round(r[0], 4), r[1], r[2], r[3]) for r in p2_res],
}, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
