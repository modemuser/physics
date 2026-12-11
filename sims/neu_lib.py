"""Shared 16-observable neutral+charged P-seesaw helper library on top of sims/probe_lib.py."""
import sys; sys.dont_write_bytecode = True
import os, itertools, math, time
import numpy as np, scipy.linalg as la
from scipy.optimize import least_squares

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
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
add = lambda a, b: tuple(x + y for x, y in zip(a, b))
sub = lambda a, b: tuple(x - y for x, y in zip(a, b))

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
LAM38, LN38 = ops['lam38'], ops['ln_lam38']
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

H_BASE = {nm: (R_ARR @ (Re + 1j * Im) @ R_ARR.T) for nm, (Re, Im) in ops['pair_ops'].items()}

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
def mod_wt(mode, iL, iR):
    if mode == 'none': return 1.0
    u = (ORB_U[iL] - ORB_U[iR]) / (1.0 - ORB_U[iL] * ORB_U[iR])
    if mode == 'psi2': return float((1.0 + u)**2)
    if mode == 'sech2': return float(max(1e-30, 1.0 - u*u))
    return float((1.0 - u) / (1.0 + u))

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

def nu_sector(G20i, P):
    Pc = [p for p in PN if p not in P]; Pcp = [tuple(c) for c in itertools.combinations(Pc, 2)]
    Gnu = la.inv(G20i[np.ix_([PIDX[pr] for pr in Pcp], [PIDX[pr] for pr in Pcp])])
    evn, Unu = np.linalg.eigh(0.5*(Gnu + Gnu.conj().T))
    return Unu, float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))

get_pl = lambda pool, pls: [[r for r in pool if d8['places'][r] == (pl if isinstance(pl, tuple) else (pl,))][0] for pl in pls]
H_UP_ALL = set(LB0.values())

def build_sector_blocks(Hm_u, Hm_d, Hm_l, P, lr, v10, mod='N'):
    Pc = [p for p in PN if p not in P]; Pcp = [tuple(c) for c in itertools.combinations(Pc, 2)]
    H_dn = {L0[P]} | {L0[pr] for pr in Pcp}
    def mk(Hm, rows, cols, Hs, cal=None, ru=None, is_lep=False):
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
                mw = mod_wt(mod, ib if is_lep else ia, ia if is_lep else ib)
                M[i, j] += rs * cs * eps(a, b) * sgm(h) * vh * Hm[ia, ib] * sw * mw
        return M
    qu5 = [get_pl(d8['QUc'][c], Pc + list(P)) for c in range(3)]
    uc5 = [get_pl(d8['UCc'][c], Pc + list(P)) for c in range(3)]
    qd3 = [get_pl(d8['QDc'][c], Pc) for c in range(3)]
    dc4 = [get_pl(d8['DCc'][c], Pcp + [P]) for c in range(3)]
    U5 = [mk(Hm_u, qu5[c], uc5[c], H_UP_ALL) for c in range(3)]
    if any(abs(la.det(m[3:5, 3:5])) < 1e-11 for m in U5): return None
    Dw0 = [mk(Hm_d, qd3[c], dc4[c], H_dn, None, qu5[c][:3]) for c in range(3)]
    Lw0 = mk(Hm_l, get_pl(d8['EC'], Pc), get_pl(d8['LM'], Pcp + [P]), H_dn, [L0[pr] for pr in Pcp + [P]], None, True)
    return dict(U3=[m[:3, :3] for m in U5], Uss=[m[:3, 3:5]@la.inv(m[3:5, 3:5])@m[3:5, :3] for m in U5],
                Dw0=Dw0, Lw0=Lw0, Ls0=Lw0[:, :3], Pc=Pc, Pcp=Pcp, P=P)

def eval_scales(blk, Unu, r21, ex, ut='U_c0', tgt=TGTS['PDG'], ue_mode='Ls', gen_tilt=None, col_phi=None):
    s10 = LAM38**np.array([ex[0], ex[1], 0.0])
    s5b = LAM38**np.array(ex[2:6], float)
    xi4 = LAM38**float(ex[6])
    Uc = [(s10[:, None]*s10[None, :])*(blk['U3'][c] - xi4*blk['Uss'][c]) for c in range(3)]
    Dc = [s10[:, None]*blk['Dw0'][c]*s5b[None, :] for c in range(3)]
    if ut == 'U_tr':
        GU = sum(U @ U.conj().T for U in Uc); GD = sum(D @ D.conj().T for D in Dc)
    elif ut in ('U_c0', 'U_c1', 'U_c2'):
        ci = int(ut[-1]); GU = Uc[ci] @ Uc[ci].conj().T; GD = sum(D @ D.conj().T for D in Dc)
    elif ut in ('same_c0', 'same_c1', 'same_c2'):
        ci = int(ut[-1]); GU = Uc[ci] @ Uc[ci].conj().T; GD = Dc[ci] @ Dc[ci].conj().T
    elif ut == 'omega':
        Uo = Uc[0] + OMEGA_C*Uc[1] + (OMEGA_C**2)*Uc[2]; Do = Dc[0] + OMEGA_C*Dc[1] + (OMEGA_C**2)*Dc[2]
        GU = Uo @ Uo.conj().T; GD = Do @ Do.conj().T
    elif ut == 'omega2':
        Uo = Uc[0] + (OMEGA_C**2)*Uc[1] + OMEGA_C*Uc[2]; Do = Dc[0] + (OMEGA_C**2)*Dc[1] + OMEGA_C*Dc[2]
        GU = Uo @ Uo.conj().T; GD = Do @ Do.conj().T
    elif ut == 'c_phase':
        z = np.exp(1j * col_phi)
        Uo = Uc[0] + z*Uc[1] + (z*z)*Uc[2]; Do = Dc[0] + z*Dc[1] + (z*z)*Dc[2]
        GU = Uo @ Uo.conj().T; GD = Do @ Do.conj().T
    else:
        raise ValueError(ut)
    evU, UU = np.linalg.eigh(0.5*(GU + GU.conj().T))
    evD, UD = np.linalg.eigh(0.5*(GD + GD.conj().T))
    Ls = s10[:, None] * blk['Ls0'] * s5b[:3][None, :]
    Lm = s10[:, None] * blk['Lw0'] * s5b[None, :]
    evL, _ = np.linalg.eigh(Lm @ Lm.conj().T)
    if ue_mode == 'Ls':
        _, Ue = np.linalg.eigh(Ls.conj().T @ Ls)
    elif ue_mode == 'Lw_3x3':
        GLr = Lm.conj().T @ Lm
        _, Ue = np.linalg.eigh(0.5 * (GLr[:3, :3] + GLr[:3, :3].conj().T))
    else:  # 'Lw_polar': nearest 3x3 unitary to top-3 right singular rows
        _, _, Vhl = la.svd(Lm)
        A = Vhl[:3, :3].conj().T  # columns = first 3 Pcp components of the 3 right singular vectors
        Ua, _, Vha = la.svd(A)
        Ue = Ua @ Vha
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

def fit_ex(blk, Unu, r21, ut='U_c0', x0=(-24., -14., -17., -4., -28., -26., 2.), ue_mode='Ls', max_nfev=45, col_phi=None):
    res = least_squares(lambda x: np.log(np.maximum(eval_scales(blk, Unu, r21, x, ut, TGTS['PDG'], ue_mode, None, col_phi)[1], 1e-20)),
                        x0, bounds=([-45]*6 + [-20], [45]*6 + [20]), max_nfev=max_nfev, ftol=1e-4, xtol=1e-4)
    m, f, _ = eval_scales(blk, Unu, r21, res.x, ut, TGTS['PDG'], ue_mode, None, col_phi)
    return m, f, res.x

def polish_int(blk, Unu, r21, x0, ut='U_c0', ue_mode='Ls', col_phi=None):
    xr = [int(round(v)) for v in x0]
    bm, bf, bp = eval_scales(blk, Unu, r21, xr, ut, TGTS['PDG'], ue_mode, None, col_phi)
    for _ in range(2):
        for i in range(7):
            for d in (-1, 1):
                c = list(xr); c[i] += d
                cm, cf, cp = eval_scales(blk, Unu, r21, c, ut, TGTS['PDG'], ue_mode, None, col_phi)
                if cm < bm: xr, bm, bf, bp = c, cm, cf, cp
    mz, _, _ = eval_scales(blk, Unu, r21, xr, ut, TGTS['MZ'], ue_mode, None, col_phi)
    return bm, mz, xr, bf, bp

if __name__ == '__main__':
    t0 = time.time()
    Hm = H_BASE['K8inv'] + 0.25 * H_BASE['25_J25']
    G20i, v10s = build_neu_H(Hm)
    Unu, r21 = nu_sector(G20i, ('4', 'X'))
    blk = build_sector_blocks(Hm, Hm, Hm, ('4', 'X'), 'max_place', v10s['Schur10_eig0'], 'N')
    m16, _, _ = eval_scales(blk, Unu, r21, [-25, -15, -20, -6, -34, -29, 1], 'U_c0')
    assert abs(m16 - 1.6023) < 1e-3, m16
    print(f"neu_lib smoke test OK in {time.time()-t0:.2f}s | baseline={m16:.4f}x")
