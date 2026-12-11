"""Run 2105: Complete E_infty Plastic Constant rho Audit & Tower-Depth D(m) Collapse Test."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
           'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import sys, math, time, warnings
sys.dont_write_bytecode = True
warnings.filterwarnings('ignore')

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import numpy as np
import scipy.linalg as la
import mpmath as mp

import sims.neu_lib as nl
from physics import e8
from scripts.verify_0p_mass_identity import (
    load_sm_1e16_boundary, compute_e8_phase_ratio, compute_pole_observables,
)
from sims.run2054.run import (
    NAMES17, P0, Pc, Pcp, P10_ORD, Pcp_IDX, H_UP_ALL, H_DN_ALL, B_RAW,
    canon_vecs, eval_from_mats, neu_solve_from_basis, score17, _run_sm_rge, mod_wt,
)
from sims.run2057.run import (
    MT_POLE, MZ_VAL, VEW_VAL, NUFIT24, SIGMA17_PDG, _run_qcd3_mass, _make_tier1_ctx,
)
from sims.run2058.run import PHI_GOLD
from sims.run2050.run import build_mp70_env

RHO = float(max(r.real for r in np.roots([1, 0, -1, -1]) if abs(r.imag) < 1e-10))


def eval_rho(delta, B0s, Msss, ts, g_tup, tgt, e8_ph, ph_mode='Gauge-1.389', dck_ref=NUFIT24['d_ckm']):
    """Evaluate zero-parameter 4-part identity with lam38 replaced by plastic constant rho."""
    g1, g2, g3 = g_tup[:3]
    a1, a2, a3 = g1**2 / (4 * math.pi), g2**2 / (4 * math.pi), g3**2 / (4 * math.pi)
    if ph_mode == 'Gauge-1.389':
        wd_g = 3.0 * (a3 + a1 / 15.0)
        wl_g = 2.0 * (a2 + 3.0 * a1 / 20.0)
        wd, wl = wd_g / (wd_g + wl_g), wl_g / (wd_g + wl_g)
    else:
        wd, wl = e8_ph

    B = 10.0 / math.cos(delta)
    Phi = math.pi / 2.0 + delta
    c25 = (RHO**6) / B

    rn = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': c25})
    U10, Unu, r21, evn = rn
    v0, v8 = U10[:, 0], U10[:, 8]

    B0_mat = B0s['38'] + c25 * B0s['25']
    Mss_mat = Msss['38'] + c25 * Msss['25']
    Meff_mat = -B0_mat @ la.inv(Mss_mat) @ B0_mat.conj().T
    U_sv, sv_m, _ = la.svd(Meff_mat)
    G20i = (U_sv * (1.0 / np.maximum(sv_m, 1e-120)**2)) @ U_sv.conj().T
    G10_sub = 0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T)
    G10_mat = la.pinvh(G10_sub)
    ev10, _ = np.linalg.eigh(0.5 * (G10_mat + G10_mat.conj().T))
    Gnu_sub = 0.5 * (G20i[np.ix_(Pcp_IDX, Pcp_IDX)] + G20i[np.ix_(Pcp_IDX, Pcp_IDX)].conj().T)
    Gnu_mat = la.inv(Gnu_sub)
    conds = (float(np.linalg.cond(Mss_mat)), float(np.linalg.cond(Meff_mat)), float(np.linalg.cond(Gnu_mat)))

    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    xi_u = float(la.svdvals(U_sch)[0] / abs(U_sch[2, 2]))
    M2 = B**RHO
    M1 = (PHI_GOLD**2) * (M2**2)

    vd = v0 + (-1.0 / M1) * v8
    vd /= la.norm(vd)
    D5 = np.tensordot(vd, ts['TD'], (0, 0))
    L5 = np.tensordot(v0, ts['TL'], (0, 0))
    D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]

    s10 = np.array([1.0 / M1, 1.0 / M2, 1.0])
    sdc = np.array([c25, 1.0 / B, B])
    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xi_u * np.exp(-1j * Phi) * U_sch)
    Dc = (s10[:, None] * sdc[None, :]) * (D5[:3, :3] - np.exp(1j * wd * Phi) * D_sch)
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * wl * Phi) * L_sch)

    m16, f16, pr16, dck, dpm = eval_from_mats(Uc, Dc, Lc, Unu, r21, tgt, math.pi)
    m17, f17 = score17(f16, dck, dck_ref)
    dt = math.log(dck / dck_ref) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    pmns_chi2 = float(np.sum(pulls[12:16]**2))
    info = dict(
        B=B, c25=c25, Phi=Phi, M2=M2, M1=M1, xi_u=xi_u, wd=wd, wl=wl,
        conds=conds, pmns_chi2=pmns_chi2, d_pmns=dpm,
        mats=(Uc, Dc, Lc, Unu, evn), U10=U10, ev10=ev10, r21=r21,
    )
    return float(np.sum(pulls**2)), m17, pulls, pr16, f17, dck, info


def _eig_sv(M):
    H = 0.5 * (M @ M.conj().T + (M @ M.conj().T).conj().T)
    ev, U = np.linalg.eigh(H)
    return np.sqrt(np.maximum(ev, 0.0)), U


def run_masses_low(Yu_Mt, Yd_Mt, Ye_Mt, mMt):
    """Run predicted Yukawa matrices at M_t down to PDG 2024 reference scales."""
    as_MZ, ae_MZ = 0.1180, 1.0 / 127.951
    as_mb5, ae_mb, _ = _run_qcd3_mass(as_MZ, 1.0, 0.0, ae_MZ, MZ_VAL, 4.183, 5)
    as_mb4 = as_mb5 * (1.0 - (11.0 / 72.0) * (as_mb5 / math.pi)**2)
    as_mt5, ae_mt, _ = _run_qcd3_mass(as_mb5, 1.0, 0.0, ae_mb, 4.183, MT_POLE, 5)
    svU, _ = _eig_sv(Yu_Mt); svD, _ = _eig_sv(Yd_Mt); svE, _ = _eig_sv(Ye_Mt)
    mMt_u, mMt_c, mMt_t = svU * VEW_VAL
    mMt_d, mMt_s, mMt_b = svD * VEW_VAL
    mMt_e, mMt_mu, mMt_tau = svE * VEW_VAL * 1000.0
    a_pi = as_mt5 / math.pi
    c_pole = 1.0 + (4.0 / 3.0) * a_pi + 10.90 * (a_pi**2) + 107.1 * (a_pi**3)
    mt_mt = 162.88
    for _ in range(4):
        _, _, f_t = _run_qcd3_mass(as_mt5, 1.0, 2 / 3, ae_MZ, mt_mt, MT_POLE, 6)
        mt_mt = mMt_t / f_t
    mt_pole_pred = (mt_mt - 0.55) * c_pole
    mb_p = 4.183
    for _ in range(4):
        _, _, mb_p = _run_qcd3_mass(as_mt5, mMt_b, -1 / 3, ae_mt, MT_POLE, mb_p, 5)
    _, _, mc_418 = _run_qcd3_mass(as_mt5, mMt_c, 2 / 3, ae_mt, MT_POLE, 4.183, 5)
    mc_p = 1.273
    for _ in range(4):
        _, _, mc_p = _run_qcd3_mass(as_mb4, mc_418, 2 / 3, ae_mb, 4.183, mc_p, 4)
    light = {}
    for qn, mv, qe in [('u', mMt_u, 2 / 3), ('d', mMt_d, -1 / 3), ('s', mMt_s, -1 / 3)]:
        _, _, m418 = _run_qcd3_mass(as_mt5, mv, qe, ae_mt, MT_POLE, 4.183, 5)
        _, _, light[qn] = _run_qcd3_mass(as_mb4, m418, qe, ae_mb, 4.183, 2.0, 4)
    r_pole = np.array([0.51099895069, 105.6583755, 1776.93]) / np.array([mMt['e'], mMt['mu'], mMt['tau']])
    me_p, mmu_p, mtau_p = np.array([mMt_e, mMt_mu, mMt_tau]) * r_pole
    return dict(t=mt_pole_pred, b=mb_p, c=mc_p, s=light['s'], d=light['d'], u=light['u'],
                e=me_p, mu=mmu_p, tau=mtau_p), (svU[2], svE[2], mMt_t, mMt_tau)


def pmns_obs(Up, m_meV):
    s13 = float(abs(Up[0, 2])**2); c13 = max(1e-30, 1.0 - s13)
    s12 = float(abs(Up[0, 1])**2) / c13; s23 = float(abs(Up[1, 2])**2) / c13
    Qp = Up[0, 1] * Up[1, 2] * np.conj(Up[0, 2]) * np.conj(Up[1, 1])
    Jp = float(np.imag(Qp))
    c12, c23 = math.sqrt(1.0 - s12), math.sqrt(1.0 - s23)
    s12r, s23r, s13r = math.sqrt(s12), math.sqrt(s23), math.sqrt(s13)
    sin_dp = max(-1.0, min(1.0, Jp / max(1e-30, s12r * c12 * s23r * c23 * c13 * s13r)))
    cos_dp = (float(abs(Up[1, 0])**2) - (s12 * c23**2 + c12**2 * s23 * s13)) / max(1e-30, 2 * s12r * c12 * s23r * c23 * s13r)
    d_pmns = math.degrees(math.atan2(sin_dp, max(-1.0, min(1.0, cos_dp))))
    ue2 = np.abs(Up[0, :])**2
    m_beta = float(math.sqrt(np.sum(ue2 * (m_meV**2))))
    a = ue2 * m_meV
    g = np.linspace(0.0, 2.0 * math.pi, 180, endpoint=False)
    A2, A3 = np.meshgrid(g, g, indexing='ij')
    vals = np.abs(a[0] + a[1] * np.exp(1j * A2) + a[2] * np.exp(1j * A3))
    mbb_min = min(float(np.min(vals)), max(0.0, 2.0 * float(np.max(a)) - float(np.sum(a))))
    return dict(d_pmns=d_pmns, m_beta=m_beta, mbb_min=mbb_min, mbb_max=float(np.sum(a)))


def run_mp50_cert(delta_f64, g16, tgt16):
    """50-digit mpmath certification of Stage 4 + Stage 3 under exact rho."""
    env = build_mp70_env()
    mp.mp.dps = 50
    SQRT50, R_mp, u_sym50, B8 = env['SQRT70'], env['R_mp'], env['u_sym70'], env['B8_SYM']
    rho50 = mp.findroot(lambda x: x**3 - x - 1, mp.mpf(RHO))
    phi50 = (1 + mp.sqrt(5)) / 2
    d50 = mp.mpf(delta_f64)
    g1, g2, g3 = [mp.mpf(x) for x in g16[:3]]
    a1, a2, a3 = g1**2 / (4 * mp.pi), g2**2 / (4 * mp.pi), g3**2 / (4 * mp.pi)
    wd_g, wl_g = 3 * (a3 + a1 / 15), 2 * (a2 + 3 * a1 / 20)
    wd50, wl50 = wd_g / (wd_g + wl_g), wl_g / (wd_g + wl_g)

    B50 = 10 / mp.cos(d50)
    Phi50 = mp.pi / 2 + d50
    c25_50 = (rho50**6) / B50
    herm = lambda M: mp.matrix([[0.5 * (M[i, j] + mp.conj(M[j, i])) if i != j else mp.re(M[i, i])
                                 for j in range(M.rows)] for i in range(M.rows)])
    conj_m = lambda M: mp.matrix([[mp.conj(M[i, j]) for j in range(M.cols)] for i in range(M.rows)])
    Hnu_8 = conj_m(B8['38'] + c25_50 * B8['25'])
    Hu_8 = conj_m(B8['25'] - (mp.mpf(1) / 3) * B8['18'])
    Hd_8 = conj_m(B8['38'] + (mp.mpf(1) / 8) * B8['25'])
    Hl_8 = conj_m(B8['25'])
    H_ent = lambda B8m, ia, ib: (R_mp[ia].T * B8m * R_mp[ib])[0, 0]
    sw_r = lambda r: SQRT50[nl.mir_of(r, 'max_place')]

    B0 = mp.zeros(20, 20); Mss = mp.zeros(20, 20)
    for i, j, a, b, h, pi, ilb in nl.NEU_D:
        B0[i, j] += nl.eps(a, b) * nl.sgm(h) * H_ent(Hnu_8, nl.INDEX[a], nl.INDEX[b]) * sw_r(a) * sw_r(b)
    for i, j, a, b, s in nl.NEU_M:
        Mss[i, j] += nl.eps(a, b) * nl.sgm(s) * H_ent(Hnu_8, nl.INDEX[a], nl.INDEX[b]) * sw_r(a) * sw_r(b)
    Me = -B0 * mp.inverse(Mss) * B0.H
    ev20, U20 = mp.eigh(herm(Me * Me.H))
    G20i = U20 * mp.diag([1 / ev20[i] for i in range(20)]) * U20.H
    G10_sub = herm(mp.matrix([[G20i[i, j] for j in range(10)] for i in range(10)]))
    G10 = herm(mp.inverse(G10_sub))
    ev10_50, U10_50 = mp.eigh(G10)

    cols = []
    for k in range(10):
        col = [U10_50[i, k] for i in range(10)]
        im = max(range(10), key=lambda i: float(abs(col[i])))
        ph = mp.conj(col[im]) / abs(col[im])
        col = [x * ph for x in col]
        nv = mp.sqrt(sum(abs(x)**2 for x in col))
        cols.append([x / nv for x in col])
    v0, v8 = cols[0], cols[8]

    Gnu = herm(mp.inverse(herm(mp.matrix([[G20i[r, c] for c in Pcp_IDX] for r in Pcp_IDX]))))
    evn_50, Unu_50 = mp.eigh(Gnu)
    r21_50 = (evn_50[1] - evn_50[0]) / (evn_50[2] - evn_50[0])

    def mk50(B8m, rows, cols_r, Hs, v10_v, cal=None, ru=None, is_lep=False):
        M = mp.zeros(len(rows), len(cols_r))
        for i, a in enumerate(rows):
            rs = nl.eps(nl.W_TICK, ru[i]) if ru is not None else 1
            ia = nl.INDEX[a]
            for j, b in enumerate(cols_r):
                ib = nl.INDEX[b]
                if nl.INNER[ia, ib] != -1:
                    continue
                h = e8.neg(nl.add(a, b))
                if h not in Hs:
                    continue
                cs = nl.eps(nl.W_ROOT, cal[j]) if cal is not None else 1
                vh = mp.conj(v10_v[nl.PIDX[nl.P_LB0[h]]]) if h in nl.P_LB0 else v10_v[nl.PIDX[nl.P_L0[h]]]
                iL, iR = (ib, ia) if is_lep else (ia, ib)
                u = (u_sym50[iL] - u_sym50[iR]) / (1 - u_sym50[iL] * u_sym50[iR])
                mw = (1 - u) / (1 + u)
                M[i, j] += rs * cs * nl.eps(a, b) * nl.sgm(h) * vh * H_ent(B8m, ia, ib) * sw_r(b) * mw
        return M

    qu5 = nl.get_pl(nl.d8['QUc'][0], Pc + list(P0)); uc5 = nl.get_pl(nl.d8['UCc'][0], Pc + list(P0))
    qd5 = nl.get_pl(nl.d8['QDc'][0], Pc + list(P0)); dc10 = nl.get_pl(nl.d8['DCc'][0], P10_ORD)
    ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0)); lm10 = nl.get_pl(nl.d8['LM'], P10_ORD)
    cal10 = [nl.L0[pr] for pr in P10_ORD]

    M2_50 = B50**rho50
    M1_50 = (phi50**2) * (M2_50**2)
    vd = [v0[i] + (-1 / M1_50) * v8[i] for i in range(10)]
    nvd = mp.sqrt(sum(abs(x)**2 for x in vd))
    vd = [x / nvd for x in vd]

    U5 = mk50(Hu_8, qu5, uc5, H_UP_ALL, v0)
    U_sch = U5[:3, 3:5] * mp.inverse(U5[3:5, 3:5]) * U5[3:5, :3]
    sv_U = mp.eigh(herm(U_sch * U_sch.H))[0]
    xi_u = mp.sqrt(max(sv_U[0], sv_U[1], sv_U[2])) / abs(U_sch[2, 2])
    D5 = mk50(Hd_8, qd5, dc10, H_DN_ALL, vd, None, qu5)
    L5 = mk50(Hl_8, ec5, lm10, H_DN_ALL, v0, cal10, None, True)
    D2h, L2h = D5[3:, 3:], L5[3:, 3:]
    D_sch = D5[:3, 3:] * (D2h.H * mp.inverse(D2h * D2h.H)) * D5[3:, :3]
    L_sch = L5[:3, 3:] * (L2h.H * mp.inverse(L2h * L2h.H)) * L5[3:, :3]

    s10 = [1 / M1_50, 1 / M2_50, mp.mpf(1)]
    sdc = [c25_50, 1 / B50, B50]
    Ueff = U5[:3, :3] - xi_u * mp.exp(-1j * Phi50) * U_sch
    Deff = D5[:3, :3] - mp.exp(1j * wd50 * Phi50) * D_sch
    Leff = L5[:3, :3] - mp.exp(1j * wl50 * Phi50) * L_sch
    Uc = mp.matrix([[s10[i] * s10[j] * Ueff[i, j] for j in range(3)] for i in range(3)])
    Dc = mp.matrix([[s10[i] * sdc[j] * Deff[i, j] for j in range(3)] for i in range(3)])
    Lc = mp.matrix([[s10[i] * Leff[i, j] for j in range(3)] for i in range(3)])

    evU, UU = mp.eigh(herm(Uc * Uc.H))
    evD, UD = mp.eigh(herm(Dc * Dc.H))
    evL, _ = mp.eigh(herm(Lc * Lc.H))
    _, Ue = mp.eigh(herm(Lc.H * Lc))
    mU = [mp.sqrt(evU[i]) * mp.pi for i in range(3)]
    mD = [mp.sqrt(evD[i]) for i in range(3)]
    mL = [mp.sqrt(evL[i]) for i in range(3)]
    V = UU.H * UD; Up = Ue.H * Unu_50
    s13 = abs(Up[0, 2])**2; c13 = 1 - s13
    Qc = V[0, 1] * V[1, 2] * mp.conj(V[0, 2]) * mp.conj(V[1, 1])
    J_s = mp.im(Qc)
    V01, V12, V02, V10 = abs(V[0, 1]), abs(V[1, 2]), abs(V[0, 2]), abs(V[1, 0])
    c13q = mp.sqrt(1 - V02**2); s12q = V01 / c13q; c12q = mp.sqrt(1 - s12q**2)
    s23q = V12 / c13q; c23q = mp.sqrt(1 - s23q**2)
    cos_dq = (V10**2 - (s12q**2 * c23q**2 + c12q**2 * s23q**2 * V02**2)) / (2 * s12q * c12q * s23q * c23q * V02)
    d_ckm = mp.atan2(J_s / (s12q * c12q * s23q * c23q * c13q**2 * V02), cos_dq) * 180 / mp.pi
    pr50 = [mU[1] / mU[0], mU[2] / mU[1], mD[1] / mD[0], mD[2] / mD[1], mL[1] / mL[0], mL[2] / mL[1],
            mD[2] / mU[2], mL[2] / mD[2], V01, V12, V02, abs(J_s),
            abs(Up[0, 1])**2 / c13, abs(Up[1, 2])**2 / c13, s13, r21_50]
    pulls50 = [mp.log(pr50[i] / mp.mpf(tgt16[i])) / mp.mpf(SIGMA17_PDG[i]) for i in range(16)]
    pulls50.append(mp.log(d_ckm / mp.mpf(NUFIT24['d_ckm'])) / mp.mpf(SIGMA17_PDG[16]))
    chi2_50 = sum(p * p for p in pulls50)
    return dict(v0=v0, v8=v8, ev10=ev10_50, r21=r21_50, chi2=chi2_50)


def precompute_neu_basis_dist(dist_map):
    sqrt_m = {k: math.sqrt(v) for k, v in dist_map.items()}
    B0s, Msss = {}, {}
    for k in ('38', '25'):
        Hm = B_RAW[k].conj()
        B0 = np.zeros((20, 20), np.complex128); Mss = np.zeros((20, 20), np.complex128)
        for i, j, a, b, h, pi, ilb in nl.NEU_D:
            w = sqrt_m[nl.mir_of(a, 'max_place')] * sqrt_m[nl.mir_of(b, 'max_place')]
            B0[i, j] += nl.eps(a, b) * nl.sgm(h) * Hm[nl.INDEX[a], nl.INDEX[b]] * w
        for i, j, a, b, s in nl.NEU_M:
            w = sqrt_m[nl.mir_of(a, 'max_place')] * sqrt_m[nl.mir_of(b, 'max_place')]
            Mss[i, j] += nl.eps(a, b) * nl.sgm(s) * Hm[nl.INDEX[a], nl.INDEX[b]] * w
        B0s[k] = B0; Msss[k] = Mss
    return B0s, Msss


def build_tensors_dist(dist_map):
    sqrt_m = {k: math.sqrt(v) for k, v in dist_map.items()}
    def mk_b(Hm, rows, cols, Hs, cal=None, ru=None, is_lep=False):
        T = np.zeros((10, len(rows), len(cols)), np.complex128)
        for i, a in enumerate(rows):
            rs = nl.eps(nl.W_TICK, ru[i]) if ru is not None else 1; ia = nl.INDEX[a]
            for j, b in enumerate(cols):
                ib = nl.INDEX[b]
                if nl.INNER[ia, ib] != -1: continue
                h = e8.neg(nl.add(a, b))
                if h not in Hs: continue
                cs = nl.eps(nl.W_ROOT, cal[j]) if cal is not None else 1
                pk = nl.PIDX[nl.P_LB0[h]] if h in nl.P_LB0 else nl.PIDX[nl.P_L0[h]]
                sw = sqrt_m[nl.mir_of(b, 'max_place')]
                mw = mod_wt('N_sym', ib if is_lep else ia, ia if is_lep else ib)
                T[pk, i, j] += rs * cs * nl.eps(a, b) * nl.sgm(h) * Hm[ia, ib] * sw * mw
        return T
    qu5 = nl.get_pl(nl.d8['QUc'][0], Pc + list(P0)); uc5 = nl.get_pl(nl.d8['UCc'][0], Pc + list(P0))
    qd5 = nl.get_pl(nl.d8['QDc'][0], Pc + list(P0)); dc10 = nl.get_pl(nl.d8['DCc'][0], P10_ORD)
    ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0)); lm10 = nl.get_pl(nl.d8['LM'], P10_ORD)
    cal10 = [nl.L0[pr] for pr in P10_ORD]
    Hu = (B_RAW['25'] - (1.0 / 3.0) * B_RAW['18']).conj()
    Hd = (B_RAW['38'] + 0.125 * B_RAW['25']).conj()
    Hl = B_RAW['25'].conj()
    return dict(
        TU=mk_b(Hu, qu5, uc5, H_UP_ALL),
        TD=mk_b(Hd, qd5, dc10, H_DN_ALL, None, qu5),
        TL=mk_b(Hl, ec5, lm10, H_DN_ALL, cal10, None, True),
    )


def main():
    t0 = time.time()
    print("=== PRE-RUN PREDICTIONS (run2105) ===")
    print("P1 (Test 1): Replacing lam38 by rho=1.32471796 improves chi2 from 7.3759 to <7.1 (~6.91), max17<1.02x, PMNS_chi2<0.5, Mt_pole~172.6 GeV, v_H~246.2 GeV, 0/50 null hits; pi*a1 fails (chi2>60).")
    print("P2 (Test 2): Exact sc=3/5 gives sc_yt_norm within 0.5% of 0.6, all 9 charged masses within ~10% of PDG 2024, Q_L~0.6667 (<0.1% from 2/3), NO neutrinos sum~60-75 meV (<120 Planck), chi2<10 over mu=10^15.90..16.10 & PDG +-1sigma.")
    print("P3 (Test 3): With cond(M_ss)~O(1e3) and cond(M_eff)~O(1e6), 50-digit mpmath agrees with float64 to <1e-10 on v0, v8, ev10, r21 and <1e-8 on chi2.")
    print("P4 (Test 4): D_rho (rho^{m-12}) degrades chi2 (>15) due to low-m lam_13..lam_18 mismatch, whereas D_hybrid (exact 13..25, rho^13 for 25->38) stays near baseline (<8).\n")

    B0s, Msss, ts = _make_tier1_ctx()
    e8_ph = compute_e8_phase_ratio()
    tgt16, g16, mMt16, mt_ref16 = load_sm_1e16_boundary(1e16, 0.1180, MT_POLE)
    g1, g2, g3, lam16, yt16 = g16
    a1, a2, a3 = g1**2 / (4 * math.pi), g2**2 / (4 * math.pi), g3**2 / (4 * math.pi)
    delta_main = (g2**2 + g3**2) / 8.0

    # --- TEST 1 ---
    chi2, m17, pulls, pr16, f17, dck, info = eval_rho(delta_main, B0s, Msss, ts, g16, tgt16, e8_ph, 'Gauge-1.389')
    mt_pred, vH_pred, ql_pred = compute_pole_observables(info['mats'], g16, mMt16, mt_ref16)

    print("=== TEST 1: FULL RHO 17-OBSERVABLE SCORECARD, COMPANION LAWS & NULL CONTROL ===")
    print(f"rho = {RHO:.16f} | delta = (g2^2+g3^2)/8 = {delta_main:.8f} rad ({math.degrees(delta_main):.4f} deg)")
    print(f"B={info['B']:.6f}, c25={info['c25']:.8f}, M2={info['M2']:.5f}, M1={info['M1']:.4f}, xi_u={info['xi_u']:.5f}")
    print(f"SCORE: chi2 = {chi2:.4f} (chi2/17 = {chi2/17:.4f}), max17 = {m17:.4f}x, PMNS_chi2 = {info['pmns_chi2']:.4f}, d_PMNS = {info['d_pmns']:.2f} deg")
    print(f"POLES: Mt_pole = {mt_pred:.3f} GeV (PDG {MT_POLE:.2f}), v_H = {vH_pred:.2f} GeV (SM {math.sqrt(2)*VEW_VAL:.2f}), Q_L(pole) = {ql_pred:.6f}")
    print(f"CONDS: cond(M_ss) = {info['conds'][0]:.2f}, cond(M_eff) = {info['conds'][1]:.2f}, cond(G_nu) = {info['conds'][2]:.2f}")
    for i in range(17):
        pv, tv = (pr16[i], tgt16[i]) if i < 16 else (dck, NUFIT24['d_ckm'])
        print(f"  {NAMES17[i]:7s}: pred={pv:10.5g}  tgt={tv:10.5g}  ratio={f17[i]:.4f}x  pull={pulls[i]:+6.2f}s")

    print("\nCompanion delta laws under rho:")
    laws = [
        ('pi*(a2+a3)/2', math.pi * (a2 + a3) / 2.0, 'Gauge-1.389'),
        ('pi*a3',        math.pi * a3,              'Gauge-1.389'),
        ('pi*a2',        math.pi * a2,              'Gauge-1.389'),
        ('pi*sqrt(a2*a3)', math.pi * math.sqrt(a2 * a3), 'Gauge-1.389'),
        ('NEG pi*a1',    math.pi * a1,              'Gauge-1.389'),
        ('E8-4:3 phase', delta_main,                'E8-4:3'),
    ]
    for lbl, d_val, pm in laws:
        c2_l, m_l, _, _, _, _, inf_l = eval_rho(d_val, B0s, Msss, ts, g16, tgt16, e8_ph, pm)
        print(f"  {lbl:16s}: delta={d_val:.6f} rad | chi2={c2_l:8.4f} | max17={m_l:.4f}x | PMNS_chi2={inf_l['pmns_chi2']:.4f}")

    rng = np.random.default_rng(42)
    eps_all = rng.uniform(-0.15, 0.15, size=(50, 17))
    null_out = [
        eval_rho(delta_main, B0s, Msss, ts, g16, tgt16 * (1.0 + eps[:16]), e8_ph, 'Gauge-1.389',
                 NUFIT24['d_ckm'] * (1.0 + eps[16]))[:2]
        for eps in eps_all
    ]
    c2_null = np.array([z[0] for z in null_out])
    m17_null = np.array([z[1] for z in null_out])
    print(f"50-trial +-15% null control (seed=42): real(chi2={chi2:.4f}, max17={m17:.4f}x) | "
          f"null chi2[min={c2_null.min():.2f}, med={np.median(c2_null):.2f}, max={c2_null.max():.2f}] | "
          f"hits(chi2<=real)={int(np.sum(c2_null<=chi2))}/50, hits(max17<=real)={int(np.sum(m17_null<=m17))}/50")

    # --- TEST 2 ---
    print("\n=== TEST 2: EXACT kappa_0 = 3/5 MASSES, NEUTRINOS & PDG/SCALE SENSITIVITY ===")
    Uc, Dc, Lc, Unu, evn = info['mats']
    sc = 3.0 / 5.0
    sc_yt_norm = yt16 / (math.pi * float(la.svdvals(Uc)[0]))
    Yu16, Yd16, Ye16 = sc * math.pi * Uc, sc * Dc, sc * Lc.conj().T
    kap16_u = Unu.conj() @ np.diag(np.sqrt(np.maximum(0.0, evn / evn[2]))) @ Unu.conj().T
    _, _, _, Yu_Mt, Yd_Mt, Ye_Mt, kap_Mt, _ = _run_sm_rge(g1, g2, g3, Yu16, Yd16, Ye16, kap16_u, 1e16, MT_POLE, True, 120, lam16)
    pred_m, (yt_Mt, ytau_Mt, _, _) = run_masses_low(Yu_Mt, Yd_Mt, Ye_Mt, mMt16)
    pdg = dict(t=172.57, b=4.183, c=1.273, s=0.0935, d=0.00470, u=0.00216, e=0.51099895069, mu=105.6583755, tau=1776.93)
    print(f"sc_fixed = {sc:.6f} vs sc_yt_norm = {sc_yt_norm:.6f} (diff {(sc/sc_yt_norm - 1)*100:+.4f}%)")
    for k in ('t', 'b', 'c', 's', 'd', 'u', 'tau', 'mu', 'e'):
        unit = 'GeV' if k in ('t', 'b', 'c', 's', 'd', 'u') else 'MeV'
        print(f"  m_{k:3s}: pred={pred_m[k]:11.6g} {unit}  PDG={pdg[k]:11.6g} {unit}  err={(pred_m[k]/pdg[k]-1)*100:+6.3f}%")
    ql_sc = (pred_m['e'] + pred_m['mu'] + pred_m['tau']) / (math.sqrt(pred_m['e']) + math.sqrt(pred_m['mu']) + math.sqrt(pred_m['tau']))**2
    print(f"  Q_L(pole) = {ql_sc:.6f} (dev {(ql_sc - 2/3)/(2/3)*100:+.4f}%) | vH(m_t)={math.sqrt(2)*mt_ref16/yt_Mt:.3f} GeV, vH(m_tau)={math.sqrt(2)*(mMt16['tau']/1000)/ytau_Mt:.3f} GeV")

    _, Ue16 = _eig_sv(Lc.conj().T); Up16 = Ue16.conj().T @ Unu
    m_eV16 = np.sqrt(np.maximum(evn, 0.0)) * math.sqrt(NUFIT24['dm2_31'] / (evn[2] - evn[0]))
    ek_Mt, Unu_Mt = np.linalg.eigh(0.5 * (kap_Mt.conj().T @ kap_Mt + (kap_Mt.conj().T @ kap_Mt).conj().T))
    _, Ue_Mt = _eig_sv(Ye_Mt); Up_Mt = Ue_Mt.conj().T @ Unu_Mt
    m_rawMt = np.sqrt(np.maximum(ek_Mt, 0.0))
    m_eVMt = m_rawMt * math.sqrt(NUFIT24['dm2_31'] / (m_rawMt[2]**2 - m_rawMt[0]**2))
    for tag, m_eV, Up in [("10^16 GeV", m_eV16, Up16), ("M_t (RGE)", m_eVMt, Up_Mt)]:
        m_meV = m_eV * 1000.0
        dm2_21 = (m_eV[1]**2 - m_eV[0]**2) * 1e5
        nobs = pmns_obs(Up, m_meV)
        Mss_eff = ((sc * VEW_VAL)**2) * math.sqrt(evn[2]) / (m_eV[2] * 1e-9)
        print(f"  Nu [{tag}]: m=({m_meV[0]:.3f}, {m_meV[1]:.3f}, {m_meV[2]:.3f}) meV, sum={np.sum(m_meV):.3f} meV, "
              f"m_beta={nobs['m_beta']:.3f} meV, |m_bb|=[{nobs['mbb_min']:.3f}, {nobs['mbb_max']:.3f}] meV, "
              f"dm2_21={dm2_21:.4f}e-5, d_PMNS={nobs['d_pmns']:.2f} deg, M_ss_eff={Mss_eff:.4e} GeV")

    print("\nScale & PDG +-1sigma sensitivity:")
    sens_cases = [
        ('mu=10^15.90', 10**15.90, 0.1180, MT_POLE),
        ('mu=10^15.95', 10**15.95, 0.1180, MT_POLE),
        ('mu=10^16.00', 10**16.00, 0.1180, MT_POLE),
        ('mu=10^16.05', 10**16.05, 0.1180, MT_POLE),
        ('mu=10^16.10', 10**16.10, 0.1180, MT_POLE),
        ('as_MZ-1sig(0.1171)', 1e16, 0.1171, MT_POLE),
        ('as_MZ+1sig(0.1189)', 1e16, 0.1189, MT_POLE),
        ('Mt-1sig(172.27)',    1e16, 0.1180, MT_POLE - 0.30),
        ('Mt+1sig(172.87)',    1e16, 0.1180, MT_POLE + 0.30),
    ]
    for lbl, mu_v, as_v, mt_v in sens_cases:
        t_s, g_s, mM_s, mr_s = load_sm_1e16_boundary(mu_v, as_v, mt_v)
        d_s = (g_s[1]**2 + g_s[2]**2) / 8.0
        c2_s, m17_s, _, _, _, _, inf_s = eval_rho(d_s, B0s, Msss, ts, g_s, t_s, e8_ph)
        mtp_s, vH_s, _ = compute_pole_observables(inf_s['mats'], g_s, mM_s, mr_s, mu_v, mt_v)
        sc_yn = g_s[4] / (math.pi * float(la.svdvals(inf_s['mats'][0])[0]))
        print(f"  {lbl:19s}: chi2={c2_s:6.3f}, max17={m17_s:.4f}x, PMNS={inf_s['pmns_chi2']:.3f}, Mt_p={mtp_s:.3f}, v_H={vH_s:.2f}, sc_yt={sc_yn:.6f}")

    # --- TEST 3 ---
    print("\n=== TEST 3: 50-DIGIT MPMATH CERTIFICATION UNDER RHO ===")
    mp_res = run_mp50_cert(delta_main, g16, tgt16)
    v0_50 = np.array([complex(x) for x in mp_res['v0']], np.complex128)
    v8_50 = np.array([complex(x) for x in mp_res['v8']], np.complex128)
    ev10_50 = np.array([float(x) for x in mp_res['ev10']], float)
    dv0 = float(la.norm(v0_50 - info['U10'][:, 0]))
    dv8 = float(la.norm(v8_50 - info['U10'][:, 8]))
    dev10 = float(np.max(np.abs(ev10_50 - info['ev10']) / np.abs(ev10_50)))
    dr21 = abs(float(mp.re(mp_res['r21'])) - info['r21'])
    assert abs(mp.im(mp_res['chi2'])) < mp.mpf('1e-45'), f"non-real chi2_50: {mp_res['chi2']}"
    chi2_50_re = mp.re(mp_res['chi2'])
    dchi2 = abs(float(chi2_50_re) - chi2)
    print(f"  ||dv0||        = {dv0:.3e}")
    print(f"  ||dv8||        = {dv8:.3e}")
    print(f"  max|d_ev10|/ev = {dev10:.3e}")
    print(f"  |dr21|         = {dr21:.3e}")
    print(f"  |chi2_50-64|   = {dchi2:.3e}  (chi2_50 = {mp.nstr(chi2_50_re, 15)}, chi2_64 = {chi2:.12f})")

    # --- TEST 4 ---
    print("\n=== TEST 4: TOWER-DEPTH D(m) COLLAPSE TEST (DIST vs D_rho vs D_hybrid) ===")
    DIST_orig = nl.DIST
    D_rho = {9: 1.0, 12: 1.0, 13: RHO**1, 18: RHO**6, 25: RHO**13, 38: RHO**26}
    D_hybrid = {9: DIST_orig[9], 12: 1.0, 13: DIST_orig[13], 18: DIST_orig[18],
                25: DIST_orig[25], 38: DIST_orig[25] * (RHO**13)}
    neu_cache = {'orig': (B0s, Msss), 'rho': precompute_neu_basis_dist(D_rho),
                 'hyb': precompute_neu_basis_dist(D_hybrid)}
    ts_cache = {'orig': ts, 'rho': build_tensors_dist(D_rho), 'hyb': build_tensors_dist(D_hybrid)}

    cases4 = [
        ('(0) DIST  (S3+S4)', 'orig', 'orig'),
        ('(a) D_rho (S4 only)', 'orig', 'rho'),
        ('(b) D_rho (S3 only)', 'rho',  'orig'),
        ('(c) D_rho (S3+S4)', 'rho',  'rho'),
        ('(d1) D_hyb (S4 only)', 'orig', 'hyb'),
        ('(d2) D_hyb (S3 only)', 'hyb',  'orig'),
        ('(d3) D_hyb (S3+S4)', 'hyb',  'hyb'),
    ]
    for lbl, k3, k4 in cases4:
        b0c, msc = neu_cache[k4]
        c2_t, m_t, p_t, _, _, _, inf_t = eval_rho(delta_main, b0c, msc, ts_cache[k3], g16, tgt16, e8_ph)
        wi = int(np.argmax(np.abs(p_t)))
        print(f"  {lbl:20s}: PMNS_chi2={inf_t['pmns_chi2']:8.4f} | 0p_chi2={c2_t:9.4f} | max17={m_t:7.4f}x | "
              f"worst={NAMES17[wi]}({p_t[wi]:+6.2f}s) | cond(Mss)={inf_t['conds'][0]:8.1f} | cond(Gnu)={inf_t['conds'][2]:6.1f}")

    print(f"\nTotal runtime: {time.time() - t0:.2f}s")


if __name__ == '__main__':
    main()
