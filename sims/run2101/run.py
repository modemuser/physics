"""Run 2101: Hostile Self-Audit of the Locked 0p SM Mass Identity (Float64 + 50-digit mpmath)."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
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
from sims.run2050.run import build_mp70_env
from sims.run2054.run import (
    NAMES17, P0, Pc, P10_ORD, Pcp_IDX, H_UP_ALL, H_DN_ALL, B_RAW,
    canon_vecs, mk_m, mk_m_basis10, precompute_neu_basis, neu_solve_from_basis,
    eval_from_mats, score17,
)
from sims.run2057.run import NUFIT24, SIGMA17_PDG, _make_tier1_ctx, get_sm_3L_Mt
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6
from scripts.verify_0p_mass_identity import compute_e8_phase_ratio, evaluate_0p, load_sm_1e16_boundary


def score_from_grams(GU, GD, Lc, Unu, r21, tgt, tanb=math.pi):
    evU, UU = np.linalg.eigh(0.5 * (GU + GU.conj().T))
    evD, UD = np.linalg.eigh(0.5 * (GD + GD.conj().T))
    evL, _ = np.linalg.eigh(0.5 * (Lc @ Lc.conj().T + (Lc @ Lc.conj().T).conj().T))
    _, Ue = np.linalg.eigh(0.5 * (Lc.conj().T @ Lc + (Lc.conj().T @ Lc).conj().T))
    mU = np.sqrt(np.maximum(evU, 0.0)) * tanb
    mD, mL = np.sqrt(np.maximum(evD, 0.0)), np.sqrt(np.maximum(evL, 0.0))
    V, Up = UU.conj().T @ UD, Ue.conj().T @ Unu
    s13 = float(abs(Up[0, 2])**2); c13 = max(1e-30, 1.0 - s13)
    Qc = V[0, 1] * V[1, 2] * np.conj(V[0, 2]) * np.conj(V[1, 1])
    Qp = Up[0, 1] * Up[1, 2] * np.conj(Up[0, 2]) * np.conj(Up[1, 1])
    J, Jp = float(np.imag(Qc)), float(np.imag(Qp))
    V01, V12, V02, V10 = abs(V[0, 1]), abs(V[1, 2]), abs(V[0, 2]), abs(V[1, 0])
    c13q = math.sqrt(max(1e-30, 1.0 - V02**2))
    s12q = min(1.0, V01 / c13q); c12q = math.sqrt(max(1e-30, 1.0 - s12q**2))
    s23q = min(1.0, V12 / c13q); c23q = math.sqrt(max(1e-30, 1.0 - s23q**2))
    sin_dq = max(-1.0, min(1.0, J / max(1e-30, s12q * c12q * s23q * c23q * c13q * c13q * V02)))
    cos_dq = (V10**2 - (s12q**2 * c23q**2 + c12q**2 * s23q**2 * V02**2)) / max(1e-30, 2 * s12q * c12q * s23q * c23q * V02)
    d_ckm = math.degrees(math.atan2(sin_dq, max(-1.0, min(1.0, cos_dq))))
    s12p = math.sqrt(min(1.0, float(abs(Up[0, 1])**2) / c13)); c12p = math.sqrt(max(1e-30, 1.0 - s12p**2))
    s23p = math.sqrt(min(1.0, float(abs(Up[1, 2])**2) / c13)); c23p = math.sqrt(max(1e-30, 1.0 - s23p**2))
    sin_dp = max(-1.0, min(1.0, Jp / max(1e-30, s12p * c12p * s23p * c23p * c13 * math.sqrt(max(1e-30, s13)))))
    cos_dp = (float(abs(Up[1, 0])**2) - (s12p**2 * c23p**2 + c12p**2 * s23p**2 * s13)) / max(1e-30, 2 * s12p * c12p * s23p * c23p * math.sqrt(max(1e-30, s13)))
    d_pmns = math.degrees(math.atan2(sin_dp, max(-1.0, min(1.0, cos_dp))))
    preds = np.array([mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1], mL[1]/mL[0], mL[2]/mL[1],
                      mD[2]/mU[2], mL[2]/mD[2], V01, V12, V02, abs(J),
                      float(abs(Up[0, 1])**2)/c13, float(abs(Up[1, 2])**2)/c13, s13, r21])
    facs = np.maximum(preds / tgt, tgt / np.maximum(preds, 1e-30))
    m17, _ = score17(facs, d_ckm, NUFIT24['d_ckm'])
    dt = math.log(d_ckm / NUFIT24['d_ckm']) if d_ckm > 5.0 else -5.0 - (5.0 - d_ckm) / 50.0
    pulls = np.append(np.log(np.maximum(preds / tgt, 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls**2)), m17, d_ckm, preds[12:15], d_pmns, pulls


def eval_custom_0p(delta, B0s, Msss, ts, g16, tgt, B0_p=10.0, Phi0_p=math.pi/2.0, tanb_p=math.pi,
                   r_m1=PHI_GOLD**2, cd_on=True, raw_eigh=False, theta_vd=math.pi):
    lam38 = nl._salem(38)
    g1, g2, g3 = g16[:3]
    a1, a2, a3 = g1**2 / (4 * math.pi), g2**2 / (4 * math.pi), g3**2 / (4 * math.pi)
    wd_g, wl_g = 3.0 * (a3 + a1 / 15.0), 2.0 * (a2 + 3.0 * a1 / 20.0)
    wd, wl = wd_g / (wd_g + wl_g), wl_g / (wd_g + wl_g)
    B = B0_p / math.cos(delta)
    Phi = Phi0_p + delta
    c25 = LAM38_P6 / B

    B0_m = B0s['38'] + c25 * B0s['25']
    Mss_m = Msss['38'] + c25 * Msss['25']
    Me = -B0_m @ la.inv(Mss_m) @ B0_m.conj().T
    U, sv, _ = la.svd(Me)
    G20i = (U * (1.0 / np.maximum(sv, 1e-120)**2)) @ U.conj().T
    G10 = la.pinvh(0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T))
    _, U10 = np.linalg.eigh(0.5 * (G10 + G10.conj().T))
    if not raw_eigh:
        U10 = canon_vecs(U10)
    Gnu = la.inv(G20i[np.ix_(Pcp_IDX, Pcp_IDX)])
    evn, Unu = np.linalg.eigh(0.5 * (Gnu + Gnu.conj().T))
    r21 = float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))
    v0, v8 = U10[:, 0], U10[:, 8]

    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    xi_u = float(la.svdvals(U_sch)[0] / abs(U_sch[2, 2]))
    M2 = B ** lam38
    M1 = r_m1 * (M2 ** 2)
    vd = v0 + ((np.exp(1j * theta_vd) / M1) * v8 if cd_on else 0.0)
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
    chi2, m17, dck, pmns, dpm, pulls = score_from_grams(Uc @ Uc.conj().T, Dc @ Dc.conj().T, Lc, Unu, r21, tgt, tanb_p)
    wp = int(np.argmax(np.abs(pulls)))
    return chi2, m17, f"{NAMES17[wp]}({pulls[wp]:+.2f}s)", dck, pmns, dpm


def herm(M):
    n = M.rows
    return mp.matrix([[0.5 * (M[i, j] + mp.conj(M[j, i])) if i != j else mp.re(M[i, i]) for j in range(n)] for i in range(n)])


def run_mp50_audit(delta, B0_f, Mss_f, c25_f, g16, tgt16, v0_64, v8_64, ev10_64, evn_64, r21_64, Unu_64, chi2_64):
    t0 = time.time()
    env = build_mp70_env()
    mp.mp.dps = 50
    LAM38, SQRT50, R_mp, u_sym50 = env['LAM38'], env['SQRT70'], env['R_mp'], env['u_sym70']
    B8 = env['B8_SYM']
    g1, g2, g3 = [mp.mpf(x) for x in g16[:3]]
    delta_m = (g2**2 + g3**2) / 8
    a1, a2, a3 = g1**2 / (4 * mp.pi), g2**2 / (4 * mp.pi), g3**2 / (4 * mp.pi)
    wd_g, wl_g = 3 * (a3 + a1 / 15), 2 * (a2 + 3 * a1 / 20)
    wd, wl = wd_g / (wd_g + wl_g), wl_g / (wd_g + wl_g)
    B_m = 10 / mp.cos(delta_m)
    Phi_m = mp.pi / 2 + delta_m
    c25_m = (LAM38**6) / B_m
    M2_m = B_m ** LAM38
    phi_gold = (1 + mp.sqrt(5)) / 2
    M1_m = (phi_gold**2) * (M2_m**2)

    # Exact 50-digit H_nu^*, Hu, Hd, Hl
    Hnu_8 = mp.matrix([[mp.conj(B8['38'][i, j] + c25_m * B8['25'][i, j]) for j in range(8)] for i in range(8)])
    Hu_8 = mp.matrix([[mp.conj(B8['25'][i, j] - (mp.mpf(1) / 3) * B8['18'][i, j]) for j in range(8)] for i in range(8)])
    Hd_8 = mp.matrix([[mp.conj(B8['38'][i, j] + (mp.mpf(1) / 8) * B8['25'][i, j]) for j in range(8)] for i in range(8)])
    Hl_8 = mp.matrix([[mp.conj(B8['25'][i, j]) for j in range(8)] for i in range(8)])
    H_ent = lambda B_8, ia, ib: (R_mp[ia].T * B_8 * R_mp[ib])[0, 0]
    sw_r = lambda r: SQRT50[nl.mir_of(r, 'max_place')]

    B0 = mp.zeros(20, 20); Mss = mp.zeros(20, 20)
    for i, j, a, b, h, pi, ilb in nl.NEU_D:
        B0[i, j] += nl.eps(a, b) * nl.sgm(h) * H_ent(Hnu_8, nl.INDEX[a], nl.INDEX[b]) * sw_r(a) * sw_r(b)
    for i, j, a, b, s in nl.NEU_M:
        Mss[i, j] += nl.eps(a, b) * nl.sgm(s) * H_ent(Hnu_8, nl.INDEX[a], nl.INDEX[b]) * sw_r(a) * sw_r(b)

    # Also test exact Stage-4 linear algebra on converted float64 B0_f, Mss_f
    B0_conv = mp.matrix([[mp.mpc(complex(B0_f[i, j]).real, complex(B0_f[i, j]).imag) for j in range(20)] for i in range(20)])
    Mss_conv = mp.matrix([[mp.mpc(complex(Mss_f[i, j]).real, complex(Mss_f[i, j]).imag) for j in range(20)] for i in range(20)])

    def stage4_mp50(B0_mat, Mss_mat):
        # Solve Mss * X = B0^H column-wise using mp.lu_solve
        X = mp.zeros(20, 20)
        B0H = B0_mat.H
        for col in range(20):
            rhs = mp.matrix([[B0H[r, col]] for r in range(20)])
            sol = mp.lu_solve(Mss_mat, rhs)
            for r in range(20):
                X[r, col] = sol[r, 0]
        Me = -B0_mat * X
        G20 = herm(Me * Me.H)
        G20i = mp.inverse(G20)
        G10_sub = herm(mp.matrix([[G20i[i, j] for j in range(10)] for i in range(10)]))
        G10 = herm(mp.inverse(G10_sub))
        ev10, U10 = mp.eighe(G10)
        cols10 = []
        for k in range(10):
            col = [U10[i, k] for i in range(10)]
            im = max(range(10), key=lambda i: float(abs(col[i])))
            ph = mp.conj(col[im]) / abs(col[im])
            col = [x * ph for x in col]
            nv = mp.sqrt(sum(abs(x)**2 for x in col))
            cols10.append([x / nv for x in col])
        Gnu = herm(mp.inverse(mp.matrix([[G20i[r, c] for c in Pcp_IDX] for r in Pcp_IDX])))
        evn, Unu = mp.eighe(Gnu)
        r21 = (evn[1] - evn[0]) / (evn[2] - evn[0])
        res_g20 = mp.norm(G20 * G20i - mp.eye(20))
        return ev10, cols10, evn, Unu, r21, res_g20

    ev10_50, cols10, evn_50, Unu_50, r21_50, res_g20 = stage4_mp50(B0, Mss)
    ev10_c, cols10_c, evn_c, Unu_c, r21_c, _ = stage4_mp50(B0_conv, Mss_conv)

    # Full 50-digit Stage 2/3 charged sector
    v0_50, v8_50 = cols10[0], cols10[8]
    vd_50 = [v0_50[i] - v8_50[i] / M1_m for i in range(10)]
    nd = mp.sqrt(sum(abs(x)**2 for x in vd_50))
    vd_50 = [x / nd for x in vd_50]

    def mk50(B_8, rows, cols_r, Hs, v10_v, cal=None, ru=None, is_lep=False):
        M = mp.zeros(len(rows), len(cols_r))
        for i, a in enumerate(rows):
            rs = nl.eps(nl.W_TICK, ru[i]) if ru is not None else 1
            ia = nl.INDEX[a]
            for j, b in enumerate(cols_r):
                ib = nl.INDEX[b]
                if nl.INNER[ia, ib] != -1: continue
                h = e8.neg(nl.add(a, b))
                if h not in Hs: continue
                cs = nl.eps(nl.W_ROOT, cal[j]) if cal is not None else 1
                vh = mp.conj(v10_v[nl.PIDX[nl.P_LB0[h]]]) if h in nl.P_LB0 else v10_v[nl.PIDX[nl.P_L0[h]]]
                iL, iR = (ib, ia) if is_lep else (ia, ib)
                u = (u_sym50[iL] - u_sym50[iR]) / (1 - u_sym50[iL] * u_sym50[iR])
                mw = (1 - u) / (1 + u)
                M[i, j] += rs * cs * nl.eps(a, b) * nl.sgm(h) * vh * H_ent(B_8, ia, ib) * sw_r(b) * mw
        return M

    qu5 = nl.get_pl(nl.d8['QUc'][0], Pc + list(P0)); uc5 = nl.get_pl(nl.d8['UCc'][0], Pc + list(P0))
    qd5 = nl.get_pl(nl.d8['QDc'][0], Pc + list(P0)); dc10 = nl.get_pl(nl.d8['DCc'][0], P10_ORD)
    ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0)); lm10 = nl.get_pl(nl.d8['LM'], P10_ORD)
    cal10 = [nl.L0[pr] for pr in P10_ORD]
    U5 = mk50(Hu_8, qu5, uc5, H_UP_ALL, v0_50)
    D5 = mk50(Hd_8, qd5, dc10, H_DN_ALL, vd_50, None, qu5)
    L5 = mk50(Hl_8, ec5, lm10, H_DN_ALL, v0_50, cal10, None, True)

    U_sch = U5[:3, 3:5] * mp.inverse(U5[3:5, 3:5]) * U5[3:5, :3]
    # Singular value svdvals(U_sch)[0] = sqrt(max eig(U_sch * U_sch^H))
    ev_Us, _ = mp.eighe(herm(U_sch * U_sch.H))
    xi_u = mp.sqrt(mp.re(ev_Us[ev_Us.rows - 1])) / abs(U_sch[2, 2])
    D2h = D5[3:, 3:]; D_sch = D5[:3, 3:] * (D2h.H * mp.inverse(D2h * D2h.H)) * D5[3:, :3]
    L2h = L5[3:, 3:]; L_sch = L5[:3, 3:] * (L2h.H * mp.inverse(L2h * L2h.H)) * L5[3:, :3]

    s10 = [1 / M1_m, 1 / M2_m, mp.mpf(1)]
    sdc = [c25_m, 1 / B_m, B_m]
    Uc = mp.matrix([[s10[i] * s10[j] * (U5[i, j] - xi_u * mp.exp(-1j * Phi_m) * U_sch[i, j]) for j in range(3)] for i in range(3)])
    Dc = mp.matrix([[s10[i] * sdc[j] * (D5[i, j] - mp.exp(1j * wd * Phi_m) * D_sch[i, j]) for j in range(3)] for i in range(3)])
    Lc = mp.matrix([[s10[i] * (L5[i, j] - mp.exp(1j * wl * Phi_m) * L_sch[i, j]) for j in range(3)] for i in range(3)])

    evU, UU = mp.eighe(herm(Uc * Uc.H))
    evD, UD = mp.eighe(herm(Dc * Dc.H))
    evL, _ = mp.eighe(herm(Lc * Lc.H))
    _, Ue = mp.eighe(herm(Lc.H * Lc))
    mU = [mp.sqrt(mp.re(evU[i])) * mp.pi for i in range(3)]
    mD = [mp.sqrt(mp.re(evD[i])) for i in range(3)]
    mL = [mp.sqrt(mp.re(evL[i])) for i in range(3)]
    V, Up = UU.H * UD, Ue.H * Unu_50
    s13 = abs(Up[0, 2])**2; c13 = 1 - s13
    Qc = V[0, 1] * V[1, 2] * mp.conj(V[0, 2]) * mp.conj(V[1, 1])
    J = mp.im(Qc)
    V01, V12, V02, V10 = abs(V[0, 1]), abs(V[1, 2]), abs(V[0, 2]), abs(V[1, 0])
    c13q = mp.sqrt(1 - V02**2); s12q = V01 / c13q; c12q = mp.sqrt(1 - s12q**2); s23q = V12 / c13q; c23q = mp.sqrt(1 - s23q**2)
    sin_dq = J / (s12q * c12q * s23q * c23q * c13q * c13q * V02)
    cos_dq = (V10**2 - (s12q**2 * c23q**2 + c12q**2 * s23q**2 * V02**2)) / (2 * s12q * c12q * s23q * c23q * V02)
    d_ckm50 = mp.atan2(sin_dq, cos_dq) * 180 / mp.pi
    preds50 = [mU[1]/mU[0], mU[2]/mU[1], mD[1]/mD[0], mD[2]/mD[1], mL[1]/mL[0], mL[2]/mL[1],
               mD[2]/mU[2], mL[2]/mD[2], V01, V12, V02, abs(J),
               abs(Up[0, 1])**2 / c13, abs(Up[1, 2])**2 / c13, s13, r21_50]
    chi2_50 = mp.re(sum((mp.log(preds50[i] / mp.mpf(tgt16[i])) / mp.mpf(SIGMA17_PDG[i]))**2 for i in range(16)))
    chi2_50 += mp.re((mp.log(d_ckm50 / mp.mpf(NUFIT24['d_ckm'])) / mp.mpf(SIGMA17_PDG[16]))**2)

    ev10_rel = max(abs(mp.re(ev10_50[i]) - mp.mpf(ev10_64[i])) / abs(mp.re(ev10_50[i])) for i in range(10))
    ev10_crel = max(abs(mp.re(ev10_c[i]) - mp.mpf(ev10_64[i])) / abs(mp.re(ev10_c[i])) for i in range(10))
    v0_diff = mp.sqrt(sum(abs(v0_50[i] - mp.mpc(complex(v0_64[i]).real, complex(v0_64[i]).imag))**2 for i in range(10)))
    v8_diff = mp.sqrt(sum(abs(v8_50[i] - mp.mpc(complex(v8_64[i]).real, complex(v8_64[i]).imag))**2 for i in range(10)))
    v0_cdiff = mp.sqrt(sum(abs(cols10_c[0][i] - mp.mpc(complex(v0_64[i]).real, complex(v0_64[i]).imag))**2 for i in range(10)))
    v8_cdiff = mp.sqrt(sum(abs(cols10_c[8][i] - mp.mpc(complex(v8_64[i]).real, complex(v8_64[i]).imag))**2 for i in range(10)))
    evn_rel = max(abs(mp.re(evn_50[i]) - mp.mpf(evn_64[i])) / abs(mp.re(evn_50[i])) for i in range(3))
    Unu_abs_diff = max(abs(abs(Unu_50[i, j]) - abs(Unu_64[i, j])) for i in range(3) for j in range(3))
    r21_diff = abs(mp.re(r21_50) - mp.mpf(r21_64))
    chi2_diff = abs(chi2_50 - mp.mpf(chi2_64))
    return dict(
        elapsed=time.time() - t0, cond_G10_50=float(mp.re(ev10_50[ev10_50.rows - 1]) / mp.re(ev10_50[0])),
        res_g20=float(res_g20), ev10_rel=float(ev10_rel), ev10_crel=float(ev10_crel),
        v0_diff=float(v0_diff), v8_diff=float(v8_diff), v0_cdiff=float(v0_cdiff), v8_cdiff=float(v8_cdiff),
        evn_rel=float(evn_rel), Unu_abs_diff=float(Unu_abs_diff),
        r21_diff=float(r21_diff), chi2_50=float(chi2_50), chi2_diff=float(chi2_diff),
    )


def main():
    t_start = time.time()
    print("=== PRE-RUN PREDICTIONS (TRACK 2 HOSTILE SELF-AUDIT) ===")
    print("P1: Colors c=0,1,2, color-summed GU/GD, and SU(3)-rotated GU_rot/GD_rot give identical chi2=7.3759 (diff < 1e-12).")
    print("P2: v0 is dominated by P0=('4','X'); v8 by a CROSS/Pcp pair; theta=pi hits chi2=7.3759 while theta=0 degrades (>20); raw eigh without canon_vecs shifts relative phase & chi2.")
    print("P3: Despite cond(G_10)~3.6e8, 50-digit mpmath matches float64 to <1e-7 on ev10/v0/v8 and <1e-6 on chi2.")
    print("P4: All 9 structural ablations degrade chi2 strongly (>25); RGE_1loop shifts chi2 (>5); RGE_nsteps600 changes chi2 <0.01; all constant neighbors worsen chi2.")

    B0s, Msss, ts = _make_tier1_ctx()
    e8_ph = compute_e8_phase_ratio()
    tgt16, g16, _, _ = load_sm_1e16_boundary(1e16, 0.1180, 172.57)
    g1, g2, g3 = g16[:3]
    delta = (g2**2 + g3**2) / 8.0
    chi2_base, m17_base, pulls_base, _, _, dck_base, info_base = evaluate_0p(delta, B0s, Msss, ts, g16, tgt16, e8_ph, 'Gauge-1.389')
    lam38 = nl._salem(38)
    B, Phi, c25, M2, M1, wd, wl = info_base['B'], info_base['Phi'], info_base['c25'], info_base['M2'], info_base['M1'], info_base['wd'], info_base['wl']

    # --- AUDIT 1: Color c=0,1,2 & Random SU(3)_c ---
    print("\n=== AUDIT 1: COLOR c=0,1,2 & RANDOM SU(3)_c GAUGE INVARIANCE ===")
    B0_m = B0s['38'] + c25 * B0s['25']; Mss_m = Msss['38'] + c25 * Msss['25']
    Me = -B0_m @ la.inv(Mss_m) @ B0_m.conj().T
    U_sv, sv, _ = la.svd(Me)
    G20i = (U_sv * (1.0 / np.maximum(sv, 1e-120)**2)) @ U_sv.conj().T
    G10 = la.pinvh(0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T))
    ev10_64, U10_raw = np.linalg.eigh(0.5 * (G10 + G10.conj().T))
    U10_can = canon_vecs(U10_raw)
    Gnu = la.inv(G20i[np.ix_(Pcp_IDX, Pcp_IDX)])
    evn_64, Unu_64 = np.linalg.eigh(0.5 * (Gnu + Gnu.conj().T))
    r21_64 = float((evn_64[1] - evn_64[0]) / max(1e-30, evn_64[2] - evn_64[0]))
    v0, v8 = U10_can[:, 0], U10_can[:, 8]
    vd = (v0 + (-1.0 / M1) * v8); vd /= la.norm(vd)
    s10 = np.array([1.0 / M1, 1.0 / M2, 1.0]); sdc = np.array([c25, 1.0 / B, B])
    Hu = (B_RAW['25'] - (1.0 / 3.0) * B_RAW['18']).conj()
    Hd = (B_RAW['38'] + (1.0 / 8.0) * B_RAW['25']).conj()
    Hl = B_RAW['25'].conj()
    ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0)); lm10 = nl.get_pl(nl.d8['LM'], P10_ORD); cal10 = [nl.L0[pr] for pr in P10_ORD]
    L5 = mk_m(Hl, ec5, lm10, H_DN_ALL, v0, 'N_sym', cal10, None, True)
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * wl * Phi) * (L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]))

    Uc_list, Dc_list = [], []
    for c in range(3):
        qu5 = nl.get_pl(nl.d8['QUc'][c], Pc + list(P0)); uc5 = nl.get_pl(nl.d8['UCc'][c], Pc + list(P0))
        qd5 = nl.get_pl(nl.d8['QDc'][c], Pc + list(P0)); dc10 = nl.get_pl(nl.d8['DCc'][c], P10_ORD)
        U5c = mk_m(Hu, qu5, uc5, H_UP_ALL, v0, 'N_sym')
        D5c = mk_m(Hd, qd5, dc10, H_DN_ALL, vd, 'N_sym', None, qu5[:5])
        U_sch_c = U5c[:3, 3:5] @ la.inv(U5c[3:5, 3:5]) @ U5c[3:5, :3]
        xi_u_c = float(la.svdvals(U_sch_c)[0] / abs(U_sch_c[2, 2]))
        D_sch_c = D5c[:3, 3:] @ la.pinv(D5c[3:, 3:]) @ D5c[3:, :3]
        Uc_c = (s10[:, None] * s10[None, :]) * (U5c[:3, :3] - xi_u_c * np.exp(-1j * Phi) * U_sch_c)
        Dc_c = (s10[:, None] * sdc[None, :]) * (D5c[:3, :3] - np.exp(1j * wd * Phi) * D_sch_c)
        Uc_list.append(Uc_c); Dc_list.append(Dc_c)
        c2, m17, dck, pmns, dpm, _ = score_from_grams(Uc_c @ Uc_c.conj().T, Dc_c @ Dc_c.conj().T, Lc, Unu_64, r21_64, tgt16)
        print(f"  c={c}: chi2={c2:.8f}, max17={m17:.6f}x, d_ckm={dck:.4f}, s2_12={pmns[0]:.5f}, s2_23={pmns[1]:.5f}, s2_13={pmns[2]:.5f}, d_pmns={dpm:.2f}")

    GU_sum = sum(U @ U.conj().T for U in Uc_list) / 3.0
    GD_sum = sum(D @ D.conj().T for D in Dc_list) / 3.0
    c2_sum, m17_sum, dck_sum, pmns_sum, dpm_sum, _ = score_from_grams(GU_sum, GD_sum, Lc, Unu_64, r21_64, tgt16)
    print(f"  sum_c/3: chi2={c2_sum:.8f}, max17={m17_sum:.6f}x, d_ckm={dck_sum:.4f}, PMNS=({pmns_sum[0]:.5f},{pmns_sum[1]:.5f},{pmns_sum[2]:.5f}), d_pmns={dpm_sum:.2f}")

    rng = np.random.default_rng(2101)
    Z = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    Q_u, R_u = np.linalg.qr(Z)
    V_su3 = Q_u @ np.diag(np.conj(np.diag(R_u)) / np.abs(np.diag(R_u)))
    V_su3 /= np.linalg.det(V_su3) ** (1.0 / 3.0)
    Uc_rot = [sum(V_su3[c, b] * Uc_list[b] for b in range(3)) for c in range(3)]
    Dc_rot = [sum(V_su3[c, b] * Dc_list[b] for b in range(3)) for c in range(3)]
    for c in range(3):
        c2r, m17r, dckr, pmnsr, _, _ = score_from_grams(Uc_rot[c] @ Uc_rot[c].conj().T, Dc_rot[c] @ Dc_rot[c].conj().T, Lc, Unu_64, r21_64, tgt16)
        print(f"  SU3_rot(unaligned) c={c}: chi2={c2r:.4f}, max17={m17r:.6f}x, d_ckm={dckr:.4f}")
    GU_rot = sum(U @ U.conj().T for U in Uc_rot) / 3.0
    GD_rot = sum(D @ D.conj().T for D in Dc_rot) / 3.0
    c2_rs, m17_rs, dck_rs, pmns_rs, _, _ = score_from_grams(GU_rot, GD_rot, Lc, Unu_64, r21_64, tgt16)
    print(f"  SU3_rot(unaligned) sum_c/3: chi2={c2_rs:.4f}, ||GU_rot-GU_sum||={la.norm(GU_rot-GU_sum):.2e}, ||Uc1-Uc0||={la.norm(Uc_list[1]-Uc_list[0]):.2e}, ||Uc2-Uc0||={la.norm(Uc_list[2]-Uc_list[0]):.2e}")
    # Gauge-align c=2 Q_L sign S2=diag(1,1,-1), U_R=S2, D_R=diag(-1,1,1) and c=1 U_L=-I:
    S2 = np.diag([1.0, 1.0, -1.0]); SRd = np.diag([-1.0, 1.0, 1.0])
    Uc_al = [Uc_list[0], -Uc_list[1], S2 @ Uc_list[2] @ S2]
    Dc_al = [Dc_list[0], Dc_list[1], S2 @ Dc_list[2] @ SRd]
    Uc_al_rot = [sum(V_su3[c, b] * Uc_al[b] for b in range(3)) for c in range(3)]
    Dc_al_rot = [sum(V_su3[c, b] * Dc_al[b] for b in range(3)) for c in range(3)]
    GU_al = sum(U @ U.conj().T for U in Uc_al_rot) / 3.0
    GD_al = sum(D @ D.conj().T for D in Dc_al_rot) / 3.0
    c2_al, m17_al, *_ = score_from_grams(GU_al, GD_al, Lc, Unu_64, r21_64, tgt16)
    c2_al0, m17_al0, *_ = score_from_grams(Uc_al_rot[0] @ Uc_al_rot[0].conj().T, Dc_al_rot[0] @ Dc_al_rot[0].conj().T, Lc, Unu_64, r21_64, tgt16)
    print(f"  SU3_rot(gauge-aligned): c0 chi2={c2_al0:.8f} (max17={m17_al0:.6f}x), sum_c/3 chi2={c2_al:.8f} (|dchi2|={abs(c2_al-chi2_base):.2e}, ||GD_al-GD0||={la.norm(GD_al-Dc_list[0]@Dc_list[0].conj().T):.2e})")

    # --- AUDIT 2: v8 CANONICAL PHASE & THETA SWEEP ---
    print("\n=== AUDIT 2: v_8 CANONICAL PHASE AUDIT & RELATIVE PHASE SWEEP ===")
    for k, name in ((0, 'v_0'), (8, 'v_8')):
        idx = int(np.argmax(np.abs(U10_raw[:, k])))
        print(f"  {name}: dom PAIRS[{idx}]={nl.PAIRS[idx]}, |mag|={abs(U10_raw[idx, k]):.6f}, raw_eigh_phase={np.angle(U10_raw[idx, k]):+.6f} rad ({math.degrees(np.angle(U10_raw[idx, k])):+.2f} deg), canon_phase={np.angle(U10_can[idx, k]):+.6f}")
    chi2_raw = eval_custom_0p(delta, B0s, Msss, ts, g16, tgt16, raw_eigh=True)[0]
    thetas = np.linspace(0.0, 2.0 * math.pi, 36, endpoint=False)
    sweep = [eval_custom_0p(delta, B0s, Msss, ts, g16, tgt16, theta_vd=th)[0] for th in thetas]
    imin, imax = int(np.argmin(sweep)), int(np.argmax(sweep))
    print(f"  raw_eigh(no canon_vecs): chi2={chi2_raw:.6f} vs canon_vecs chi2={chi2_base:.6f} (rel_phase_shift={(np.angle(U10_raw[int(np.argmax(np.abs(U10_raw[:,8]))),8]) - np.angle(U10_raw[int(np.argmax(np.abs(U10_raw[:,0]))),0])):.4f} rad)")
    print(f"  theta sweep (36 pts): min={sweep[imin]:.4f} @ {math.degrees(thetas[imin]):.1f}deg, max={sweep[imax]:.4f} @ {math.degrees(thetas[imax]):.1f}deg")
    print(f"  theta=0: {sweep[0]:.4f}, pi/2: {sweep[9]:.4f}, pi: {sweep[18]:.4f}, 3pi/2: {sweep[27]:.4f}")

    # --- AUDIT 3: 50-DIGIT MPMATH CERTIFICATION ---
    print("\n=== AUDIT 3: 50-DIGIT MPMATH CERTIFICATION OF STAGE 4 ===")
    mp50 = run_mp50_audit(delta, B0_m, Mss_m, c25, g16, tgt16, v0, v8, ev10_64, evn_64, r21_64, Unu_64, chi2_base)
    print(f"  cond(G_10)_64={np.linalg.cond(G10):.3e}, cond(G_10)_50={mp50['cond_G10_50']:.3e}, ||G20*G20^-1 - I||_50={mp50['res_g20']:.2e} (elapsed={mp50['elapsed']:.2f}s)")
    print(f"  exact-50 vs f64: max|d_ev10|/ev10={mp50['ev10_rel']:.3e}, ||dv0||={mp50['v0_diff']:.3e}, ||dv8||={mp50['v8_diff']:.3e}")
    print(f"  exact-50 vs f64: max|d_evn|/evn={mp50['evn_rel']:.3e}, max|d|Unu||={mp50['Unu_abs_diff']:.3e}, |dr21|={mp50['r21_diff']:.3e}, |d_chi2|={mp50['chi2_diff']:.3e} (chi2_50={mp50['chi2_50']:.8f})")
    print(f"  conv-50  vs f64: max|d_ev10|/ev10={mp50['ev10_crel']:.3e}, ||dv0||={mp50['v0_cdiff']:.3e}, ||dv8||={mp50['v8_cdiff']:.3e}")

    # --- AUDIT 4: INGREDIENT ABLATIONS, RGE PRECISION & NEIGHBOR CONSTANTS ---
    print("\n=== AUDIT 4: INGREDIENT ABLATIONS & RGE PRECISION ===")
    def mk_ts_custom(Hu_m, Hd_m, Hl_m, mod='N_sym', use_ru=True, use_cs=True, use_sw=True):
        qu5 = nl.get_pl(nl.d8['QUc'][0], Pc + list(P0)); uc5 = nl.get_pl(nl.d8['UCc'][0], Pc + list(P0))
        qd5 = nl.get_pl(nl.d8['QDc'][0], Pc + list(P0)); dc10 = nl.get_pl(nl.d8['DCc'][0], P10_ORD)
        ec5 = nl.get_pl(nl.d8['EC'], Pc + list(P0)); lm10 = nl.get_pl(nl.d8['LM'], P10_ORD)
        cal10 = [nl.L0[pr] for pr in P10_ORD]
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
                    sw = nl.SQRT[nl.mir_of(b, 'max_place')] if use_sw else 1.0
                    u_arr = nl.ORB_U if mod == 'N' else None
                    if mod == 'none':
                        mw = 1.0
                    else:
                        from sims.run2054.run import mod_wt
                        iL, iR = (ib, ia) if is_lep else (ia, ib)
                        mw = mod_wt(mod, iL, iR)
                    T[pk, i, j] += rs * cs * nl.eps(a, b) * nl.sgm(h) * Hm[ia, ib] * sw * mw
            return T
        return dict(
            TU=mk_b(Hu_m, qu5, uc5, H_UP_ALL),
            TD=mk_b(Hd_m, qd5, dc10, H_DN_ALL, None, qu5 if use_ru else None),
            TL=mk_b(Hl_m, ec5, lm10, H_DN_ALL, cal10 if use_cs else None, None, True),
        )

    def precompute_neu_custom(H_dict, conj_flag=True):
        B0_o, Mss_o = {}, {}
        for k in ('38', '25'):
            Hm = H_dict[k].conj() if conj_flag else H_dict[k]
            B0_x = np.zeros((20, 20), np.complex128); Mss_x = np.zeros((20, 20), np.complex128)
            for i, j, a, b, h, pi, ilb in nl.NEU_D:
                w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
                B0_x[i, j] += nl.eps(a, b) * nl.sgm(h) * Hm[nl.INDEX[a], nl.INDEX[b]] * w
            for i, j, a, b, s in nl.NEU_M:
                w = nl.SQRT[nl.mir_of(a, 'max_place')] * nl.SQRT[nl.mir_of(b, 'max_place')]
                Mss_x[i, j] += nl.eps(a, b) * nl.sgm(s) * Hm[nl.INDEX[a], nl.INDEX[b]] * w
            B0_o[k] = B0_x; Mss_o[k] = Mss_x
        return B0_o, Mss_o

    H_RAW = {'18': nl.H_BASE['18_J18'], '25': nl.H_BASE['25_J25'], '38': nl.H_BASE['K8inv']}
    tgt_1L, g_1L = get_sm_3L_Mt(1e16, two_loop=False, nsteps=240)
    tgt_600, g_600 = get_sm_3L_Mt(1e16, two_loop=True, nsteps=600)
    ablations = [
        ('baseline',      eval_custom_0p(delta, B0s, Msss, ts, g16, tgt16)),
        ('no_rs',         eval_custom_0p(delta, B0s, Msss, mk_ts_custom(Hu, Hd, Hl, use_ru=False), g16, tgt16)),
        ('no_cs',         eval_custom_0p(delta, B0s, Msss, mk_ts_custom(Hu, Hd, Hl, use_cs=False), g16, tgt16)),
        ('no_W10_sym',    eval_custom_0p(delta, *precompute_neu_custom(H_RAW, True),
                                         mk_ts_custom((H_RAW['25']-(1/3)*H_RAW['18']).conj(), (H_RAW['38']+(1/8)*H_RAW['25']).conj(), H_RAW['25'].conj()), g16, tgt16)),
        ('no_Nsym',       eval_custom_0p(delta, B0s, Msss, mk_ts_custom(Hu, Hd, Hl, mod='none'), g16, tgt16)),
        ('no_Dsqrt',      eval_custom_0p(delta, B0s, Msss, mk_ts_custom(Hu, Hd, Hl, use_sw=False), g16, tgt16)),
        ('no_H18',        eval_custom_0p(delta, B0s, Msss, mk_ts_custom(B_RAW['25'].conj(), Hd, Hl), g16, tgt16)),
        ('no_Hd25',       eval_custom_0p(delta, B0s, Msss, mk_ts_custom(Hu, B_RAW['38'].conj(), Hl), g16, tgt16)),
        ('no_cd',         eval_custom_0p(delta, B0s, Msss, ts, g16, tgt16, cd_on=False)),
        ('no_conj_Hnu',   eval_custom_0p(delta, *precompute_neu_custom(B_RAW, False), ts, g16, tgt16)),
        ('RGE_1loop',     eval_custom_0p((g_1L[1]**2 + g_1L[2]**2)/8.0, B0s, Msss, ts, g_1L, tgt_1L)),
        ('RGE_nsteps600', eval_custom_0p((g_600[1]**2 + g_600[2]**2)/8.0, B0s, Msss, ts, g_600, tgt_600)),
    ]
    for name, res in ablations:
        c2, m17, worst = res[0], res[1], res[2]
        print(f"  {name:14s}: chi2={c2:10.4f}  dchi2={c2 - chi2_base:+10.4f}  max17={m17:8.4f}x  worst={worst}")

    print("\n=== NEIGHBORING CONSTANTS PERTURBATIONS ===")
    for label, grid in [
        ('B0',       [(str(v), dict(B0_p=v)) for v in (9.0, 10.0, 11.0)]),
        ('Phi0',     [(lbl, dict(Phi0_p=v)) for lbl, v in (('pi/3', math.pi/3), ('pi/2', math.pi/2), ('2pi/3', 2*math.pi/3))]),
        ('tanb',     [(lbl, dict(tanb_p=v)) for lbl, v in (('3.0', 3.0), ('pi', math.pi), ('e', math.e))]),
        ('M1/M2^2',  [(lbl, dict(r_m1=v)) for lbl, v in (('1.0', 1.0), ('2.0', 2.0), ('phi^2', PHI_GOLD**2), ('3.0', 3.0))]),
    ]:
        parts = []
        for lbl, kw in grid:
            c2, m17, worst, *_ = eval_custom_0p(delta, B0s, Msss, ts, g16, tgt16, **kw)
            parts.append(f"{lbl}: chi2={c2:.4f} (max17={m17:.3f}x)")
        print(f"  {label:8s}: " + " | ".join(parts))

    print(f"\nTOTAL WALL TIME: {time.time() - t_start:.2f}s")


if __name__ == '__main__':
    main()
