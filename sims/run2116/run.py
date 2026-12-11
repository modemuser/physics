"""Run 2116: Stage-4 Mode-8 Origin (Amplitude & Basis-Free Phase) and Zero-Parameter Neutrino M_ss."""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS',
           'VECLIB_MAXIMUM_THREADS', 'NUMEXPR_NUM_THREADS'):
    os.environ[_v] = '1'
import json, math, sys, time, warnings
sys.dont_write_bytecode = True
warnings.filterwarnings('ignore')

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
if ROOT not in sys.path:
    sys.path.insert(0, ROOT)

import numpy as np
import scipy.linalg as la
from scipy.optimize import minimize_scalar

import sims.neu_lib as nl
from sims.run2054.run import (
    CROSS, NAMES17, P0, Pcp_IDX, canon_vecs, eval_from_mats, score17, _run_sm_rge,
)
from sims.run2057.run import SIGMA17_PDG, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2113.run import load_pdg2026, load_sm_boundary_pdg26
from scripts.certify_paper_identity import RHO

LAM38 = nl._salem(38)


def build_stage4(B0s, Msss, c25):
    """Build Stage-4 matrices and exact eigenvalues for G_10, G_nu, M_eff."""
    B0 = B0s['38'] + c25 * B0s['25']
    Mss = Msss['38'] + c25 * Msss['25']
    Me = -B0 @ la.inv(Mss) @ B0.conj().T
    U, sv_me, _ = la.svd(Me)
    G20i = (U * (1.0 / np.maximum(sv_me, 1e-120) ** 2)) @ U.conj().T
    G10 = la.pinvh(0.5 * (G20i[:10, :10] + G20i[:10, :10].conj().T))
    ev10, U10_raw = np.linalg.eigh(0.5 * (G10 + G10.conj().T))
    U10 = canon_vecs(U10_raw)
    Gnu_sub = 0.5 * (G20i[np.ix_(Pcp_IDX, Pcp_IDX)] + G20i[np.ix_(Pcp_IDX, Pcp_IDX)].conj().T)
    Gnu = la.inv(Gnu_sub)
    evn, Unu = np.linalg.eigh(0.5 * (Gnu + Gnu.conj().T))
    r21 = float((evn[1] - evn[0]) / max(1e-30, evn[2] - evn[0]))
    return dict(B0=B0, Mss=Mss, Me=Me, sv_me=sv_me, G10=G10, ev10=ev10, U10=U10,
                Gnu=Gnu, evn=evn, Unu=Unu, r21=r21)


def make_yukawa_ctx(lam, g16, tgt26, dck_ref, B0s, Msss, ts):
    """Build Stage-3/4 evaluation context for a given algebraic constant lam."""
    g1, g2, g3 = g16[:3]
    a1, a2, a3 = g1**2 / (4 * math.pi), g2**2 / (4 * math.pi), g3**2 / (4 * math.pi)
    wd_g, wl_g = 3.0 * (a3 + a1 / 15.0), 2.0 * (a2 + 3.0 * a1 / 20.0)
    wd, wl = wd_g / (wd_g + wl_g), wl_g / (wd_g + wl_g)
    delta = (g2**2 + g3**2) / 8.0
    B = 10.0 / math.cos(delta)
    Phi = 0.5 * math.pi + delta
    c25 = (lam**6) / B
    M2 = B**lam
    M1 = (PHI_GOLD**2) * (M2**2)
    s4 = build_stage4(B0s, Msss, c25)
    v0, v8 = s4['U10'][:, 0], s4['U10'][:, 8]
    U5 = np.tensordot(np.conj(v0), ts['TU'], (0, 0))
    U_sch = U5[:3, 3:5] @ la.inv(U5[3:5, 3:5]) @ U5[3:5, :3]
    xi_u = float(la.svdvals(U_sch)[0] / abs(U_sch[2, 2]))
    s10 = np.array([1.0 / M1, 1.0 / M2, 1.0])
    sdc = np.array([c25, 1.0 / B, B])
    Uc = (s10[:, None] * s10[None, :]) * (U5[:3, :3] - xi_u * np.exp(-1j * Phi) * U_sch)
    L5 = np.tensordot(v0, ts['TL'], (0, 0))
    L_sch = L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * wl * Phi) * L_sch)
    return dict(lam=lam, delta=delta, B=B, Phi=Phi, c25=c25, M2=M2, M1=M1,
                wd=wd, wl=wl, s10=s10, sdc=sdc, Uc=Uc, Lc=Lc, v0=v0, v8=v8,
                s4=s4, ts=ts, tgt26=tgt26, dck_ref=dck_ref)


def yd_of(ctx, eps, theta_rad):
    """Compute D_5, D_sch, Y_d = (3/5) D_c at v_d = norm(v_0 + eps e^{i theta} v_8)."""
    vd = ctx['v0'] + eps * np.exp(1j * theta_rad) * ctx['v8']
    vd /= la.norm(vd)
    D5 = np.tensordot(vd, ctx['ts']['TD'], (0, 0))
    D_sch = D5[:3, 3:] @ la.pinv(D5[3:, 3:]) @ D5[3:, :3]
    Dc = (ctx['s10'][:, None] * ctx['sdc'][None, :]) * (D5[:3, :3] - np.exp(1j * ctx['wd'] * ctx['Phi']) * D_sch)
    return 0.6 * Dc, Dc, D5, D_sch


def score_theta(ctx, eps, theta_rad):
    """Evaluate 17-observable PDG26 scorecard at (eps, theta_rad)."""
    _, Dc, _, _ = yd_of(ctx, eps, theta_rad)
    _, f16, pr16, dck, _ = eval_from_mats(ctx['Uc'], Dc, ctx['Lc'], ctx['s4']['Unu'], ctx['s4']['r21'], ctx['tgt26'], math.pi)
    m17, _ = score17(f16, dck, ctx['dck_ref'])
    dt = math.log(dck / ctx['dck_ref']) if dck > 5.0 else -5.0 - (5.0 - dck) / 50.0
    pulls = np.append(np.log(np.maximum(pr16 / ctx['tgt26'], 1e-12)) / SIGMA17_PDG[:16], dt / SIGMA17_PDG[16])
    return float(np.sum(pulls**2)), m17, dck


def first_order_angles(fn, eps=1e-7):
    """Extract theta_ascent, theta_descent (deg in [0,360)) for any real scalar fn(eps, theta)."""
    df_re = (fn(eps, 0.0) - fn(-eps, 0.0)) / (2.0 * eps)
    df_im = (fn(eps, 0.5 * math.pi) - fn(-eps, 0.5 * math.pi)) / (2.0 * eps)
    c = df_re - 1j * df_im  # df = eps * Re(e^{i theta} * c)
    th_asc = (-math.degrees(np.angle(c))) % 360.0
    th_dsc = (th_asc + 180.0) % 360.0
    return th_dsc, th_asc, float(abs(c))


def complex_angles(z, is_conj=False):
    """Return (theta_neg, theta_pos) in deg making e^{i theta} z (or conj) real <0 and >0, or None if |z|~0."""
    if abs(z) <= 1e-12:
        return None
    sh = math.degrees(np.angle(z)) if is_conj else -math.degrees(np.angle(z))
    return (sh + 180.0) % 360.0, sh % 360.0


def run_part_a(ctx_rho, ctx_38):
    """Part A: Amplitude 1/M_1 & Basis-Free Phase Rules."""
    print("=== PART A.1: G_10 SPECTRUM, RATIOS, PERTURBATIVE COUPLINGS & c_d^opt ===")
    out_a1 = {}
    for tag, ctx in [('rho', ctx_rho), ('lam38', ctx_38)]:
        s4 = ctx['s4']
        ev = s4['ev10']
        invM1 = 1.0 / ctx['M1']
        print(f"\n[{tag} = {ctx['lam']:.12f}]  1/M_1 = {invM1:.6e}")
        print("  ev(G_10):", " ".join(f"{x:.5e}" for x in ev))
        ratios = {
            'lam0/lam8': ev[0] / ev[8],
            'sqrt(lam0/lam8)': math.sqrt(ev[0] / ev[8]),
            'lam0/lam7': ev[0] / ev[7],
            'sqrt(lam0/lam7)': math.sqrt(ev[0] / ev[7]),
            'lam1/lam8': ev[1] / ev[8],
            '1/cond(G10)=lam0/lam9': ev[0] / ev[9],
            '1/sqrt(cond(G10))': math.sqrt(ev[0] / ev[9]),
            '1/cond(Meff)': float(s4['sv_me'][-1] / s4['sv_me'][0]),
            '1/cond(Meff)^2': float((s4['sv_me'][-1] / s4['sv_me'][0]) ** 2),
            'lam0/Tr(G10)': ev[0] / float(np.sum(ev)),
        }
        for k, v in ratios.items():
            print(f"  {k:22s} = {v:.6e}  (ratio to 1/M_1 = {v / invM1:.4f}x)")

        # Perturbative couplings <v_8 | delta_G | v_0> / (lambda_8 - lambda_0)
        v0, v8, G10 = ctx['v0'], ctx['v8'], s4['G10']
        d_lam = ev[8] - ev[0]
        P_0 = np.zeros((10, 10)); P_0[9, 9] = 1.0
        P_CR = np.zeros((10, 10))
        for pr in CROSS:
            P_CR[nl.PIDX[pr], nl.PIDX[pr]] = 1.0
        Y_op = -0.5 * np.eye(10)  # Exact TL[r].Y == -1/2 for all 10 L_0 states
        D20 = np.diag([nl.DIST[nl.mir_of(r, 'max_place')] for r in nl.S20_L])
        BD = (s4['B0'] @ D20 @ s4['B0'].conj().T)[:10, :10]
        D10 = np.diag([nl.DIST[nl.mir_of(nl.L0[pr], 'max_place')] for pr in nl.PAIRS])
        perts = [
            ('P_0 (raw)', P_0), ('P_0 * lam0', P_0 * ev[0]), ('{P_0,G10}/2', 0.5 * (P_0 @ G10 + G10 @ P_0)),
            ('CR (raw)', P_CR), ('CR * lam0', P_CR * ev[0]), ('{CR,G10}/2', 0.5 * (P_CR @ G10 + G10 @ P_CR)),
            ('Y (-I/2)', Y_op), ('diag(D(m))', D10), ('(B0 D(m) B0^H)[:10]', BD),
        ]
        print(f"  cond(G_10) = {ev[9]/ev[0]:.4e}, cond(M_eff) = {s4['sv_me'][0]/s4['sv_me'][-1]:.4e}, Tr(G_10) = {np.sum(ev):.4e}")
        pert_out = {}
        for nm, op in perts:
            c_cpl = abs(complex(np.vdot(v8, op @ v0))) / d_lam
            print(f"  |<v8|{nm:19s}|v0>|/(lam8-lam0) = {c_cpl:.6e}  ({c_cpl / invM1:.4f}x 1/M_1)")
            pert_out[nm] = c_cpl

        # Continuous c_d^opt scan (both theta=180 and free theta)
        opt_pos = minimize_scalar(lambda cd: score_theta(ctx, cd, math.pi)[0], bounds=(1e-5, 5e-3), method='bounded')
        c2_0, m_0, _ = score_theta(ctx, 0.0, math.pi)
        c2_m1, m_m1, _ = score_theta(ctx, invM1, math.pi)
        print(f"  chi2_17(cd=0) = {c2_0:.4f} (max17={m_0:.4f}x) | chi2_17(1/M_1={invM1:.4e}) = {c2_m1:.4f} (max17={m_m1:.4f}x)")
        print(f"  c_d^opt (th=180) = {opt_pos.x:.6e} ({opt_pos.x / invM1:.4f}x 1/M_1), chi2_17 = {opt_pos.fun:.4f}")
        out_a1[tag] = dict(invM1=invM1, ev10=ev.tolist(), ratios=ratios, perts=pert_out,
                           cd_opt=float(opt_pos.x), chi2_opt=float(opt_pos.fun),
                           chi2_1M1=c2_m1, chi2_cd0=c2_0)

    print("\n=== PART A.2: STRICTLY BASIS-FREE (v8 -> e^{ia} v8 INVARIANT) PHASE RULES (rho) ===")
    ctx = ctx_rho
    invM1 = 1.0 / ctx['M1']
    Yd0, _, D5_0, Ds_0 = yd_of(ctx, 0.0, 0.0)
    _, _, D5_8, _ = yd_of(ctx, 1.0, 0.0)
    D5_8 = np.tensordot(ctx['v8'], ctx['ts']['TD'], (0, 0))
    # First-order decomposition of dY_d and dD_sch at v_0
    dYd_re = (yd_of(ctx, 1e-7, 0.0)[0] - yd_of(ctx, -1e-7, 0.0)[0]) / 2e-7
    dYd_im = (yd_of(ctx, 1e-7, 0.5 * math.pi)[0] - yd_of(ctx, -1e-7, 0.5 * math.pi)[0]) / 2e-7
    dDs_re = (yd_of(ctx, 1e-7, 0.0)[3] - yd_of(ctx, -1e-7, 0.0)[3]) / 2e-7
    dDs_im = (yd_of(ctx, 1e-7, 0.5 * math.pi)[3] - yd_of(ctx, -1e-7, 0.5 * math.pi)[3]) / 2e-7
    K_plus = 0.5 * (dYd_re - 1j * dYd_im)
    K_minus = 0.5 * (dYd_re + 1j * dYd_im)
    Ks_plus = 0.5 * (dDs_re - 1j * dDs_im)
    Ks_minus = 0.5 * (dDs_re + 1j * dDs_im)
    print(f"  Nonlinearity check: ||K_minus||_F / ||K_plus||_F = {la.norm(K_minus)/la.norm(K_plus):.4f} (D_sch anti-holomorphic part!)")
    print(f"  D_sch only:         ||Ks_minus||_F / ||Ks_plus||_F = {la.norm(Ks_minus)/la.norm(Ks_plus):.4f}")

    rules = []
    def add_rule(name, th_deg, mag=None):
        if th_deg is None:
            rules.append(dict(name=name, theta_deg=None, diff_180=None, chi2=None, max17=None, mag=mag))
            return
        diff = (th_deg - 180.0 + 180.0) % 360.0 - 180.0
        c2, m17, _ = score_theta(ctx, invM1, math.radians(th_deg))
        rules.append(dict(name=name, theta_deg=float(th_deg % 360.0), diff_180=float(abs(diff)), chi2=c2, max17=m17, mag=mag))

    # 1. ||Y_d||_F^2 descent/ascent and ||Y_d - Y_d0||_F min/max
    th_d, th_a, _ = first_order_angles(lambda e, t: float(la.norm(yd_of(ctx, e, t)[0]) ** 2))
    add_rule("1a. ||Y_d||_F^2 descent (Tr(Yd0^H dYd)<0)", th_d)
    add_rule("1b. ||Y_d||_F^2 ascent  (Tr(Yd0^H dYd)>0)", th_a)
    th_grid = np.linspace(0.0, 360.0, 720, endpoint=False)
    dnorms = [la.norm(yd_of(ctx, invM1, math.radians(t))[0] - Yd0) for t in th_grid]
    add_rule("1c. ||Y_d(vd)-Y_d0||_F min (at 1/M1)", float(th_grid[int(np.argmin(dnorms))]))
    add_rule("1d. ||Y_d(vd)-Y_d0||_F max (at 1/M1)", float(th_grid[int(np.argmax(dnorms))]))

    # 2. log |det Y_d| descent/ascent
    th_d, th_a, _ = first_order_angles(lambda e, t: math.log(abs(la.det(yd_of(ctx, e, t)[0]))))
    add_rule("2a. log|det Y_d| descent (Re Tr(Yd^-1 dYd)<0)", th_d)
    add_rule("2b. log|det Y_d| ascent  (Re Tr(Yd^-1 dYd)>0)", th_a)

    # 3. Singular values sigma_3 (yb), sigma_2 (ys), sigma_1 (yd), sigma_3/sigma_2
    sv_fn = lambda idx: (lambda e, t: float(la.svdvals(yd_of(ctx, e, t)[0])[2 - idx]))  # sv descending: 0=s3,1=s2,2=s1
    for lbl, fn in [("sigma_3 (y_b)", sv_fn(2)), ("sigma_2 (y_s)", sv_fn(1)), ("sigma_1 (y_d)", sv_fn(0)),
                    ("sigma_3/sigma_2 (yb/ys)", lambda e, t: sv_fn(2)(e, t) / sv_fn(1)(e, t))]:
        th_d, th_a, _ = first_order_angles(fn)
        add_rule(f"3. {lbl} <0 (descent)", th_d)
        add_rule(f"3. {lbl} >0 (ascent)", th_a)

    # 4. Real alignments on D_sch, D_5, and (2,2) entries
    th_d, th_a, _ = first_order_angles(lambda e, t: float(np.real(np.vdot(Ds_0, yd_of(ctx, e, t)[3]))))
    add_rule("4a. Re Tr(D_sch0^H dD_sch) <0", th_d)
    add_rule("4a. Re Tr(D_sch0^H dD_sch) >0", th_a)
    for lbl, z in [("4b. Tr(D5_3^H D5_3(v8))", complex(np.vdot(D5_0[:3, :3], D5_8[:3, :3]))),
                   ("4c. D5_0[2,2]* D5_8[2,2]", complex(np.conj(D5_0[2, 2]) * D5_8[2, 2]))]:
        res_ang = complex_angles(z)
        if res_ang is None:
            add_rule(f"{lbl} (|z|=0, UNDEF)", None, float(abs(z)))
        else:
            add_rule(f"{lbl} <0", res_ang[0], float(abs(z)))
            add_rule(f"{lbl} >0", res_ang[1], float(abs(z)))
    th_d, th_a, _ = first_order_angles(lambda e, t: float(np.real(np.conj(Ds_0[2, 2]) * yd_of(ctx, e, t)[3][2, 2])))
    add_rule("4d. Re(D_sch0[2,2]* dD_sch[2,2]) <0", th_d)
    add_rule("4d. Re(D_sch0[2,2]* dD_sch[2,2]) >0", th_a)

    # 5. Stage-4 operator alignments & Tr(D5_0 D5_8^H)
    Me10 = ctx['s4']['Me'][:10, :10]
    BB10 = (ctx['s4']['B0'] @ ctx['s4']['B0'].conj().T)[:10, :10]
    for lbl, z, ic in [("5a. <v0|M_eff[:10]|v8>", complex(np.vdot(ctx['v0'], Me10 @ ctx['v8'])), False),
                       ("5b. <v0|(B0 B0^H)[:10]|v8>", complex(np.vdot(ctx['v0'], BB10 @ ctx['v8'])), False),
                       ("5c. Tr(D5(v0) D5(v8)^H)", complex(np.trace(D5_0 @ D5_8.conj().T)), True)]:
        res_ang = complex_angles(z, ic)
        add_rule(f"{lbl} <0", res_ang[0], float(abs(z)))
        add_rule(f"{lbl} >0", res_ang[1], float(abs(z)))

    # 6. k=7 coord vs gauge-invariant Yukawa phases (arg det Yd, delta_CKM)
    phi7 = math.degrees(np.angle(ctx['v8'][7] / ctx['v0'][7]))
    add_rule("6a. canon_vecs (-v8, v8[7]>0, coord)", 180.0)
    add_rule("6b. k=7 ('3','4') rel v0[7] (-)", (180.0 - phi7) % 360.0)
    th_p_dsc, th_p_asc, _ = first_order_angles(lambda e, t: float(np.angle(la.det(yd_of(ctx, e, t)[0]) / la.det(Yd0))))
    add_rule("6c. arg(det Yd) min shift (<0)", th_p_dsc)
    add_rule("6c. arg(det Yd) max shift (>0)", th_p_asc)
    add_rule("6c. arg(det Yd) zero-shift A", (th_p_asc + 90.0) % 360.0)
    add_rule("6c. arg(det Yd) zero-shift B", (th_p_dsc + 90.0) % 360.0)
    # delta_CKM sweep
    c2_grid = [score_theta(ctx, invM1, math.radians(t)) for t in th_grid]
    dck_vals = [x[2] for x in c2_grid]
    c2_vals = [x[0] for x in c2_grid]
    add_rule("6d. delta_CKM min", float(th_grid[int(np.argmin(dck_vals))]))
    add_rule("6d. delta_CKM max", float(th_grid[int(np.argmax(dck_vals))]))
    add_rule("6e. chi2_17 sweep min (empirical)", float(th_grid[int(np.argmin(c2_vals))]))

    print(f"\n  {'Rule':44s} | {'theta':>8s} | {'|th-180|':>8s} | {'chi2_17':>8s} | {'max17':>7s}")
    print("  " + "-" * 86)
    for r in rules:
        if r['theta_deg'] is None:
            print(f"  {r['name']:44s} | {'N/A':>8s} | {'N/A':>8s} | {'N/A':>8s} | {'N/A':>7s}")
        else:
            print(f"  {r['name']:44s} | {r['theta_deg']:8.3f} | {r['diff_180']:8.3f} | {r['chi2']:8.4f} | {r['max17']:6.4f}x")
    return out_a1, rules


def run_part_b(pdg, g16, aux, ctx_rho, ctx_38):
    """Part B: Zero-Parameter Neutrino Absolute Mass Scale M_ss."""
    print("\n=== PART B: ZERO-PARAMETER NEUTRINO ABSOLUTE MASS SCALE M_ss ===")
    # 1. Verify exact scaling of B_0, M_ss, M_eff, G_nu
    s4r = ctx_rho['s4']
    a_sc, b_sc = 2.7, 1.9
    Me_sc = -(a_sc * s4r['B0']) @ la.inv(b_sc * s4r['Mss']) @ (a_sc * s4r['B0']).conj().T
    U_s, sv_s, _ = la.svd(Me_sc)
    G20i_s = (U_s * (1.0 / np.maximum(sv_s, 1e-120)**2)) @ U_s.conj().T
    Gnu_s = la.inv(0.5 * (G20i_s[np.ix_(Pcp_IDX, Pcp_IDX)] + G20i_s[np.ix_(Pcp_IDX, Pcp_IDX)].conj().T))
    evn_s = np.linalg.eigvalsh(0.5 * (Gnu_s + Gnu_s.conj().T))
    sc_err_me = la.norm(Me_sc - (a_sc**2 / b_sc) * s4r['Me']) / la.norm(Me_sc)
    sc_err_gnu = np.max(np.abs(np.sqrt(evn_s) / np.sqrt(s4r['evn']) - (a_sc**2 / b_sc))) / (a_sc**2 / b_sc)
    assert sc_err_me < 1e-13 and sc_err_gnu < 1e-10
    print(f"Scaling verified: B0->{a_sc}B0, Mss->{b_sc}Mss => sqrt(e_i) scales as a^2/b = {a_sc**2/b_sc:.6f} (err={sc_err_gnu:.2e})")
    print("  Therefore m_nu_i = (mu_D^2 / M_R) * sqrt(e_i)  (NOT 1/sqrt(e_i)).")

    for tag, ctx in [('rho', ctx_rho), ('lam38', ctx_38)]:
        s4 = ctx['s4']
        print(f"\n[{tag}] G_nu eigenvalues (e1, e2, e3) = ({s4['evn'][0]:.6e}, {s4['evn'][1]:.6e}, {s4['evn'][2]:.6e})")
        print(f"  sqrt(e1, e2, e3) [M_eff singular-scale] = ({math.sqrt(s4['evn'][0]):.6e}, {math.sqrt(s4['evn'][1]):.6e}, {math.sqrt(s4['evn'][2]):.6e})")
        print(f"  Top 3 sv(M_eff) = ({s4['sv_me'][0]:.6e}, {s4['sv_me'][1]:.6e}, {s4['sv_me'][2]:.6e}) | min sv(M_eff) = {s4['sv_me'][-1]:.6e}")

    # 2. RGE running factor m_3(10^16) / m_3(M_t) using PDG 2026
    g1, g2, g3, lam16, _ = g16
    kap0 = 3.0 / 5.0
    Yu16 = kap0 * math.pi * ctx_rho['Uc']
    Yd16 = yd_of(ctx_rho, 1.0 / ctx_rho['M1'], math.pi)[0]
    Ye16 = kap0 * ctx_rho['Lc'].conj().T
    m_raw16 = np.sqrt(np.maximum(s4r['evn'], 0.0))
    kap16_u = s4r['Unu'].conj() @ np.diag(m_raw16 / m_raw16[2]) @ s4r['Unu'].conj().T
    _, _, _, _, _, _, kap_Mt, _ = _run_sm_rge(g1, g2, g3, Yu16, Yd16, Ye16, kap16_u, 1e16, aux['mt_pole'], True, 240, lam16)
    ek_Mt = np.linalg.eigvalsh(0.5 * (kap_Mt.conj().T @ kap_Mt + (kap_Mt.conj().T @ kap_Mt).conj().T))
    m_raw_Mt = np.sqrt(np.maximum(ek_Mt, 0.0))
    rge_m3 = 1.0 / float(m_raw_Mt[2])

    dm32_26 = pdg['db']['nu_dm2_32_NO']['val']
    dm21_26 = pdg['db']['nu_dm2_21']['val']
    dm31_26 = pdg['derived_nu']['dm2_31_NO']['val']
    # Match physical m_3(M_t) to PDG26 dm2_32_NO using RGE spectrum ratios
    m3_Mt_eV = math.sqrt(dm32_26 / (1.0 - (m_raw_Mt[1] / m_raw_Mt[2])**2))
    m3_16_eV = m3_Mt_eV * rge_m3
    print(f"\nPDG 2026 Neutrino Targets: dm2_32(NO)={dm32_26:.5e}, dm2_21={dm21_26:.4e}, dm2_31={dm31_26:.5e} eV^2")
    print(f"  m_3(M_t) = {m3_Mt_eV*1e3:.4f} meV | 2L-SM RGE m_3(10^16)/m_3(M_t) = {rge_m3:.6f} | m_3(10^16) = {m3_16_eV*1e3:.4f} meV")

    vH = pdg['const']['vH']['val']
    vew = pdg['const']['vew']['val']
    M_R = 1e16
    sq_e3 = math.sqrt(s4r['evn'][2])
    prefs = [
        ("(i) Weinberg v_H^2/(2 M_R) = v_ew^2/M_R", vH**2 / (2.0 * M_R)),
        ("(ii) kappa_0=3/5: (k0 v_H)^2/(2 M_R) = (k0 v_ew)^2/M_R", (kap0 * vH)**2 / (2.0 * M_R)),
        ("(ii') kappa_0=3/5 w/ extra /2: (k0 v_ew)^2/(2 M_R)", (kap0 * vew)**2 / (2.0 * M_R)),
        ("(iii) up-type k0*pi: (k0*pi*v_ew)^2 / M_R", (kap0 * math.pi * vew)**2 / M_R),
        ("(iii') up-type w/ /2: (k0*pi*v_ew)^2 / (2 M_R)", (kap0 * math.pi * vew)**2 / (2.0 * M_R)),
    ]
    print(f"\nRaw Seesaw at M_R = 1e16 GeV (rho, sqrt(e3) = {sq_e3:.6e}, target m_3(10^16) = {m3_16_eV*1e3:.4f} meV):")
    pref_res = {}
    for lbl, mu_fac in prefs:
        m3_raw_eV = mu_fac * sq_e3 * 1e9
        Mss_eff = M_R * (m3_raw_eV / m3_16_eV)
        rat_up = M_R / Mss_eff
        rat_dn = Mss_eff / M_R
        print(f"  {lbl:53s}: m3_raw={m3_raw_eV*1e3:9.4f} meV | Mss_eff={Mss_eff:.4e} GeV | 1e16/Mss={rat_up:7.3f} | Mss/1e16={rat_dn:.5f}")
        pref_res[lbl] = dict(m3_raw_meV=m3_raw_eV * 1e3, Mss_eff_GeV=Mss_eff, ratio_1e16_over_Mss=rat_up, ratio_Mss_over_1e16=rat_dn)

    # 3. Compare 1e16 / M_ss_eff (for canonical (ii) kappa_0=3/5) against named framework constants
    a1, a2, a3 = g1**2 / (4 * math.pi), g2**2 / (4 * math.pi), g3**2 / (4 * math.pi)
    a_gut = (a1 + a2 + a3) / 3.0
    named = {
        'B': ctx_rho['B'], 'M_2': ctx_rho['M2'], 'M_1': ctx_rho['M1'],
        'D(25)': nl.DIST[25], 'D(38)': nl.DIST[38],
        '1/alpha_GUT(avg)': 1.0 / a_gut, '1/alpha_1': 1.0 / a1, '1/alpha_2': 1.0 / a2, '1/alpha_3': 1.0 / a3,
        '4*pi/alpha_GUT': 4.0 * math.pi / a_gut, '2*pi^2': 2.0 * math.pi**2, 'dim(E8)=248': 248.0,
    }
    for k in (4, 8, 12, 13, 14, 15, 16):
        named[f'rho^{k}'] = RHO**k
    target_r = pref_res["(ii) kappa_0=3/5: (k0 v_H)^2/(2 M_R) = (k0 v_ew)^2/M_R"]['ratio_1e16_over_Mss']
    print(f"\nComparison of 10^16 / M_ss^eff = {target_r:.4f} (canonical kappa_0=3/5) vs named framework constants:")
    hits = []
    for nm, val in sorted(named.items(), key=lambda kv: abs(kv[1] / target_r - 1.0)):
        rel = (val / target_r - 1.0) * 100.0
        print(f"  {nm:18s} = {val:11.4f}  (rel diff = {rel:+7.2f}%)")
        hits.append(dict(name=nm, val=float(val), rel_pct=float(rel)))
    return dict(rge_m3_ratio=rge_m3, m3_Mt_meV=m3_Mt_eV * 1e3, m3_16_meV=m3_16_eV * 1e3,
                prefs=pref_res, named_cmp=hits)


def main():
    t0 = time.time()
    print("=== PRE-RUN PREDICTIONS (run2116) ===")
    print("P1 (Part A.1): At E_infty rho, 1/M_1 = 8.5090e-4 sits within ~20% of continuous c_d^opt,")
    print("   but NO exact G_10 eigenvalue ratio (lam0/lam8, sqrt(lam0/lam8), lam0/lam7, lam1/lam8,")
    print("   1/cond(G10), 1/cond(Meff)) or perturbative coupling <v8|delta_G|v0>/(lam8-lam0) under")
    print("   P_0, CR, Y, or B_0 D(m) B_0^H matches 1/M_1 within 2%.")
    print("P2 (Part A.2): D_sch(v) nonlinearity gives nonzero K_minus / K_plus, shifting nonlinear rules")
    print("   relative to D_5; NO strictly basis-free phase rule hits |theta-180|<1 deg with chi2_17<11")
    print("   under PDG 2026 (where canon_vecs=180 deg gives chi2_17 ~ 10.15).")
    print("P3 (Part B): m_nu_i ~ sqrt(e_i) (verified by scaling B0, Mss); RGE m3(1e16)/m3(Mt) ~ 1.315;")
    print("   canonical kappa_0=3/5 seesaw at M_R=1e16 gives 1e16/M_ss^eff ~ 35..75, and NO named")
    print("   framework constant matches 1e16/M_ss^eff within 2% (M_ss/M_GUT remains an open scale ratio).\n")

    pdg = load_pdg2026()
    tgt26, g16, aux = load_sm_boundary_pdg26(pdg, mu=1e16)
    B0s, Msss, ts = _make_tier1_ctx()
    dck_ref = pdg['ckm']['d_ckm_deg']['val']

    ctx_rho = make_yukawa_ctx(RHO, g16, tgt26, dck_ref, B0s, Msss, ts)
    ctx_38 = make_yukawa_ctx(LAM38, g16, tgt26, dck_ref, B0s, Msss, ts)

    out_a1, rules = run_part_a(ctx_rho, ctx_38)
    out_b = run_part_b(pdg, g16, aux, ctx_rho, ctx_38)

    res = dict(elapsed_s=round(time.time() - t0, 3), part_a1=out_a1, part_a2=rules, part_b=out_b)
    with open(os.path.join(HERE, 'results.json'), 'w') as f:
        json.dump(res, f, indent=2)
    print(f"\nSaved results.json | Runtime: {time.time() - t0:.2f}s")


if __name__ == '__main__':
    main()
