"""Run 2095: Physical Hierarchy M_ss >> Lam_4X, mu_P0 >> m_nu for Honest N_nu=3 Closure."""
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
import sims.neu_lib as nl
from sims.run2054.run import Pcp_IDX, B_RAW, neu_solve_from_basis
from sims.run2057.run import SIGMA17_PDG, get_sm_3L_Mt, _make_tier1_ctx
from sims.run2058.run import PHI_GOLD
from sims.run2059.run import LAM38_P6
from sims.run2066.run import build_4x_adjoint_blocks

C25_LOCK = 0.539057
PMNS_S = SIGMA17_PDG[12:16]
P0_IDX = nl.PIDX[('4', 'X')]
CR_IDX = [i for i in range(10) if i not in Pcp_IDX and i != P0_IDX]
PCP20 = Pcp_IDX + [10 + i for i in Pcp_IDX]
P020 = [P0_IDX, 10 + P0_IDX]
CR20 = CR_IDX + [10 + i for i in CR_IDX]


def get_run2092_Ue(B0s, Msss, ts, tgt16):
    B = LAM38_P6 / C25_LOCK
    phi_pi = 0.5 + math.acos(10.0 / B) / math.pi
    _, (g1, g2, g3, _, _) = get_sm_3L_Mt(1e16, True)
    a1, a2, a3 = g1**2 / (4*math.pi), g2**2 / (4*math.pi), g3**2 / (4*math.pi)
    wd_g, wl_g = 3.0 * (a3 + a1 / 15.0), 2.0 * (a2 + 3.0 * a1 / 20.0)
    wl = wl_g / (wd_g + wl_g)
    U10, Unu, r21, _ = neu_solve_from_basis(B0s, Msss, {'38': 1.0, '25': C25_LOCK})
    M2 = B ** nl.LAM38; M1 = (PHI_GOLD**2) * (M2**2)
    s10 = np.array([1.0/M1, 1.0/M2, 1.0])
    L5 = np.tensordot(U10[:, 0], ts['TL'], (0, 0))
    Lc = s10[:, None] * (L5[:3, :3] - np.exp(1j * wl * phi_pi * math.pi) * (L5[:3, 3:] @ la.pinv(L5[3:, 3:]) @ L5[3:, :3]))
    _, Ue = np.linalg.eigh(0.5 * (Lc.conj().T @ Lc + (Lc.conj().T @ Lc).conj().T))
    return Ue, Unu, r21, tgt16[12:16]


def pmns_chi2(Ue, Unu, r21, pmns_tgt):
    Up = Ue.conj().T @ Unu
    s13 = float(abs(Up[0, 2])**2); c13 = max(1e-30, 1.0 - s13)
    pm = np.array([float(abs(Up[0, 1])**2)/c13, float(abs(Up[1, 2])**2)/c13, s13, r21])
    return float(np.sum((np.log(np.maximum(pm / pmns_tgt, 1e-12)) / PMNS_S)**2)), pm


def schur_from_svd(U, sv, rows):
    """Exact Schur of (M M^H) onto `rows` via SVD of U[rows, :] / sv (avoids squaring cond)."""
    Ur, sr, _ = la.svd(U[rows, :] / sv[None, :], full_matrices=False)
    # sr is descending (largest sr = lightest mass m = 1/sr), so m = 1/sr is ascending!
    return 1.0 / sr, Ur


def analyze_matrix(M, Ue, pmns_tgt, label):
    U, sv, _ = la.svd(M)
    cond = float(sv[0] / max(sv[-1], 1e-300))
    svs = sv[::-1]  # ascending
    U_asc = U[:, ::-1]
    m10, U10 = schur_from_svd(U, sv, list(range(10)))
    Nnu_10 = int(np.sum(m10 < 10.0 * m10[2]))
    r21_10 = float((m10[1]**2 - m10[0]**2) / max(1e-30, m10[2]**2 - m10[0]**2))
    w_pcp_10 = float(np.sum(np.abs(U10[Pcp_IDX, :3])**2) / 3.0)
    w_cr_10 = float(np.sum(np.abs(U10[CR_IDX, :3])**2) / 3.0)
    w_p0_10 = float(np.sum(np.abs(U10[P0_IDX, :3])**2) / 3.0)
    U3_10, _ = la.qr(U10[Pcp_IDX, :3], mode='economic')
    c2_10, pm_10 = pmns_chi2(Ue, U3_10, r21_10, pmns_tgt)

    mp, Unu_p = schur_from_svd(U, sv, Pcp_IDX)
    r21_p = float((mp[1]**2 - mp[0]**2) / max(1e-30, mp[2]**2 - mp[0]**2))
    c2_p, _ = pmns_chi2(Ue, Unu_p, r21_p, pmns_tgt)

    w_l0p = float(np.sum(np.abs(U_asc[Pcp_IDX, :3])**2) / 3.0)
    w_lb0p = float(np.sum(np.abs(U_asc[[10+i for i in Pcp_IDX], :3])**2) / 3.0)
    w_cr20 = float(np.sum(np.abs(U_asc[CR20, :3])**2) / 3.0)
    w_p020 = float(np.sum(np.abs(U_asc[P020, :3])**2) / 3.0)
    Nnu_sv = int(np.sum(svs < 10.0 * svs[2]))
    Nnu_5p = int(np.sum(svs < 0.05 * svs[-1]))
    print(f"[{label}] cond={cond:.2e} (<1e8:{cond<1e8}) sv_min={svs[0]:.3e} sv[:7]/s2={np.round(svs[:7]/svs[2], 3)}")
    print(f"  Full-sv: Nnu(<10s2/<5%max)={Nnu_sv}/{Nnu_5p} m4/m3={svs[3]/svs[2]:.2f} m7/m6={svs[6]/svs[5]:.1f} | w_full[:3](L0_Pcp={w_l0p:.4f}, LB0_Pcp={w_lb0p:.4f}, CR={w_cr20:.4f}, P0={w_p020:.4f})")
    print(f"  L0-10x10: Nnu={Nnu_10} m4/m3={m10[3]/m10[2]:.1f} w3(Pcp={w_pcp_10:.5f}, CR={w_cr_10:.5f}, P0={w_p0_10:.5f}) | chi2_L0={c2_10:.2f} pm={np.round(pm_10,4)} | chi2_Pcp={c2_p:.2f}")


def main():
    t0 = time.time()
    B0s, Msss, ts = _make_tier1_ctx(('38', '25'))
    tgt16, _ = get_sm_3L_Mt(1e16, True)
    Ue, Unu_ref, r21_ref, pmns_tgt = get_run2092_Ue(B0s, Msss, ts, tgt16)
    c2_ref, pm_ref = pmns_chi2(Ue, Unu_ref, r21_ref, pmns_tgt)
    print(f"=== BASELINE (run2092 c25={C25_LOCK}): chi2_PMNS={c2_ref:.4f}, pm={np.round(pm_ref,5)} ===")

    B0 = B0s['38'] + C25_LOCK * B0s['25']
    Mss = Msss['38'] + C25_LOCK * Msss['25']
    Me = -B0 @ la.inv(Mss) @ B0.conj().T
    Hnu = (B_RAW['38'] + C25_LOCK * B_RAW['25']).conj()
    M4X_20, M4X_ss, _, _ = build_4x_adjoint_blocks(Hnu, nl.d8)

    sv_me = np.sort(la.svdvals(Me))
    sv_pcp = np.sort(la.svdvals(Me[np.ix_(PCP20, PCP20)]))
    sv_perp = np.sort(la.svdvals(Me[np.ix_(CR20 + P020, CR20 + P020)]))
    sv_4x = np.sort(la.svdvals(M4X_20))
    n_me, n_4x = float(sv_me[-1]), float(sv_4x[-1])
    M4X_n = M4X_20 / n_4x
    print(f"\n=== 1a. M_eff & M4X_20 SPECTRUM (||Me||_2={n_me:.4f}, cond(Me)={n_me/sv_me[0]:.2f}, cond(Mss)={np.linalg.cond(Mss):.2f}) ===")
    print(f"  sv(Me)[20]: {np.round(sv_me, 4)}")
    print(f"  sv(Me[Pcp20]): {np.round(sv_pcp, 4)} | sv(Me[Perp14])[:4]: {np.round(sv_perp[:4], 4)} .. {sv_perp[-1]:.2f}")
    print(f"  rank(M4X_20)={np.linalg.matrix_rank(M4X_20, tol=1e-9)}, ||M4X_20||_2={n_4x:.4f}")

    MP0_dir = np.zeros((20, 20), np.complex128); MP0_dir[P0_IDX, 10+P0_IDX] = MP0_dir[10+P0_IDX, P0_IDX] = 1.0
    MP0_maj = np.zeros((20, 20), np.complex128); MP0_maj[P0_IDX, P0_IDX] = MP0_maj[10+P0_IDX, 10+P0_IDX] = 1.0

    for p0_name, MP0 in (('Dirac_L0<->LB0', MP0_dir), ('Diag_Maj_P0', MP0_maj)):
        print(f"\n=== 1b. POST-SEESAW 20x20: M_20 = M_eff + Lam*(M4X_n + MP0) [{p0_name}] ===")
        for fac in (10.0, 100.0, 300.0, 1000.0):
            M20 = Me + (fac * n_me) * (M4X_n + MP0)
            analyze_matrix(M20, Ue, pmns_tgt, f"20x20 fac={fac:g}")

    n_mss = float(la.svdvals(Mss)[0])
    s20_p0 = [i for i, r in enumerate(nl.S20_L) if nl.d8['places'][r] in (('4', 'X'), ('X', '4'))]
    print(f"\n=== 2. FULL 40x40 SIMULTANEOUS TEST (||B0||_2={la.svdvals(B0)[0]:.2f}, ||Mss||_2={n_mss:.2f}, S20_P0={s20_p0}) ===")
    MP0_40_Lonly = la.block_diag(MP0_dir, np.zeros((20, 20), np.complex128))
    MP0_40_both = MP0_40_Lonly.copy()
    MP0_40_both[20 + s20_p0[0], 20 + s20_p0[1]] = MP0_40_both[20 + s20_p0[1], 20 + s20_p0[0]] = 1.0
    M4X_40_Lonly = la.block_diag(M4X_n, np.zeros((20, 20), np.complex128))
    M4X_40_both = la.block_diag(M4X_n, M4X_ss / n_4x)

    for Ass in (30.0, 100.0, 1000.0):
        M40_base = np.block([[np.zeros((20, 20), np.complex128), B0], [B0.conj().T, Ass * Mss]])
        for rel in (1e-2, 1e-3):
            lam40 = rel * Ass * n_mss
            for tag, M4X4, MP04 in (('a_L0LB0_only', M4X_40_Lonly, MP0_40_Lonly),
                                    ('b_full40', M4X_40_both, MP0_40_both)):
                if Ass == 1000.0 and rel == 1e-3: continue
                analyze_matrix(M40_base + lam40 * (M4X4 + MP04), Ue, pmns_tgt, f"40x40 Ass={Ass:g} rel={rel:g} {tag}")

    print(f"\nElapsed: {time.time() - t0:.2f}s")


if __name__ == '__main__':
    main()
