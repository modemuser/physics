"""Independent verification of CRY-849 (runs 1784-1785) from scratch using mpmath, numpy, and scipy.
No code is imported from run1780..run1786."""
import math
import cmath
import itertools
import numpy as np
import mpmath as mp
from scipy.optimize import least_squares

mp.mp.dps = 50

# ---- PDG 2026 targets (from notes/literature/pdg-ckm-2026.md and sims/run1783/pdg/*.json)
PDG_CKM = {
    'Vus': (0.22517, 0.00068, 0.00068),
    'Vcb': (0.04189, 0.00081, 0.00069),
    'Vub': (0.003763, 0.000088, 0.000083),
    'J':   (3.16e-5, 0.13e-5, 0.11e-5),
}
PDG_DELTA = (1.154, 0.025)

# Wide tolerances from run1782/1784
SIG_W = {'Vus': 0.005, 'Vcb': 0.03, 'Vub': 0.05, 'J': 0.05}
SIGQ_MIXED = {'u': 0.2, 'c': 0.05, 'd': 0.1, 's': 0.08}

# Quark mass ratio sets:
# 1) Mixed-scale ratios used in run1783/1784/1785 (from pdg/*.json)
MQ_MIXED = {
    'u': 2.16e-3 / 172.60,
    'c': 1.2729 / 172.60,
    'd': 4.70 / 4186.0,
    's': 92.9 / 4186.0,
}
# 2) Consistent MS-bar at mu = M_Z (standard PDG/Xing-Zhang-Zhou running)
MQ_MZ = {
    'u': 1.24e-3 / 171.7,
    'c': 0.620 / 171.7,
    'd': 2.69e-3 / 2.86,
    's': 53.5e-3 / 2.86,
}
# 3) Consistent MS-bar at mu = 2 GeV (light quarks from PDG Q123, matched ratios m_b/m_s=53.88, m_c/m_s=11.761, m_t(2 GeV)~300 GeV)
MQ_2GEV = {
    'u': 2.16e-3 / 300.0,
    'c': (11.761 * 92.9e-3) / 300.0,
    'd': 4.70 / (53.876838 * 92.9),
    's': 1.0 / 53.876838,
}
# 4) Same mixed scales but using PDG matched m_b/m_s = 53.8768 and m_t(m_t) = 162.50 GeV (Q007TP2)
MQ_MSBAR_HEAVY = {
    'u': 2.16e-3 / 162.50,
    'c': 1.2729 / 162.50,
    'd': 4.70 / (53.876838 * 92.9),
    's': 1.0 / 53.876838,
}

# Frames a day on edges (0=(1,2), 1=(2,3), 2=(3,1) i.e. side (1,3))
# Up sides (12),(13),(23) have F = (1, 0, -1) -> edges (0,1,2) = (1, -1, 0)
# Down sides (12),(13),(23) have F = (3, 2, 1) -> edges (0,1,2) = (3, 1, 2)
F_U_EDGE = np.array([1.0, -1.0, 0.0])
F_D_EDGE = np.array([3.0, 1.0, 2.0])

BRANCHES = {
    '+++': (1, 1, 1),
    '-++': (-1, 1, 1),
    '+-+': (1, -1, 1),
    '--+': (-1, -1, 1),
}

c0 = 1j / math.sqrt(12) * cmath.exp(-1j * math.pi / 30)


def build_M(z, orient='cyclic'):
    """Construct 3x3 Hermitian hop matrix M = I + Z + Z^dag."""
    M = np.eye(3, dtype=complex)
    if orient == 'cyclic':
        # (0,1), (1,2), (2,0)
        edges = [(0, 1), (1, 2), (2, 0)]
    elif orient == 'upper':
        # (0,1), (1,2), (0,2)
        edges = [(0, 1), (1, 2), (0, 2)]
    else:
        raise ValueError(orient)
    for b, (i, j) in enumerate(edges):
        M[i, j] += z[b]
        M[j, i] += np.conj(z[b])
    return M


def build_M_mp(z):
    M = mp.eye(3)
    edges = [(0, 1), (1, 2), (2, 0)]
    for b, (i, j) in enumerate(edges):
        M[i, j] += z[b]
        M[j, i] += mp.conj(z[b])
    return M


def diag_svd(M):
    """Independent diagonalisation via SVD of M (or eigh of M). Returns (U, masses=lambda^2, eigvals) sorted ascending in mass."""
    U, svals, Vh = np.linalg.svd(M)
    # Since M is Hermitian, left singular vectors U span eigenspaces of M^2 = M M^dag,
    # and singular values svals = |lambda_i|.
    order = np.argsort(svals)
    U_sorted = U[:, order]
    masses = svals[order] ** 2
    # Also verify against direct Hermitian eigh(M)
    ev, U_eig = np.linalg.eigh(M)
    order_e = np.argsort(np.abs(ev))
    U_eig = U_eig[:, order_e]
    ev_sorted = ev[order_e]
    # Check unitary phase equivalence of columns
    overlaps = np.abs(np.sum(np.conj(U_sorted) * U_eig, axis=0))
    assert np.allclose(overlaps, 1.0, atol=1e-12), f"SVD vs eigh mismatch: {overlaps}"
    return U_sorted, masses, ev_sorted


def diag_mp(M):
    """50-digit mpmath Hermitian diagonalisation of M."""
    ev, Q = mp.eighe(M)
    # Sort by |ev| ascending
    idx = sorted(range(3), key=lambda i: abs(ev[i]))
    ev_s = [ev[i] for i in idx]
    U_s = mp.matrix(3, 3)
    for col, i in enumerate(idx):
        for row in range(3):
            U_s[row, col] = Q[row, i]
    masses = [e**2 for e in ev_s]
    return U_s, masses, ev_s


def sr_from_ratios(r1, r2, signs, mass_power=2):
    """Compute (S, R) for trace-3 matrix with eigenvalues proportional to signs * m^(1/mass_power)."""
    if mass_power == 2:
        vals = np.array(signs, float) * np.sqrt([r1, r2, 1.0])
    elif mass_power == 1:
        vals = np.array(signs, float) * np.array([r1, r2, 1.0])
    else:
        raise ValueError(mass_power)
    lam = 3.0 * vals / np.sum(vals)
    S = (np.sum(lam**2) - 3.0) / 2.0
    R = (np.prod(lam) - 1.0 + S) / 2.0
    return S, R, lam


def solve_sector_all(phi, S0, R0):
    """Solve S = S0, R = R0 for z = s e^{-i delta} phi. Returns all 6 (s, delta, exact_flag)."""
    norm2 = float(np.sum(np.abs(phi)**2))
    s = math.sqrt(S0 / norm2)
    P = complex(np.prod(phi))
    x_raw = R0 / (s**3 * abs(P))
    exact = abs(x_raw) <= 1.0
    x = max(-1.0, min(1.0, x_raw))
    a = math.acos(x)
    argP = cmath.phase(P)
    sols = []
    for sg in (1, -1):
        for k in range(3):
            d = (argP - sg * a + 2 * math.pi * k) / 3.0
            sols.append((s, d, exact, x_raw, sg, k))
    return sols


def ckm_observables(Uu, Ud):
    V = np.conj(Uu.T) @ Ud
    a = np.abs(V)
    Vus = float(a[0, 1])
    Vcb = float(a[1, 2])
    Vub = float(a[0, 2])
    J = float(np.imag(V[0, 1] * V[1, 2] * np.conj(V[0, 2]) * np.conj(V[1, 1])))
    # Standard PDG extraction of delta in [0, pi]
    s13 = Vub
    c13 = math.sqrt(1.0 - s13**2)
    s12 = Vus / c13
    s23 = Vcb / c13
    c12 = math.sqrt(1.0 - s12**2)
    c23 = math.sqrt(1.0 - s23**2)
    cd = (a[1, 0]**2 - s12**2 * c23**2 - c12**2 * s23**2 * s13**2) / (2 * s12 * c12 * s23 * c23 * s13)
    delta = math.acos(max(-1.0, min(1.0, cd)))
    return {'V': V, 'Vus': Vus, 'Vcb': Vcb, 'Vub': Vub, 'J': J, 'delta': delta}


def log_res_asym(val, target, up, dn):
    r = math.log(max(val, 1e-15) / target)
    return r / math.log(1.0 + up / target) if r > 0 else r / (-math.log(1.0 - dn / target))


def eval_residuals(obs, mu, md, mq=MQ_MIXED, mode='P'):
    ru1, ru2 = mu[0] / mu[2], mu[1] / mu[2]
    rd1, rd2 = md[0] / md[2], md[1] / md[2]
    mass_res = [
        math.log(ru1 / mq['u']) / SIGQ_MIXED['u'],
        math.log(ru2 / mq['c']) / SIGQ_MIXED['c'],
        math.log(rd1 / mq['d']) / SIGQ_MIXED['d'],
        math.log(rd2 / mq['s']) / SIGQ_MIXED['s'],
    ]
    if mode == 'P':
        ckm_res = [
            log_res_asym(obs['Vus'], *PDG_CKM['Vus']),
            log_res_asym(obs['Vcb'], *PDG_CKM['Vcb']),
            log_res_asym(obs['Vub'], *PDG_CKM['Vub']),
            log_res_asym(abs(obs['J']), *PDG_CKM['J']),
            (obs['delta'] - PDG_DELTA[0]) / PDG_DELTA[1],
        ]
    elif mode == 'W':
        ckm_res = [
            math.log(obs['Vus'] / PDG_CKM['Vus'][0]) / SIG_W['Vus'],
            math.log(max(obs['Vcb'], 1e-15) / PDG_CKM['Vcb'][0]) / SIG_W['Vcb'],
            math.log(max(obs['Vub'], 1e-15) / PDG_CKM['Vub'][0]) / SIG_W['Vub'],
            math.log(max(abs(obs['J']), 1e-15) / PDG_CKM['J'][0]) / SIG_W['J'],
        ]
    else:
        raise ValueError(mode)
    return np.array(mass_res + ckm_res), np.array(ckm_res)


def score_shapes(phi_u, phi_d, mq=MQ_MIXED, mode='P', orient='cyclic', polish=True, mass_power=2,
                 bu_list=None, bd_list=None, polish_n=6):
    """Exhaustively enumerate branch/delta candidates, optionally polish top polish_n."""
    bu_list = bu_list or tuple(BRANCHES.keys())
    bd_list = bd_list or tuple(BRANCHES.keys())
    cands = []
    for bu in bu_list:
        su_signs = BRANCHES[bu]
        Su, Ru, _ = sr_from_ratios(mq['u'], mq['c'], su_signs, mass_power=mass_power)
        sols_u = solve_sector_all(phi_u, Su, Ru)
        for bd in bd_list:
            sd_signs = BRANCHES[bd]
            Sd, Rd, _ = sr_from_ratios(mq['d'], mq['s'], sd_signs, mass_power=mass_power)
            sols_d = solve_sector_all(phi_d, Sd, Rd)
            for (su, du, eu, xu, sgu, ku) in sols_u:
                Mu = build_M(su * np.exp(-1j * du) * phi_u, orient=orient)
                Uu, mu, _ = diag_svd(Mu)
                for (sd, dd, ed, xd, sgd, kd) in sols_d:
                    Md = build_M(sd * np.exp(-1j * dd) * phi_d, orient=orient)
                    Ud, md, _ = diag_svd(Md)
                    obs = ckm_observables(Uu, Ud)
                    r_all, r_ckm = eval_residuals(obs, mu, md, mq=mq, mode=mode)
                    cands.append({
                        'chi2_exact': float(np.sum(r_ckm**2)),
                        'max_exact': float(np.max(np.abs(r_ckm))),
                        'bu': bu, 'bd': bd,
                        'sgu': sgu, 'ku': ku, 'sgd': sgd, 'kd': kd,
                        'exact': eu and ed,
                        'x': (su, du, sd, dd),
                        'obs': obs,
                        'res_exact': r_all,
                    })
    cands.sort(key=lambda c: c['chi2_exact'])
    if not polish:
        return cands
    best_pol = None
    for c in cands[:polish_n]:
        def fun(x):
            Mu = build_M(x[0] * np.exp(-1j * x[1]) * phi_u, orient=orient)
            Md = build_M(x[2] * np.exp(-1j * x[3]) * phi_d, orient=orient)
            Uu, mu, _ = diag_svd(Mu)
            Ud, md, _ = diag_svd(Md)
            obs = ckm_observables(Uu, Ud)
            r_all, _ = eval_residuals(obs, mu, md, mq=mq, mode=mode)
            return r_all
        q = least_squares(fun, np.array(c['x']), method='lm', max_nfev=3000)
        chi2_pol = float(np.sum(q.fun**2))
        if best_pol is None or chi2_pol < best_pol['chi2_pol']:
            Mu = build_M(q.x[0] * np.exp(-1j * q.x[1]) * phi_u, orient=orient)
            Md = build_M(q.x[2] * np.exp(-1j * q.x[3]) * phi_d, orient=orient)
            Uu, mu, _ = diag_svd(Mu)
            Ud, md, _ = diag_svd(Md)
            obs = ckm_observables(Uu, Ud)
            best_pol = {
                'chi2_pol': chi2_pol,
                'max_pol': float(np.max(np.abs(q.fun))),
                'res_pol': q.fun,
                'x_pol': q.x,
                'obs_pol': obs,
                'bu': c['bu'], 'bd': c['bd'],
                'exact_best': c,
            }
    return cands, best_pol


if __name__ == '__main__':
    print("=== 1. INDEPENDENT MPMATH (50-DIGIT) & NUMPY VERIFICATION OF c0 ===", flush=True)
    phi_u0 = 1.0 + c0 * F_U_EDGE
    phi_d0 = 1.0 + c0 * F_D_EDGE
    cands0, pol0 = score_shapes(phi_u0, phi_d0, mq=MQ_MIXED, mode='P', polish=True)
    best_ex = cands0[0]

    # Recompute best_ex in 50-digit mpmath!
    c0_mp = mp.j / mp.sqrt(12) * mp.exp(-mp.j * mp.pi / 30)
    phi_u_mp = [1 + c0_mp * mp.mpf(int(f)) for f in F_U_EDGE]
    phi_d_mp = [1 + c0_mp * mp.mpf(int(f)) for f in F_D_EDGE]

    def sr_mp(r1, r2, signs):
        vals = [mp.mpf(s) * mp.sqrt(x) for s, x in zip(signs, [r1, r2, mp.mpf(1)])]
        tot = sum(vals)
        lam = [3 * v / tot for v in vals]
        S = (sum(l**2 for l in lam) - 3) / 2
        R = (lam[0]*lam[1]*lam[2] - 1 + S) / 2
        return S, R

    def solve_mp(phi, S0, R0, sg, k):
        s = mp.sqrt(S0 / sum(abs(p)**2 for p in phi))
        P = phi[0] * phi[1] * phi[2]
        x = R0 / (s**3 * abs(P))
        a = mp.acos(x)
        d = (mp.arg(P) - sg * a + 2 * mp.pi * k) / 3
        return s, d

    Su_mp, Ru_mp = sr_mp(mp.mpf('2.16e-3')/mp.mpf('172.60'), mp.mpf('1.2729')/mp.mpf('172.60'), BRANCHES[best_ex['bu']])
    Sd_mp, Rd_mp = sr_mp(mp.mpf('4.70')/mp.mpf('4186.0'), mp.mpf('92.9')/mp.mpf('4186.0'), BRANCHES[best_ex['bd']])
    su_mp, du_mp = solve_mp(phi_u_mp, Su_mp, Ru_mp, best_ex['sgu'], best_ex['ku'])
    sd_mp, dd_mp = solve_mp(phi_d_mp, Sd_mp, Rd_mp, best_ex['sgd'], best_ex['kd'])
    Mu_mp = build_M_mp([su_mp * mp.exp(-mp.j * du_mp) * p for p in phi_u_mp])
    Md_mp = build_M_mp([sd_mp * mp.exp(-mp.j * dd_mp) * p for p in phi_d_mp])
    Uu_mp, mu_mp, evu_mp = diag_mp(Mu_mp)
    Ud_mp, md_mp, evd_mp = diag_mp(Md_mp)
    V_mp = Uu_mp.T.conjugate() * Ud_mp
    J_mp = mp.im(V_mp[0,1]*V_mp[1,2]*mp.conj(V_mp[0,2])*mp.conj(V_mp[1,1]))
    s13_mp = abs(V_mp[0,2]); c13_mp = mp.sqrt(1 - s13_mp**2)
    s12_mp = abs(V_mp[0,1])/c13_mp; s23_mp = abs(V_mp[1,2])/c13_mp
    c12_mp = mp.sqrt(1 - s12_mp**2); c23_mp = mp.sqrt(1 - s23_mp**2)
    cd_mp = (abs(V_mp[1,0])**2 - s12_mp**2*c23_mp**2 - c12_mp**2*s23_mp**2*s13_mp**2)/(2*s12_mp*c12_mp*s23_mp*c23_mp*s13_mp)
    delta_mp = mp.acos(cd_mp)

    print(f"Best exact-mass branch: u={best_ex['bu']} (sg={best_ex['sgu']},k={best_ex['ku']}), d={best_ex['bd']} (sg={best_ex['sgd']},k={best_ex['kd']})")
    print(f"Exact-mass 50-digit mpmath: |Vus|={mp.nstr(abs(V_mp[0,1]), 10)}, |Vcb|={mp.nstr(abs(V_mp[1,2]), 10)}, |Vub|={mp.nstr(abs(V_mp[0,2]), 10)}, J={mp.nstr(J_mp, 8)}, delta={mp.nstr(delta_mp, 10)}")
    print(f"Exact-mass eigvals: u={[float(x) for x in evu_mp]}, d={[float(x) for x in evd_mp]}")
    print(f"Exact-mass numpy:           |Vus|={best_ex['obs']['Vus']:.10f}, |Vcb|={best_ex['obs']['Vcb']:.10f}, |Vub|={best_ex['obs']['Vub']:.10f}, J={best_ex['obs']['J']:.8e}, delta={best_ex['obs']['delta']:.10f}")
    print(f"Exact-mass chi2 (5 CKM obs): {best_ex['chi2_exact']:.6f}, max|res|={best_ex['max_exact']:.6f}")
    print("Exact-mass residuals (4 masses + 5 CKM):", np.round(best_ex['res_exact'], 6))
    print(f"Polished (run1785 mode P):   |Vus|={pol0['obs_pol']['Vus']:.10f}, |Vcb|={pol0['obs_pol']['Vcb']:.10f}, |Vub|={pol0['obs_pol']['Vub']:.10f}, J={pol0['obs_pol']['J']:.8e}, delta={pol0['obs_pol']['delta']:.10f}")
    print(f"Polished chi2 (9 obs):       {pol0['chi2_pol']:.6f}, max|res|={pol0['max_pol']:.6f}")
    print("Polished residuals (4 masses + 5 CKM):", np.round(pol0['res_pol'], 6))
    print(f"Polished vs exact mass shifts: su {best_ex['x'][0]:.6f}->{pol0['x_pol'][0]:.6f}, du {best_ex['x'][1]:.6f}->{pol0['x_pol'][1]:.6f}, sd {best_ex['x'][2]:.6f}->{pol0['x_pol'][2]:.6f}, dd {best_ex['x'][3]:.6f}->{pol0['x_pol'][3]:.6f}", flush=True)
    _, _, evu_p = diag_svd(build_M(pol0['x_pol'][0]*np.exp(-1j*pol0['x_pol'][1])*phi_u0))
    _, _, evd_p = diag_svd(build_M(pol0['x_pol'][2]*np.exp(-1j*pol0['x_pol'][3])*phi_d0))
    print(f"Polished eigvals (signs): u={np.round(evu_p, 6)}, d={np.round(evd_p, 6)}", flush=True)

    print("\n=== 2. ALL 16 BRANCH PAIRS & 576 SOLUTIONS AT c0 (EXACT MASSES) ===")
    distinct = {}
    for c in cands0:
        key = (c['bu'], c['bd'], c['sgu'], c['sgd'], (c['kd'] - c['ku']) % 3)
        if key not in distinct:
            distinct[key] = c
    print(f"Total branch x delta candidates: {len(cands0)}; distinct modulo common 2pi/3 shift: {len(distinct)}")
    all_exact_valid = sum(1 for c in cands0 if c['exact'])
    print(f"Candidates with |x| <= 1 (exact mass match possible): {all_exact_valid} / {len(cands0)}")
    print("\nBest exact-mass chi2 per (bu, bd) branch pair:")
    for bu in BRANCHES:
        for bd in BRANCHES:
            sub = [c for c in cands0 if c['bu'] == bu and c['bd'] == bd]
            sub.sort(key=lambda x: x['chi2_exact'])
            b0 = sub[0]
            print(f"  ({bu}, {bd}): chi2_exact={b0['chi2_exact']:10.2f} max={b0['max_exact']:7.2f} exact={b0['exact']} | |V|=({b0['obs']['Vus']:.4f},{b0['obs']['Vcb']:.4f},{b0['obs']['Vub']:.5f}) J={b0['obs']['J']:+.2e} d={b0['obs']['delta']:.3f}")

    hits_192 = [v for v in distinct.values() if v['max_exact'] < 2.0]
    near_192 = sorted(distinct.values(), key=lambda x: x['chi2_exact'])[:5]
    print(f"\nExact-mass hits (max|res| < 2) among 192 distinct combinations: {len(hits_192)}")
    for h in near_192:
        print(f"  ({h['bu']},{h['bd']}) sg=({h['sgu']},{h['sgd']}) dk={(h['kd']-h['ku'])%3}: chi2={h['chi2_exact']:.3f} max={h['max_exact']:.3f} J={h['obs']['J']:+.3e} delta={h['obs']['delta']:.4f}", flush=True)

    print("\n=== 3. DISCRETE / CONVENTION VARIATIONS AT c0 ===")
    cands_conj, pol_conj = score_shapes(np.conj(phi_u0), np.conj(phi_d0), mq=MQ_MIXED, mode='P', polish=True)
    print(f"(a) Conjugate c0_bar: exact chi2={cands_conj[0]['chi2_exact']:.4f}, J={cands_conj[0]['obs']['J']:+.4e}; polished chi2={pol_conj['chi2_pol']:.4f}, J={pol_conj['obs_pol']['J']:+.4e}")

    cands_opp, pol_opp = score_shapes(phi_u0, phi_d0, mq=MQ_MIXED, mode='P', orient='upper', polish=True)
    print(f"(b) Upper edge orientation (0,2): exact chi2={cands_opp[0]['chi2_exact']:.2f}, pol chi2={pol_opp['chi2_pol']:.2f}, J={pol_opp['obs_pol']['J']:+.3e}")

    cands_lin, pol_lin = score_shapes(phi_u0, phi_d0, mq=MQ_MIXED, mode='P', polish=True, mass_power=1)
    print(f"(c) Linear masses m ~ |lambda|: exact chi2={cands_lin[0]['chi2_exact']:.2f}, pol chi2={pol_lin['chi2_pol']:.2f}")

    TRIANGLES = {
        'omit 1': (np.array([-1., -3., -2.]), np.array([1., -1., 0.])),
        'omit 2': (np.array([0., -3., -1.]),  np.array([2., -1., 1.])),
        'omit 3': (np.array([1., -2., -1.]),  np.array([3., 0., 1.])),
        'omit 4': (np.array([1., -1., 0.]),   np.array([3., 1., 2.])),
    }
    for nm, (fu, fd) in TRIANGLES.items():
        ca, po = score_shapes(1 + c0*fu, 1 + c0*fd, mq=MQ_MIXED, mode='P', polish=True)
        print(f"(d) Triangle {nm}: exact chi2={ca[0]['chi2_exact']:.2f}, pol chi2={po['chi2_pol']:.2f}, |V|=({po['obs_pol']['Vus']:.4f},{po['obs_pol']['Vcb']:.4f},{po['obs_pol']['Vub']:.5f})")

    perm_hits = 0
    perm_scores = []
    for p in itertools.permutations([0, 1, 2]):
        fu_p = F_U_EDGE[list(p)]
        fd_p = F_D_EDGE[list(p)]
        ca, po = score_shapes(1 + c0*fu_p, 1 + c0*fd_p, mq=MQ_MIXED, mode='P', polish=True)
        perm_scores.append((p, ca[0]['chi2_exact'], po['chi2_pol'], po['max_pol']))
        if po['max_pol'] < 2.0:
            perm_hits += 1
    print(f"(e) Permutations of edges (same perm for u,d): {perm_hits}/6 pass; scores = {[(p, round(ce,2), round(cp,2)) for p,ce,cp,_ in perm_scores]}", flush=True)

    print("\n=== 4. QUARK MASS SCALE SENSITIVITY ===")
    for nm, mq in [
        ('Mixed scales (lib83/84)', MQ_MIXED),
        ('Mixed + m_t(m_t)=162.5 + matched b/s=53.88', MQ_MSBAR_HEAVY),
        ('Consistent MS-bar (M_Z)', MQ_MZ),
        ('Consistent MS-bar (2 GeV)', MQ_2GEV),
    ]:
        ca, po = score_shapes(phi_u0, phi_d0, mq=mq, mode='P', polish=True)
        c0_ex = ca[0]
        print(f"  {nm:44s}: exact chi2(5 CKM)={c0_ex['chi2_exact']:8.2f} (max={c0_ex['max_exact']:6.2f}) | pol chi2(9)={po['chi2_pol']:8.2f} (max={po['max_pol']:6.2f}) | br=({po['bu']},{po['bd']}) | |V|=({po['obs_pol']['Vus']:.5f},{po['obs_pol']['Vcb']:.5f},{po['obs_pol']['Vub']:.6f}) d={po['obs_pol']['delta']:.4f}")
        if nm == 'Consistent MS-bar (M_Z)':
            def refit_c(xy):
                cc = xy[0] + 1j * xy[1]
                _, po_c = score_shapes(1 + cc*F_U_EDGE, 1 + cc*F_D_EDGE, mq=mq, mode='P', polish=True, polish_n=2)
                return po_c['res_pol']
            q_c = least_squares(refit_c, [c0.real, c0.imag], method='lm', max_nfev=150)
            c_new = q_c.x[0] + 1j*q_c.x[1]
            print(f"    -> Refitted c at M_Z: {c_new.real:+.6f}{c_new.imag:+.6f}i (|c|={abs(c_new):.6f}, pi/2 - arg={math.pi/2 - cmath.phase(c_new):.6f}), chi2={float(np.sum(q_c.fun**2)):.3f}")

    print("\nExact-mass vs PDG real mass uncertainties at c0:")
    Mu_p = build_M(pol0['x_pol'][0]*np.exp(-1j*pol0['x_pol'][1])*phi_u0)
    Md_p = build_M(pol0['x_pol'][2]*np.exp(-1j*pol0['x_pol'][3])*phi_d0)
    _, mu_p, _ = diag_svd(Mu_p); _, md_p, _ = diag_svd(Md_p)
    mc_mt_pol = mu_p[1]/mu_p[2]; ms_mb_pol = md_p[1]/md_p[2]
    print(f"  m_c/m_t shift by polishing: {(mc_mt_pol/MQ_MIXED['c'] - 1)*100:+.3f}% (in SIGQ=5%: {pol0['res_pol'][1]:+.3f} sigma; in PDG 0.39%: {(mc_mt_pol/MQ_MIXED['c'] - 1)/0.00387:+.2f} sigma)")
    print(f"  m_s/m_b shift by polishing: {(ms_mb_pol/MQ_MIXED['s'] - 1)*100:+.3f}% (in SIGQ=8%: {pol0['res_pol'][3]:+.3f} sigma; in PDG 0.22%: {(ms_mb_pol/MQ_MIXED['s'] - 1)/0.00223:+.2f} sigma)", flush=True)

    # Polish using actual PDG mass uncertainties: sigma_u=0.0324, sigma_c=0.00387, sigma_d=0.0150, sigma_s=0.00767
    SIGQ_PDG_REAL = np.array([0.0324, 0.00387, 0.0150, 0.00767])
    def fun_real_pdg(x):
        Mu = build_M(x[0] * np.exp(-1j * x[1]) * phi_u0)
        Md = build_M(x[2] * np.exp(-1j * x[3]) * phi_d0)
        Uu, mu, _ = diag_svd(Mu); Ud, md, _ = diag_svd(Md)
        obs = ckm_observables(Uu, Ud)
        r_all, r_ckm = eval_residuals(obs, mu, md, mq=MQ_MIXED, mode='P')
        r_mass_real = r_all[:4] * np.array([SIGQ_MIXED['u'], SIGQ_MIXED['c'], SIGQ_MIXED['d'], SIGQ_MIXED['s']]) / SIGQ_PDG_REAL
        return np.concatenate([r_mass_real, r_ckm])
    q_real = least_squares(fun_real_pdg, np.array(best_ex['x']), method='lm', max_nfev=3000)
    print(f"  Polished with REAL PDG mass errors: chi2={float(np.sum(q_real.fun**2)):.2f}, max|res|={float(np.max(np.abs(q_real.fun))):.2f}, res={np.round(q_real.fun, 2)}", flush=True)

    # Optimize c in C with exact mixed-scale mass ratios held fixed (no polishing of sector params)
    def fun_exact_c(xy):
        cc = xy[0] + 1j * xy[1]
        ca = score_shapes(1 + cc*F_U_EDGE, 1 + cc*F_D_EDGE, mode='P', polish=False, bu_list=('+-+',), bd_list=('+-+',))
        return ca[0]['res_exact'][4:]
    q_ex_c = least_squares(fun_exact_c, [c0.real, c0.imag], method='lm', max_nfev=500)
    c_ex_opt = q_ex_c.x[0] + 1j * q_ex_c.x[1]
    print(f"  Exact-mass optimal c (masses held strictly fixed): c={c_ex_opt.real:+.6f}{c_ex_opt.imag:+.6f}i (|c|={abs(c_ex_opt):.6f}, pi/2-arg={math.pi/2-cmath.phase(c_ex_opt):.6f}), chi2_exact={float(np.sum(q_ex_c.fun**2)):.6f}, max|res|={float(np.max(np.abs(q_ex_c.fun))):.3f}, res={np.round(q_ex_c.fun, 3)}", flush=True)

    print("\n=== 5. SELECTIVITY & LOOK-ELSEWHERE IN THE c-PLANE ===")
    mods = {'1/sqrt12': 1/math.sqrt(12), '2/7': 2/7, '0.29': 0.29, '1/4': 0.25, 'tan(2/9)': math.tan(2/9),
            '2/9': 2/9, '3/10': 0.3, 'sqrt(1/12)*cos(pi/30)': math.cos(math.pi/30)/math.sqrt(12),
            '1/(2 sqrt3) + 0': 0.288675, '7/24': 7/24, '0.2873(fit)': abs(complex(0.03022, 0.28733))}
    angs = {'pi/30': math.pi/30, '1/10': 0.1, '1/9': 1/9, '2pi/30': 2*math.pi/30, 'pi/24': math.pi/24,
            'pi/36': math.pi/36, 'pi/32': math.pi/32, 'pi/28': math.pi/28, '0': 0.0, '2/9/2': 1/9,
            '0.10479(fit)': math.atan2(0.03022, 0.28733)}
    hits_121_P = 0
    hits_121_W = 0
    w_extra_branches = []
    for mn, m in mods.items():
        for an, a in angs.items():
            c = 1j * m * cmath.exp(-1j * a)
            _, pP = score_shapes(1 + c*F_U_EDGE, 1 + c*F_D_EDGE, mode='P', polish=True, polish_n=6)
            _, pW = score_shapes(1 + c*F_U_EDGE, 1 + c*F_D_EDGE, mode='W', polish=True, polish_n=6)
            if pP['max_pol'] < 2.0: hits_121_P += 1
            if pW['max_pol'] < 2.0:
                hits_121_W += 1
                if (pW['bu'], pW['bd']) != ('+-+', '+-+'):
                    w_extra_branches.append((mn, an, pW['bu'], pW['bd'], round(pW['max_pol'], 3)))
    print(f"121-grid hits (all 16 branches): P = {hits_121_P}/121, W = {hits_121_W}/121; extra W branch hits: {w_extra_branches}", flush=True)

    # Unclipped fine island scan around c0 on winning branch (+-+, +-+)
    re_grid = np.linspace(0.024, 0.036, 61)
    im_grid = np.linspace(0.278, 0.298, 101)
    dA = (re_grid[1] - re_grid[0]) * (im_grid[1] - im_grid[0])
    hits_pol_area = 0
    hits_ex_area = 0
    for re in re_grid:
        for im in im_grid:
            cc = re + 1j * im
            ca, po = score_shapes(1 + cc*F_U_EDGE, 1 + cc*F_D_EDGE, mode='P', polish=True, bu_list=('+-+',), bd_list=('+-+',), polish_n=1)
            if po['max_pol'] < 2.0:
                hits_pol_area += 1
            if ca[0]['max_exact'] < 2.0:
                hits_ex_area += 1
    print(f"Unclipped fine island scan (+-+,+-+): polished hit area = {hits_pol_area * dA:.6e} (pts={hits_pol_area}, fraction of unit disk = {hits_pol_area * dA / math.pi:.6e})")
    print(f"Unclipped fine island scan (+-+,+-+): exact-mass hit area = {hits_ex_area * dA:.6e} (pts={hits_ex_area}, fraction of unit disk = {hits_ex_area * dA / math.pi:.6e})")

    ang_scan = np.linspace(0.095, 0.115, 101)
    ang_pass = [a for a in ang_scan if score_shapes(1 + (1j/math.sqrt(12)*cmath.exp(-1j*a))*F_U_EDGE, 1 + (1j/math.sqrt(12)*cmath.exp(-1j*a))*F_D_EDGE, mode='P', polish=True, bu_list=('+-+',), bd_list=('+-+',), polish_n=1)[1]['max_pol'] < 2.0]
    mod_scan = np.linspace(0.280, 0.296, 81)
    mod_pass = [m for m in mod_scan if score_shapes(1 + (1j*m*cmath.exp(-1j*math.pi/30))*F_U_EDGE, 1 + (1j*m*cmath.exp(-1j*math.pi/30))*F_D_EDGE, mode='P', polish=True, bu_list=('+-+',), bd_list=('+-+',), polish_n=1)[1]['max_pol'] < 2.0]
    print(f"2-sigma angle window at |c|=1/sqrt12: [{min(ang_pass):.5f}, {max(ang_pass):.5f}] (half-width {(max(ang_pass)-min(ang_pass))/2:.5f} rad; pi/30 = {math.pi/30:.5f})")
    print(f"2-sigma mod window at a=pi/30:        [{min(mod_pass):.5f}, {max(mod_pass):.5f}] (rel half-width {(max(mod_pass)-min(mod_pass))/(2*0.288675)*100:.2f}%; 1/sqrt12 = {1/math.sqrt(12):.5f})")
