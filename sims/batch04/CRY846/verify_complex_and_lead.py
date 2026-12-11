"""Independent verification of complex-amount family, lepton fits (all 6 psi branches), and the 1 + c F lead."""
import numpy as np
from scipy.optimize import least_squares, minimize

MQ = dict(u=1.375e-5, c=7.401e-3, d=1.115e-3, s=2.228e-2)
SIGQ = dict(u=0.2, c=0.05, d=0.1, s=0.08)
CKM = dict(Vus=0.225, Vcb=0.041, Vub=0.0037, J=3.0e-5)
SIGV = dict(Vus=0.005, Vcb=0.03, Vub=0.05, J=0.05)

A_E, D_E = np.sqrt(2.0), 2.0 / 9.0
A_N0, D_N0 = np.sqrt(2.0), 0.4783
SIGL = 1e-4
PMNS = dict(s12=0.31, s23=0.55, s13=0.022)
SIGP = dict(s12=0.04, s23=0.04, s13=0.03, dm=0.03)
DM_TARG = 0.0296

F_U = np.array([1.0, -1.0, 0.0])   # edges 0=(12), 1=(23), 2=(13)
F_D = np.array([3.0, 1.0, 2.0])

def build_M_hop(z):
    M = np.eye(3, dtype=np.complex128)
    for b in range(3):
        nb = (b + 1) % 3
        M[b, nb] += z[b]
        M[nb, b] += np.conj(z[b])
    return M

def diag_left(M):
    ev, U = np.linalg.eigh(M @ M.conj().T)
    idx = np.argsort(ev)
    return U[:, idx], np.abs(ev[idx])

def ckm_obs(Mu, Md):
    Uu, mu = diag_left(Mu)
    Ud, md = diag_left(Md)
    V = Uu.conj().T @ Ud
    J = float(np.imag(V[0, 1] * V[1, 2] * np.conj(V[0, 2]) * np.conj(V[1, 1])))
    return dict(Vus=abs(V[0, 1]), Vcb=abs(V[1, 2]), Vub=abs(V[0, 2]), J=J, mu=mu, md=md)

def pmns_obs(Me, Mn):
    Ue, me = diag_left(Me)
    Un, mn = diag_left(Mn)
    U = Ue.conj().T @ Un
    s13 = abs(U[0, 2])**2
    return dict(s12=abs(U[0, 1])**2 / (1.0 - s13), s23=abs(U[1, 2])**2 / (1.0 - s13), s13=s13, me=me, mn=mn)

def quark_residuals(obs, jsign=1):
    mu, md = obs['mu'], obs['md']
    return np.array([
        np.log((mu[0]/mu[2]) / MQ['u']) / SIGQ['u'],
        np.log((mu[1]/mu[2]) / MQ['c']) / SIGQ['c'],
        np.log((md[0]/md[2]) / MQ['d']) / SIGQ['d'],
        np.log((md[1]/md[2]) / MQ['s']) / SIGQ['s'],
        np.log(obs['Vus'] / CKM['Vus']) / SIGV['Vus'],
        np.log(max(obs['Vcb'], 1e-15) / CKM['Vcb']) / SIGV['Vcb'],
        np.log(max(obs['Vub'], 1e-15) / CKM['Vub']) / SIGV['Vub'],
        (jsign * obs['J'] - CKM['J']) / (CKM['J'] * SIGV['J']),
    ])

def SR_of(z):
    return float(np.sum(np.abs(z)**2)), float(np.real(z[0] * z[1] * z[2]))

def koide_Q(m):
    return float(np.sum(m) / (np.sum(np.sqrt(m))**2))

z_E0 = (A_E / 2.0) * np.exp(-1j * D_E) * np.ones(3)
S_E0, R_E0 = SR_of(z_E0)
_, m_E0 = diag_left(build_M_hop(z_E0))
r_E0 = (m_E0[0]/m_E0[2], m_E0[1]/m_E0[2])

z_N0 = (A_N0 / 2.0) * np.exp(-1j * D_N0) * np.ones(3)
S_N0, R_N0 = SR_of(z_N0)

# Precompute (-++) (S, R) for electron
sig_empp = np.sqrt(np.array([r_E0[0], r_E0[1], 1.0])) * np.array([-1.0, 1.0, 1.0])
lam_empp = 3.0 * sig_empp / np.sum(sig_empp)
S_Empp = float((np.sum(lam_empp**2) - 3.0) / 2.0)
R_Empp = float((np.prod(lam_empp) - 1.0 + S_Empp) / 2.0)

def branch_label(z):
    ev = np.linalg.eigvalsh(build_M_hop(z))
    o = np.argsort(np.abs(ev))
    s = np.sign(ev[o])
    if s[2] < 0:
        s = -s
    return ''.join('+' if v > 0 else '-' for v in s)

def wrap(a):
    return (a + np.pi) % (2 * np.pi) - np.pi

def unpack_cplx(x):
    return x[0:3] * np.exp(1j * x[3:6]), x[6:9] * np.exp(1j * x[9:12])

def nonuni_U(x):
    zu, zd = unpack_cplx(x)
    m = lambda z: np.sum((np.abs(z) / np.mean(np.abs(z)) - 1.0)**2)
    th = wrap(np.angle(zu) - np.angle(zd))
    thm = np.angle(np.sum(np.exp(1j * th)))
    return float(m(zu) + m(zd) + np.sum(wrap(th - thm)**2))

def spreads(zu, zd):
    th = wrap(np.angle(zu) - np.angle(zd))
    thm = np.angle(np.sum(np.exp(1j * th)))
    sp = lambda z: float(np.max(np.abs(np.abs(z) / np.mean(np.abs(z)) - 1.0)))
    return sp(zu), sp(zd), float(np.max(np.abs(wrap(th - thm))))

def all_psi_roots(z, S0, R0):
    """Return all 6 (r, psi, z') solutions of S(r e^{i psi} z) = S0, R(r e^{i psi} z) = R0."""
    S = np.sum(np.abs(z)**2)
    r = np.sqrt(S0 / S)
    P = np.prod(z)
    rho = (r**3) * abs(P)
    if rho < abs(R0):
        return []
    res = []
    for sgn in (+1, -1):
        ang = sgn * np.arccos(R0 / rho)
        psi0 = (ang - np.angle(P)) / 3.0
        for k3 in (0, 1, 2):
            psi = wrap(psi0 + 2 * np.pi * k3 / 3.0)
            res.append((float(r), float(psi), r * np.exp(1j * psi) * z, sgn, k3))
    return res

out = []
def log(s):
    print(s)
    out.append(s)

rng = np.random.default_rng(98765)

# 1. Complex quark solutions, Jacobian rank, and nearest-to-equal U
log("=== 1. Complex quark manifold & nearest-to-equal ===")
csols = []
for k in range(150):
    js = 1 if k % 2 == 0 else -1
    x0 = np.r_[rng.uniform(0.5, 1.1, 3), rng.uniform(-np.pi, np.pi, 3),
               rng.uniform(0.5, 1.1, 3), rng.uniform(-np.pi, np.pi, 3)]
    r = least_squares(lambda x: quark_residuals(ckm_obs(*map(build_M_hop, unpack_cplx(x))), js),
                      x0, method='trf', xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=3000)
    if np.max(np.abs(r.fun)) < 1e-6:
        csols.append((r.x, js, r.jac))

log(f"  Complex random starts solved: {len(csols)} / 150")
# Jacobian singular values at first solution
_, sv, _ = np.linalg.svd(csols[0][2])
log(f"  Jacobian singular values at sol 0 (8x12): {np.round(sv, 4)} (rank 8 -> 4D nullspace = 2 rephasing + 2 family)")

best_U = []
for x0, js, _ in csols[:80]:
    cons = {'type': 'eq', 'fun': lambda x, js=js: quark_residuals(ckm_obs(*map(build_M_hop, unpack_cplx(x))), js)}
    try:
        res = minimize(nonuni_U, x0, constraints=[cons], method='SLSQP', options=dict(maxiter=500, ftol=1e-12))
    except Exception:
        continue
    if np.max(np.abs(quark_residuals(ckm_obs(*map(build_M_hop, unpack_cplx(res.x))), js))) < 1e-5:
        best_U.append((res.fun, res.x, js))

best_U.sort(key=lambda t: t[0])
U0, xU0, jsU0 = best_U[0]
zu0, zd0 = unpack_cplx(xU0)
spu, spd, spth = spreads(zu0, zd0)
gd_prime = abs(np.prod(zd0)) / ((np.sum(np.abs(zd0)**2) / 3.0)**1.5)
log(f"  Minimum U found: {U0:.6f}, J={jsU0:+d}, branches=({branch_label(zu0)}, {branch_label(zd0)})")
log(f"  Spreads: up={spu:.4f}, down={spd:.4f}, phase={spth:.4f} rad, g'_d={gd_prime:.5f} (cos(2/3)={np.cos(2/3):.5f})")

# Check all 6x6 = 36 lepton combinations on this nearest-to-equal point
E_roots = all_psi_roots(zd0, S_E0, R_E0)
N_roots = all_psi_roots(zu0, S_N0, R_N0)
log(f"  Electron (+++) roots on zd0: {len(E_roots)}; neutrino roots on zu0: {len(N_roots)}")
for re_, pe, ze, sgn_e, k3_e in E_roots:
    if k3_e == 0:
        _, me = diag_left(build_M_hop(ze))
        err = np.array([np.log((me[0]/me[2])/r_E0[0]), np.log((me[1]/me[2])/r_E0[1])])
        log(f"    e root sgn={sgn_e:+d}, k3={k3_e}: s_d={(1/np.sqrt(2))/re_:.4f}, psi={pe:+.4f}, Q={koide_Q(me):.10f}, ratio_err={err}")
max_s23_all36 = 0.0
s23_list = []
for _, _, ze, _, _ in E_roots:
    for _, _, zn, _, _ in N_roots:
        p = pmns_obs(build_M_hop(ze), build_M_hop(zn))
        s23_list.append((p['s12'], p['s23'], p['s13']))
log(f"  Across all {len(s23_list)} (6x6) root pairs at U_min: unique (s12, s23, s13) rounded to 4 decimals:")
uniq_pmns = sorted(set((round(a, 4), round(b, 4), round(c, 4)) for a, b, c in s23_list))
for t in uniq_pmns:
    log(f"    sin^2 = {t}")

# 2. 12-for-12 shared complex leptons test across ALL 6 psi branches
log("\n=== 2. 12-for-12 shared complex leptons (all 6 psi roots for e) ===")
def res_lep12(x, js, sgn_e, k3_e):
    zu, zd = unpack_cplx(x[:12])
    q = quark_residuals(ckm_obs(build_M_hop(zu), build_M_hop(zd)), js)
    S = np.sum(np.abs(zd)**2)
    r = np.sqrt(S_E0 / S)
    P = np.prod(zd)
    rho = (r**3) * abs(P)
    if rho < abs(R_E0):
        return np.r_[q, np.full(4, 1e3 * (1.0 + abs(R_E0) - rho))]
    ang = sgn_e * np.arccos(R_E0 / rho)
    psi = (ang - np.angle(P)) / 3.0 + 2 * np.pi * k3_e / 3.0
    ze = r * np.exp(1j * psi) * zd
    zn = x[12] * np.exp(1j * x[13]) * zu
    p = pmns_obs(build_M_hop(ze), build_M_hop(zn))
    mn = p['mn']
    dm = (mn[1]**2 - mn[0]**2) / (mn[2]**2 - mn[0]**2)
    return np.r_[q,
                 np.log(max(p['s12'], 1e-12) / PMNS['s12']) / SIGP['s12'],
                 np.log(max(p['s23'], 1e-12) / PMNS['s23']) / SIGP['s23'],
                 np.log(max(p['s13'], 1e-12) / PMNS['s13']) / SIGP['s13'],
                 np.log(max(dm, 1e-12) / DM_TARG) / SIGP['dm']]

for k3_e in (0, 1, 2):
    best_k3 = None
    for trial in range(100):
        js = 1 if trial % 2 == 0 else -1
        sgn_e = 1 if (trial // 2) % 2 == 0 else -1
        x0 = np.r_[rng.uniform(0.6, 1.1, 3), rng.uniform(-np.pi, np.pi, 3),
                   rng.uniform(0.6, 1.1, 3), rng.uniform(-np.pi, np.pi, 3),
                   rng.uniform(0.5, 1.5), rng.uniform(-np.pi, np.pi)]
        r = least_squares(lambda x: res_lep12(x, js, sgn_e, k3_e), x0, method='trf', max_nfev=3000)
        c2 = 2 * r.cost
        if best_k3 is None or c2 < best_k3[0]:
            best_k3 = (c2, r.x, js, sgn_e, r.fun)
    c2, xb, js, sgn_e, fb = best_k3
    zu, zd = unpack_cplx(xb[:12])
    S = np.sum(np.abs(zd)**2); r_e = np.sqrt(S_E0 / S); P = np.prod(zd); rho = (r_e**3) * abs(P)
    ang = sgn_e * np.arccos(R_E0 / rho); psi = (ang - np.angle(P)) / 3.0 + 2 * np.pi * k3_e / 3.0
    ze = r_e * np.exp(1j * psi) * zd; zn = xb[12] * np.exp(1j * xb[13]) * zu
    p = pmns_obs(build_M_hop(ze), build_M_hop(zn))
    log(f"  k3={k3_e} (100 starts): min chi2={c2:.2f}, PMNS=(s12={p['s12']:.4f}, s23={p['s23']:.4f}, s13={p['s13']:.5f})")

# 3. The 1 + c F lead & mechanism tests
log("\n=== 3. The h = p(1 + c F) lead and mechanism ablation ===")
def fit_lead(label, h_fn, n_c_params, nstarts=200):
    best = None
    mins = []
    for k in range(nstarts):
        js = 1 if k % 2 == 0 else -1
        x0 = np.r_[0.3 * rng.normal(size=n_c_params),
                   rng.uniform(0.4, 1.1), rng.uniform(-np.pi, np.pi),
                   rng.uniform(0.4, 1.1), rng.uniform(-np.pi, np.pi)]
        def res(x):
            hu, hd = h_fn(x[:n_c_params])
            su, du, sd, dd = x[n_c_params:]
            zu = su * np.exp(-1j * du) * hu
            zd = sd * np.exp(-1j * dd) * hd
            return quark_residuals(ckm_obs(build_M_hop(zu), build_M_hop(zd)), js)
        r = least_squares(res, x0, method='trf', max_nfev=3000)
        c2 = 2 * r.cost
        if best is None or c2 < best[0]:
            best = (c2, r.x, js, r.fun)
        if c2 < 10.0:
            key = (round(c2, 2), round(abs(r.x[0]), 3), round(abs(r.x[1]) if n_c_params > 1 else 0.0, 3))
            if key not in [m[0] for m in mins]:
                mins.append((key, c2, r.x, js))
    mins.sort(key=lambda t: t[1])
    log(f"  [{label}] ({nstarts} starts): min chi2 = {best[0]:.3f}, x[:nc]={np.round(best[1][:n_c_params], 4)}, J={best[2]:+d}")
    for _, c2, x, js in mins[:4]:
        log(f"      sub-10 min: chi2={c2:.3f}, c={np.round(x[:n_c_params], 4)}, A_u^2={(2*x[n_c_params])**2:.3f}, A_d^2={(2*x[n_c_params+2])**2:.3f}, J={js:+d}")
    return best, mins

# (i) Full complex linear h = 1 + c F
_, lead_mins = fit_lead("full 1 + cF (6 params)", lambda p: (1 + (p[0]+1j*p[1])*F_U, 1 + (p[0]+1j*p[1])*F_D), 2, 300)
# (ii) Purely imaginary c = i k (even modulus |1 + ikF|^2)
fit_lead("imag-only 1 + i k F (5 params, even |h|^2)", lambda p: (1 + 1j*p[0]*F_U, 1 + 1j*p[0]*F_D), 1, 200)
# (iii) Modulus-only |1 + c F| (no phase, 6 params)
fit_lead("modulus-only |1 + cF| (6 params, real)", lambda p: (np.abs(1 + (p[0]+1j*p[1])*F_U), np.abs(1 + (p[0]+1j*p[1])*F_D)), 2, 200)
# (iv) Phase-only exp(i arg(1 + c F)) (unit modulus, non-linear phase, 6 params)
def phase_only(p):
    c = p[0] + 1j * p[1]
    return np.exp(1j * np.angle(1 + c * F_U)), np.exp(1j * np.angle(1 + c * F_D))
fit_lead("phase-only exp(i arg(1 + cF)) (6 params)", phase_only, 2, 200)

# Lead + electron (both lepton_res at 1e-4 and SR at 1e-5, on +++ and -++)
log("\n  Lead + electron (7 unknowns, 10 targets):")
for mode, target_e in [("mass-ratios 1e-4 (unrestricted)", None),
                       ("SR 1e-5 branch +++", (S_E0, R_E0)),
                       ("SR 1e-5 branch -++", (S_Empp, R_Empp))]:
    best_e = None
    for trial in range(150):
        js = 1 if trial % 2 == 0 else -1
        x0 = np.r_[0.3*rng.normal(size=2), rng.uniform(0.5, 1.2), rng.uniform(-np.pi, np.pi),
                   rng.uniform(0.5, 1.2), rng.uniform(-np.pi, np.pi), rng.uniform(0.7, 1.2)]
        if trial < len(lead_mins) * 3:
            m = lead_mins[trial // 3]
            x0[:6] = m[2]
            js = m[3]
            x0[6] = [0.85, 0.94, 1.05][trial % 3]
        def res_e(x):
            c = x[0] + 1j * x[1]
            zu = x[2] * np.exp(-1j * x[3]) * (1 + c * F_U)
            zd = x[4] * np.exp(-1j * x[5]) * (1 + c * F_D)
            ze = (A_E / 2.0) * np.exp(-1j * D_E) * x[6] * (1 + c * F_D)
            q = quark_residuals(ckm_obs(build_M_hop(zu), build_M_hop(zd)), js)
            if target_e is None:
                _, me = diag_left(build_M_hop(ze))
                return np.r_[q, np.log((me[0]/me[2])/r_E0[0])/SIGL, np.log((me[1]/me[2])/r_E0[1])/SIGL]
            else:
                Se, Re = SR_of(ze)
                return np.r_[q, (Se - target_e[0])/1e-5, (Re - target_e[1])/1e-5]
        r = least_squares(res_e, x0, method='trf', max_nfev=3000)
        c2 = 2 * r.cost
        if best_e is None or c2 < best_e[0]:
            best_e = (c2, r.x, js, r.fun)
    c2, xb, js, fb = best_e
    c = xb[0] + 1j * xb[1]
    ze = (A_E / 2.0) * np.exp(-1j * D_E) * xb[6] * (1 + c * F_D)
    ev_e = np.linalg.eigvalsh(build_M_hop(ze))
    log(f"    {mode}: min chi2={c2:.3f}, c={c:+.4f}, p={xb[6]:.4f}, J={js:+d}, e_eigvals={np.round(ev_e, 4)}")

with open('<local-path>', 'w') as f:
    f.write("\n".join(out) + "\n")
