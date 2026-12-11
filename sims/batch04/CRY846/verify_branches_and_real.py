"""Independent verification of sign branches, real hop solutions, electron ties, and 'no solution' real classes."""
import numpy as np
from scipy.optimize import least_squares, minimize_scalar

# Independent definitions of targets (matching run1782's stated guide targets)
MQ = dict(u=1.375e-5, c=7.401e-3, d=1.115e-3, s=2.228e-2)
SIGQ = dict(u=0.2, c=0.05, d=0.1, s=0.08)
CKM = dict(Vus=0.225, Vcb=0.041, Vub=0.0037, J=3.0e-5)
SIGV = dict(Vus=0.005, Vcb=0.03, Vub=0.05, J=0.05)

A_E, D_E = np.sqrt(2.0), 2.0 / 9.0
A_U0, D_U0 = np.sqrt(3.09), 0.0745
A_D0, D_D0 = np.sqrt(2.39), 0.110
A_N0, D_N0 = np.sqrt(2.0), 0.4783
SIGL = 1e-4

# Edges 0=(0,1), 1=(1,2), 2=(2,0); sides (12),(13),(23) = edges 0,2,1
F_U = np.array([1.0, -1.0, 0.0])
F_D = np.array([3.0, 1.0, 2.0])

def build_M_hop(z):
    M = np.eye(3, dtype=np.complex128)
    for b in range(3):
        nb = (b + 1) % 3
        M[b, nb] += z[b]
        M[nb, b] += np.conj(z[b])
    return M

def build_M_whole(A, delta, h):
    s = A / 2.0
    c = np.sqrt(max(1.0 - s*s, 0.0))
    u = np.exp(1j * delta)
    M = np.zeros((3, 3), dtype=np.complex128)
    for b in range(3):
        i, j, k = b, (b + 1) % 3, (b + 2) % 3
        M[i, i] += h[b] * c
        M[j, j] -= h[b] * c
        M[k, k] += h[b]
        M[i, j] += s * np.conj(u) * h[b]
        M[j, i] += s * u * h[b]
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

def quark_residuals(obs, jsign=1):
    mu, md = obs['mu'], obs['md']
    ru1, ru2 = mu[0]/mu[2], mu[1]/mu[2]
    rd1, rd2 = md[0]/md[2], md[1]/md[2]
    return np.array([
        np.log(ru1 / MQ['u']) / SIGQ['u'],
        np.log(ru2 / MQ['c']) / SIGQ['c'],
        np.log(rd1 / MQ['d']) / SIGQ['d'],
        np.log(rd2 / MQ['s']) / SIGQ['s'],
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

def sr_from_ratios(r1, r2, signs):
    sig = np.sqrt(np.array([r1, r2, 1.0])) * np.array(signs, float)
    lam = 3.0 * sig / np.sum(sig)
    S = (np.sum(lam**2) - 3.0) / 2.0
    R = (np.prod(lam) - 1.0 + S) / 2.0
    return S, R, lam

out = []
def log(s):
    print(s)
    out.append(s)

# 1. Branch table
log("=== 1. Sign branches ===")
BRANCHES = {'+++': (1, 1, 1), '-++': (-1, 1, 1), '+-+': (1, -1, 1), '--+': (-1, -1, 1)}
SR_TAB = {}
for name, (r1, r2) in [('up', (MQ['u'], MQ['c'])), ('down', (MQ['d'], MQ['s'])), ('e', r_E0)]:
    for b, sgn in BRANCHES.items():
        S, R, lam = sr_from_ratios(r1, r2, sgn)
        SR_TAB[(name, b)] = (S, R, lam)
        g_min = abs(R) / ((S / 3.0)**1.5)
        extra = ""
        if name == 'e':
            g_e_real = (R / R_E0) / ((S / S_E0)**1.5)
            extra = f" | g_d_needed(base sqrt2,2/9) = {g_e_real:.6f}"
        log(f"  {name:4s} {b}: S={S:.6f}, R={R:.6f}, min|g|={g_min:.6f}, lam={np.round(lam, 5)}{extra}")

# Max possible spread max|h_b/mean|h| - 1| on down +++ (g_d >= 0.94606)
g_d_plus = abs(SR_TAB[('down', '+++')][1]) / ((SR_TAB[('down', '+++')][0] / 3.0)**1.5)
# Maximize spread = max(1 - x0/mean, x2/mean - 1) for x=(a, b, 1) with a*b/( (a^2+b^2+1)/3 )^1.5 >= g_d_plus
# Symmetry: either (1-eps, 1-eps, 1+2eps) or (1-2eps, 1+eps, 1+eps) gives largest spread at fixed g
def g_of(vec):
    return np.prod(vec) / (np.mean(vec**2)**1.5)
def spread_of(vec):
    a = np.abs(vec)
    return float(np.max(np.abs(a / np.mean(a) - 1.0)))

max_sp_plus = 0.0
for x0 in np.linspace(0.5, 1.0, 500):
    for x1 in np.linspace(x0, 1.5, 500):
        v = np.array([x0, x1, 1.0])
        if g_of(v) >= g_d_plus:
            max_sp_plus = max(max_sp_plus, spread_of(v))
log(f"  Max real spread possible on down (+++) (|g|>={g_d_plus:.4f}): {max_sp_plus:.4f}")

# 2. Independent R8h solve (real, (A, delta) free, hop)
log("\n=== 2. Real hop (R8h) across branches ===")
rng = np.random.default_rng(4242)
def unpack_r8h(x):
    return x[0:3] * np.exp(-1j * x[3]), x[4:7] * np.exp(-1j * x[7])

def branch_label(z):
    ev = np.linalg.eigvalsh(build_M_hop(z))
    o = np.argsort(np.abs(ev))
    s = np.sign(ev[o])
    if s[2] < 0:
        s = -s
    return ''.join('+' if v > 0 else '-' for v in s)

r8h_sols = []
r8h_with_js = []
for k in range(800):
    js = 1 if k % 2 == 0 else -1
    su, sd = rng.uniform(0.35, 1.05, 2)
    x0 = np.r_[su * (1 + 0.45 * rng.normal(size=3)), rng.uniform(-np.pi, np.pi),
               sd * (1 + 0.45 * rng.normal(size=3)), rng.uniform(-np.pi, np.pi)]
    res = least_squares(lambda x: quark_residuals(ckm_obs(*map(build_M_hop, unpack_r8h(x))), js),
                        x0, method='trf', xtol=1e-14, ftol=1e-14, gtol=1e-14, max_nfev=3000)
    if np.max(np.abs(res.fun)) < 1e-6:
        zu, zd = unpack_r8h(res.x)
        key_mod = tuple(np.round(np.sort(np.abs(zu)), 4)) + tuple(np.round(np.sort(np.abs(zd)), 4))
        key_mod_js = (key_mod, js)
        if key_mod not in [s[0] for s in r8h_sols]:
            r8h_sols.append((key_mod, res.x, js, zu, zd))
        if key_mod_js not in [s[0] for s in r8h_with_js]:
            r8h_with_js.append((key_mod_js, res.x, js, zu, zd))

log(f"  R8h distinct modulus-patterns (mod P and conj): {len(r8h_sols)}; distinct (modulus-pattern, J sign): {len(r8h_with_js)}")
for i, (_, x, js, zu, zd) in enumerate(r8h_sols):
    bu, bd = branch_label(zu), branch_label(zd)
    gd = g_of(np.abs(zd))
    evd = np.linalg.eigvalsh(build_M_hop(zd))
    log(f"    sol {i+1}: J={js:+d}, branches=({bu},{bd}), spreads=({spread_of(zu):.3f},{spread_of(zd):.3f}), g_d={gd:.4f}, down_min_ev={evd.min():.5f}")

# 3. R8h + electron: free branch vs Koide (+++) branch continuation
log("\n=== 3. Real hop + electron (R8h+e) ===")
def res_r8he(x, js):
    zu, zd = unpack_r8h(x[:8])
    t = x[8]
    ad = x[4:7]
    ze = (A_E / 2.0) * np.exp(-1j * D_E) * (t * ad)
    obs = ckm_obs(build_M_hop(zu), build_M_hop(zd))
    _, me = diag_left(build_M_hop(ze))
    re_ = (me[0]/me[2], me[1]/me[2])
    return np.r_[quark_residuals(obs, js), np.log(re_[0]/r_E0[0])/SIGL, np.log(re_[1]/r_E0[1])/SIGL]

best_r8he = None
for _, xq, js, _, _ in r8h_sols:
    for jtest in (js, -js):
        xbase = xq.copy()
        if jtest != js:
            xbase[3] = -xbase[3]
            xbase[7] = -xbase[7]
        for t0 in (1.15, 1.23, 1.3):
            r = least_squares(lambda x: res_r8he(x, jtest), np.r_[xbase, t0], method='trf', max_nfev=3000)
            c2 = 2 * r.cost
            if best_r8he is None or c2 < best_r8he[0]:
                best_r8he = (c2, r.x, jtest, r.fun)

c2, xbest, jsbest, fbest = best_r8he
ze_best = (A_E / 2.0) * np.exp(-1j * D_E) * (xbest[8] * xbest[4:7])
ev_e = np.linalg.eigvalsh(build_M_hop(ze_best))
_, me_best = diag_left(build_M_hop(ze_best))
log(f"  Best R8h+e (unrestricted branch): chi2 = {c2:.5f}, J={jsbest:+d}, s_d=1/t={1/xbest[8]:.4f}, g_d={g_of(np.abs(xbest[4:7])):.5f}")
log(f"    electron eigenvalues = {np.round(ev_e, 5)}, Q_e = {koide_Q(me_best):.8f}, electron log err = {np.round(fbest[8:]*SIGL, 8)}")

# Continuation on electron (+++) branch
x_cont = xbest.copy()
for eps in (1e-1, 1e-2, 1e-3, 1e-4, 1e-5, 1e-6):
    def res_koide_eps(y):
        zu, zd = unpack_r8h(y[:8])
        ze = (A_E / 2.0) * np.exp(-1j * D_E) * (y[8] * y[4:7])
        Se, Re = SR_of(ze)
        return np.r_[quark_residuals(ckm_obs(build_M_hop(zu), build_M_hop(zd)), jsbest),
                     (Se - S_E0) / eps, (Re - R_E0) / eps]
    best_step = None
    for x0 in [x_cont] + [x_cont * (1 + 0.02 * rng.normal(size=9)) for _ in range(5)]:
        r = least_squares(res_koide_eps, x0, method='trf', max_nfev=4000)
        if best_step is None or r.cost < best_step.cost:
            best_step = r
    x_cont = best_step.x
    qchi2 = float(np.sum(best_step.fun[:8]**2))
    log(f"  Koide (+++) continuation eps={eps:.0e}: quark_chi2={qchi2:.2f}, down_spread={spread_of(x_cont[4:7]):.4f}, g_d={g_of(np.abs(x_cont[4:7])):.6f}")

# 4. Key 'no solution' real sub-classes (200 starts each)
log("\n=== 4. Key 'no solution' real sub-classes (200 starts each) ===")
def min_chi2(name, builder, init_fn, nstarts=200, max_nfev=1500):
    best = None
    for k in range(nstarts):
        js = 1 if k % 2 == 0 else -1
        x0 = init_fn()
        r = least_squares(lambda x: builder(x, js), x0, method='trf', max_nfev=max_nfev)
        c2 = 2 * r.cost
        if best is None or c2 < best[0]:
            best = (c2, r.x, js)
    log(f"  {name}: min chi2 = {best[0]:.2f}")
    return best

min_chi2("R6h (quark fits fixed)",
         lambda x, js: quark_residuals(ckm_obs(build_M_hop((A_U0/2)*np.exp(-1j*D_U0)*x[:3]),
                                               build_M_hop((A_D0/2)*np.exp(-1j*D_D0)*x[3:6])), js),
         lambda: 1 + 0.4 * rng.normal(size=6))

def k4h_res(x, js):
    mf = lambda p, q: np.array([p * np.cos(2*np.pi*b/3) + q * np.sin(2*np.pi*b/3) for b in range(3)])
    zu = (A_E/2) * np.exp(-1j*D_E) * (1 + mf(x[0], x[1]))
    zd = (A_E/2) * np.exp(-1j*D_E) * (1 + mf(x[2], x[3]))
    return quark_residuals(ckm_obs(build_M_hop(zu), build_M_hop(zd)), js)
min_chi2("K4h (common Koide form)", k4h_res, lambda: 0.3 * rng.normal(size=4))

min_chi2("phiL (real linear, A/delta free)",
         lambda x, js: quark_residuals(ckm_obs(build_M_hop(x[1]*np.exp(-1j*x[2])*(1 + x[0]*F_U)),
                                               build_M_hop(x[3]*np.exp(-1j*x[4])*(1 + x[0]*F_D))), js),
         lambda: np.r_[0.3*rng.normal(), rng.uniform(0.4, 1.0), rng.uniform(-np.pi, np.pi), rng.uniform(0.4, 1.0), rng.uniform(-np.pi, np.pi)])

min_chi2("phiQ (real quadratic, A/delta free)",
         lambda x, js: quark_residuals(ckm_obs(build_M_hop(x[2]*np.exp(-1j*x[3])*(1 + x[0]*F_U + x[1]*F_U**2)),
                                               build_M_hop(x[4]*np.exp(-1j*x[5])*(1 + x[0]*F_D + x[1]*F_D**2))), js),
         lambda: np.r_[0.3*rng.normal(size=2), rng.uniform(0.4, 1.0), rng.uniform(-np.pi, np.pi), rng.uniform(0.4, 1.0), rng.uniform(-np.pi, np.pi)])

min_chi2("Rdc (down amounts equal, up real free)",
         lambda x, js: quark_residuals(ckm_obs(build_M_hop(x[0:3]*np.exp(-1j*x[3])),
                                               build_M_hop(x[4]*np.exp(-1j*x[5])*np.ones(3))), js),
         lambda: np.r_[rng.uniform(0.4, 1.0)*(1+0.4*rng.normal(size=3)), rng.uniform(-np.pi, np.pi), rng.uniform(0.4, 1.0), rng.uniform(-np.pi, np.pi)])

min_chi2("Ruc (up amounts equal, down real free)",
         lambda x, js: quark_residuals(ckm_obs(build_M_hop(x[4]*np.exp(-1j*x[5])*np.ones(3)),
                                               build_M_hop(x[0:3]*np.exp(-1j*x[3]))), js),
         lambda: np.r_[rng.uniform(0.4, 1.0)*(1+0.4*rng.normal(size=3)), rng.uniform(-np.pi, np.pi), rng.uniform(0.4, 1.0), rng.uniform(-np.pi, np.pi)])

def r8we_res(x, js):
    hu = np.r_[1.0, x[0:2]]
    hd = np.r_[1.0, x[4:6]]
    Mu = build_M_whole(2*np.sin(x[2]), x[3], hu)
    Md = build_M_whole(2*np.sin(x[6]), x[7], hd)
    Me = build_M_whole(A_E, D_E, hd)
    _, me = diag_left(Me)
    re_ = (me[0]/me[2], me[1]/me[2])
    return np.r_[quark_residuals(ckm_obs(Mu, Md), js), np.log(re_[0]/r_E0[0])/SIGL, np.log(re_[1]/r_E0[1])/SIGL]
min_chi2("R8w+e (whole weighting + electron)", r8we_res,
         lambda: np.r_[1+0.3*rng.normal(size=2), rng.uniform(0.3, 1.3), rng.uniform(-np.pi, np.pi),
                       1+0.3*rng.normal(size=2), rng.uniform(0.3, 1.3), rng.uniform(-np.pi, np.pi)],
         nstarts=80, max_nfev=400)

with open('<local-path>', 'w') as f:
    f.write("\n".join(out) + "\n")
