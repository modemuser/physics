"""Independent check of R8w+e (whole weighting + electron) and the chi2 ~ 1.25 basin of 1 + c F."""
import numpy as np
from scipy.optimize import least_squares

MQ = dict(u=1.375e-5, c=7.401e-3, d=1.115e-3, s=2.228e-2)
SIGQ = dict(u=0.2, c=0.05, d=0.1, s=0.08)
CKM = dict(Vus=0.225, Vcb=0.041, Vub=0.0037, J=3.0e-5)
SIGV = dict(Vus=0.005, Vcb=0.03, Vub=0.05, J=0.05)
A_E, D_E = np.sqrt(2.0), 2.0 / 9.0
SIGL = 1e-4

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

z_E0 = (A_E / 2.0) * np.exp(-1j * D_E) * np.ones(3)
_, m_E0 = diag_left(build_M_hop(z_E0))
r_E0 = (m_E0[0]/m_E0[2], m_E0[1]/m_E0[2])

rng = np.random.default_rng(13579)
out = []
def log(s):
    print(s)
    out.append(s)

# 1. R8w+e (bounded max_nfev=400, 120 starts)
def r8we_res(x, js):
    hu = np.r_[1.0, x[0:2]]
    hd = np.r_[1.0, x[4:6]]
    Mu = build_M_whole(2*np.sin(x[2]), x[3], hu)
    Md = build_M_whole(2*np.sin(x[6]), x[7], hd)
    Me = build_M_whole(A_E, D_E, hd)
    _, me = diag_left(Me)
    re_ = (me[0]/me[2], me[1]/me[2])
    return np.r_[quark_residuals(ckm_obs(Mu, Md), js), np.log(re_[0]/r_E0[0])/SIGL, np.log(re_[1]/r_E0[1])/SIGL]

best_w = None
for k in range(120):
    js = 1 if k % 2 == 0 else -1
    x0 = np.r_[1 + 0.35*rng.normal(size=2), rng.uniform(0.3, 1.3), rng.uniform(-np.pi, np.pi),
               1 + 0.35*rng.normal(size=2), rng.uniform(0.3, 1.3), rng.uniform(-np.pi, np.pi)]
    r = least_squares(lambda x: r8we_res(x, js), x0, method='trf', max_nfev=400)
    c2 = 2 * r.cost
    if best_w is None or c2 < best_w[0]:
        best_w = (c2, r.x, js)
log(f"R8w+e (120 starts, max_nfev=400): min chi2 = {best_w[0]:.2f}, h_d = {np.round(np.r_[1.0, best_w[1][4:6]], 4)}")

# 2. Full 1 + cF with wider s_u, s_d up to 1.4 (400 starts)
best_c = None
mins_c = []
for k in range(400):
    js = 1 if k % 2 == 0 else -1
    x0 = np.r_[0.3 * rng.normal(size=2), rng.uniform(0.5, 1.4), rng.uniform(-np.pi, np.pi),
               rng.uniform(0.5, 1.4), rng.uniform(-np.pi, np.pi)]
    def res_c(x):
        c = x[0] + 1j * x[1]
        zu = x[2] * np.exp(-1j * x[3]) * (1 + c * F_U)
        zd = x[4] * np.exp(-1j * x[5]) * (1 + c * F_D)
        return quark_residuals(ckm_obs(build_M_hop(zu), build_M_hop(zd)), js)
    r = least_squares(res_c, x0, method='trf', max_nfev=1500)
    c2 = 2 * r.cost
    if best_c is None or c2 < best_c[0]:
        best_c = (c2, r.x, js)
    if c2 < 6.0:
        key = (round(c2, 2), round(abs(r.x[0]), 3), round(abs(r.x[1]), 3))
        if key not in [m[0] for m in mins_c]:
            mins_c.append((key, c2, r.x, js))
mins_c.sort(key=lambda t: t[1])
log(f"Full 1 + cF wider s in [0.5, 1.4] (400 starts): min chi2 = {best_c[0]:.3f}")
for _, c2, x, js in mins_c[:6]:
    log(f"  chi2={c2:.3f}: c={x[0]:+.4f}{x[1]:+.4f}i, A_u^2={(2*x[2])**2:.3f}, d_u={x[3]:+.4f}, A_d^2={(2*x[4])**2:.3f}, d_d={x[5]:+.4f}, J={js:+d}")

with open('<local-path>', 'w') as f:
    f.write("\n".join(out) + "\n")
