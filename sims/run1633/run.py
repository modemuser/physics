"""run1633: candidates for 'a count' on the E12 net (Grover walk S8 = J/4 - 1 on the BCC graph / M).
Writes <local-path> Cube side 1: link directions d = sigma/2, sigma in {+-1}^3; forward = product +1."""
import json, itertools, numpy as np, sympy as sp
OUT = {}
sig = [s for s in itertools.product([1, -1], repeat=3)]
fw = np.array([1 if s[0]*s[1]*s[2] == 1 else -1 for s in sig])          # T_l = +1 forward, -1 backward
d = np.array(sig, float) / 2
rev = [sig.index(tuple(-x for x in s)) for s in sig]
Pi = np.zeros((8, 8)); 
for l in range(8): Pi[rev[l], l] = 1
S8 = np.ones((8, 8)) / 4 - np.eye(8)

def U(k, nu=0.0):
    D = np.diag(np.exp(1j * (d @ k - nu * fw)))
    return Pi @ D @ S8

def cosw(k, nu):
    s = np.array([d[i] for i in range(8) if fw[i] == 1])
    return np.mean(np.cos(s @ k - nu))

# ---------- check dispersion and eigenvector
rng = np.random.default_rng(1)
maxerr = 0
for _ in range(50):
    k = rng.normal(size=3); nu = rng.uniform(0, 3)
    ev = np.linalg.eigvals(U(k, nu))
    c = cosw(k, nu); w = np.arccos(c)
    tgt = np.exp(1j * w)
    maxerr = max(maxerr, min(abs(ev - tgt)), min(abs(ev - np.conj(tgt))))
OUT['dispersion_check_maxerr'] = maxerr

def eigvec(k, nu):
    c = cosw(k, nu); w = np.arccos(c)
    Um = U(k, nu); ev, V = np.linalg.eig(Um)
    j = np.argmin(abs(ev - np.exp(1j * w)))
    v = V[:, j]; return w, v / np.linalg.norm(v)

# irreps of the cube: functions on corners
def fn(f): return np.array([f(*s) for s in sig], float)
ones = fn(lambda x, y, z: 1); X = [fn(lambda x, y, z: x), fn(lambda x, y, z: y), fn(lambda x, y, z: z)]
XY = [fn(lambda x, y, z: x*y), fn(lambda x, y, z: x*z), fn(lambda x, y, z: y*z)]; XYZ = fn(lambda x, y, z: x*y*z)
def comp(v, basis):
    return sum(abs(np.vdot(b / np.linalg.norm(b), v)) ** 2 for b in basis)
def shares(k, nu):
    w, v = eigvec(k, nu)
    aT = np.sum(abs(v[fw == 1]) ** 2); oT = np.sum(abs(v[fw == -1]) ** 2)
    return dict(w=w, aT=aT, oT=oT, s1=comp(v, [ones]), sx=comp(v, X), sxy=comp(v, XY), sxyz=comp(v, [XYZ]))

# ---------- A / C : HF theorem dw/dnu = aT - oT, rest, light
rows = []
for _ in range(8):
    k = rng.normal(size=3) * 0.8; nu = rng.uniform(0.2, 2.8)
    h = 1e-6
    wp = np.arccos(cosw(k, nu + h)); wm = np.arccos(cosw(k, nu - h))
    sh = shares(k, nu)
    rows.append(dict(k=k.tolist(), nu=nu, dw_dnu=(wp - wm) / (2 * h), aT_minus_oT=sh['aT'] - sh['oT']))
OUT['HF'] = rows
print('HF: max |dw/dnu - (aT-oT)| =', max(abs(r['dw_dnu'] - r['aT_minus_oT']) for r in rows))
OUT['HF_maxerr'] = max(abs(r['dw_dnu'] - r['aT_minus_oT']) for r in rows)
# rest, light
OUT['rest'] = [shares(np.zeros(3) + 1e-9, nu) for nu in (0.3, 1.0, 2.0)]
OUT['light_nu0'] = [dict(kmag=km, **shares(km * np.array([1, 0, 0]) + 1e-9, 1e-9)) for km in (0.2, 0.5, 1.0)]
print('rest', OUT['rest'][1]); print('light', OUT['light_nu0'][0])

# velocity relations: body at nu, small k along x: group velocity vs aT-oT
def gradw(k, nu, h=1e-6):
    g = np.zeros(3)
    for j in range(3):
        e = np.zeros(3); e[j] = h
        g[j] = (np.arccos(cosw(k + e, nu)) - np.arccos(cosw(k - e, nu))) / (2 * h)
    return g
tab = []
for nu in (0.4, 1.0, 1.5):
    for km in (0.05, 0.3, 0.8):
        k = np.array([km, 0.0, 0.0]); sh = shares(k, nu); g = gradw(k, nu)
        dwdnu = sh['aT'] - sh['oT']
        tab.append(dict(nu=nu, k=km, w=sh['w'], v=np.linalg.norm(g), dt_dtau=dwdnu, aT=sh['aT'], s1=sh['s1'], sx=sh['sx'], sxy=sh['sxy'], sxyz=sh['sxyz'],
                        one_minus_dtdtau2=1 - dwdnu ** 2, four_aoT=4 * sh['aT'] * sh['oT']))
OUT['velocity_table'] = tab
for r in tab: print({a: round(b, 5) for a, b in r.items()})
# tests of candidate relations: is 1-(dt/dtau)^2 related to v^2 / something? record ratios
for r in tab:
    r['ratio_(1-dt^2)/v^2'] = r['one_minus_dtdtau2'] / r['v'] ** 2

# ---------- A static: harmonic complex k (C = 1): Jordan block, link amounts grow linearly in time
def harm_k(a, ky_dir=1):
    ky = 2*np.arccos(1/np.cosh(a/2)); return np.array([1j*a, ky, 0])
jr = []
for a in (0.1, 0.2, 0.4, 0.8):
    k = harm_k(a); M = U(k) - np.eye(8)
    ranks = [int(np.linalg.matrix_rank(np.linalg.matrix_power(M, n), tol=1e-9)) for n in (1, 2, 3)]
    u_, s_, vh = np.linalg.svd(M @ M); n2 = vh[s_ < 1e-9].conj().T
    u_, s_, vh = np.linalg.svd(M); n1 = vh[s_ < 1e-9].conj().T
    pn1 = abs(np.ones(8) @ n1).max()
    # psi0 in null(M^2) with p = 1, minimal norm and minimal (U-1)psi0
    from scipy.optimize import minimize
    p_row = np.ones(8) @ n2; c = np.linalg.lstsq(p_row[None, :], np.array([1.0]), rcond=None)[0]
    psi0 = n2 @ c; psi1 = M @ psi0
    jr.append(dict(a=a, k=[complex(x).real for x in k[:2]], C=complex(np.prod(np.cos(k/2))).real, ranks_U_minus_1_pow_123=ranks, p_of_eigvecs_max=float(pn1),
                   norm_psi1_over_p=float(np.linalg.norm(psi1)), norm_psi0_over_p=float(np.linalg.norm(psi0)), kmag=float(abs(k).max())))
    print(jr[-1])
OUT['jordan'] = jr

# ---------- B: classical shadow: T = squares of S8 entries; Bloch operator; static and time roots
T8 = np.ones((8, 8)) / 16 + 0.5 * np.eye(8)
OUT['T8_rowsum'] = float(T8.sum(0)[0]); OUT['T8_reversal'] = float(T8[0, 0]); OUT['T8_other'] = float(T8[0, 1])
def Uc(k):  # same phases (nu=0), arrival on the reverse link: eigenvalue problem for walker counts
    return Pi @ np.diag(np.exp(1j * (d @ k))) @ T8
maxe = 0
for _ in range(40):
    k = rng.normal(size=3)
    Cc = np.mean(np.exp(1j * (d @ k)))             # mean over the 8 links
    r = np.roots([2, -Cc, -1])
    ev = np.linalg.eigvals(Uc(k))
    maxe = max(maxe, max(min(abs(ev - x)) for x in r))
OUT['classical_roots_check_maxerr'] = maxe
print('classical 2 lam^2 - C lam - 1 = 0 root check', maxe)
# static: complex harmonic k: lam = 1 simple, no Jordan; link counts f_b = N(e_b/12 + 1/24)
st = []
for a in (0.2, 0.8):
    k = harm_k(a); M = Uc(k) - np.eye(8)
    ranks = [int(np.linalg.matrix_rank(np.linalg.matrix_power(M, n), tol=1e-9)) for n in (1, 2)]
    ev, V = np.linalg.eig(Uc(k)); j = np.argmin(abs(ev - 1)); v = V[:, j]
    # Uc conventions: v_b = N*(e_b/12+1/24) with e_b = e^{+- i k.d_b}: test both
    N = v.sum(); eb = np.exp(1j * (d @ k)); err = min(np.linalg.norm(v - N * (eb / 12 + 1 / 24)), np.linalg.norm(v - N * (np.conj(eb) / 12 + 1 / 24)),
         np.linalg.norm(v[rev] - N * (eb / 12 + 1 / 24)), np.linalg.norm(v[rev] - N * (np.conj(eb) / 12 + 1 / 24)))
    st.append(dict(a=a, ranks=ranks, formula_err=float(err), other_eigs=[complex(x).real for x in np.sort(ev.real)]))
    print(st[-1])
OUT['classical_static'] = st
# diffusion: lam(k) for small k, k along x
D_est = []
for km in (0.01, 0.02):
    k = np.array([km, 0, 0]); ev = np.linalg.eigvals(Uc(k)); lam = ev[np.argmax(ev.real)].real
    D_est.append(dict(k=km, one_minus_lam_over_k2=(1 - lam) / km ** 2))
OUT['diffusion_D_per_axis'] = D_est; print('D (cube side 1)', D_est, ' expect 1/24 =', 1 / 24)
# real-space identity check for any n (harmonic or not): f(x,b)=n(x+b)/12+n(x)/24 solves f(x',b)=n(x'+b)/16+f(x'+b,-b)/2 : symbolic
nb, n0, nbr = sp.symbols('nb n0 nbr')   # n(x'+b), n(x'), 
OUT['realspace_identity_residual'] = str(sp.simplify((nb/12 + n0/24) - (nb/16 + (n0/12 + nb/24)/2)))
json.dump(OUT, open('<local-path>', 'w'), default=lambda o: o.tolist() if hasattr(o, 'tolist') else str(o), indent=1)
