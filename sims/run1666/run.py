"""Run 1666: does the model supply the ruler? Candidates A-E. Units: cube side 1, c = 1/2.
Light: H = C(x) theta(k) with coordinate light speed factor C = clock/ruler. Reuses run1664's eikonal tracer."""
import sys, json, numpy as np, sympy as sp
sys.path.insert(0, '<local-path>')
import run as R
from run import theta, gtheta, light_case, Lshap, trace, C0
OUT = {}
U = sp.symbols('U', positive=True)
# counts: shares from run 1636: n_alpha = T/2 (1 - U/2), n_omega = T/2 (1 + U/2) (u = U/2; M = 12 m/(pi T))
na = 1 - U/2; nw = 1 + U/2
N = na/nw
cands = {   # name: (clock factor, length factor lam: places per coordinate length relative to far)
 'R1 as it stands (clock on mass only)': (1, 1),
 'A  clock N=n_a/n_w on everything':       (N, 1),
 'A2 clock = n_a/n_inf only (tick needs a tick walker)': (na, 1),
 'A3 clock = sqrt(N) per chi, pair event':  (sp.sqrt(N), 1),
 'B0 P1 read literally: total per place T uniform => places uniform': (N, 1),
 'B1 places per VOLUME ~ n_w (denser where bits are more)': (N, nw**sp.Rational(1,3)),
 'B2 places per volume ~ n_w^2 (meetings of two bits)':     (N, nw**sp.Rational(2,3)),
 'B3 places per volume ~ 1/N':                               (N, N**sp.Rational(-1,3)),
 'B4 places per volume ~ n_a (sparser)':                     (N, na**sp.Rational(1,3)),
 'B5 places per volume ~ n_a n_w (meetings of tick x bit)':  (N, (na*nw)**sp.Rational(1,3)),
 'B6 length = meetings of two bits, (2w)^2 per LENGTH (old STA-005 reading)': (N, nw**2),
 'C1 lazy walk, delay ~ n_w met (kappa=1)': (1/nw, 1),
 'C2 lazy walk, delay ~ n_a met (kappa=1)': (1/na, 1),
 'C3 lazy walk, delay ~ total (uniform)':   (1, 1),
 'C4 lazy walk, delay ~ n_a n_w':           (1/(na*nw), 1),
 'E1 pair, each chi at N, pair energy adds (H=N(th1+th2))': (N, 1),
 'E2 pair hop = product of the two chi rates, each chi at N': (N**2, 1),
 'E3 each chi at sqrt(N), light = one chi each': (sp.sqrt(N), 1),
 'Control: Schwarzschild, clock N, length psi^2': (N, nw**2),
}
def ser(e):
    s = sp.series(e, U, 0, 3).removeO()
    return [float(s.coeff(U, i)) for i in range(3)]
rows = {}
for nm, (clk, lam) in cands.items():
    Cx = clk/lam
    c1 = ser(clk)[1]; l1 = ser(lam)[1] if lam != 1 else 0.0; C1 = ser(Cx)[1]
    rows[nm] = dict(clock_coef=c1, length_coef=l1, speed_coef=C1, K_first_order=-C1)
    print(f"{nm:75s} clock {c1:+.4f} U   length {l1:+.4f} U   C = 1 {C1:+.4f} U   K = {-C1:+.4f}")
OUT['first_order_table'] = rows
# ---------------------------------------------------------------- ray tracing for each speed function C(x)
sub = {}
def mkC(Cexpr):
    f = sp.lambdify(U, Cexpr, 'numpy'); df = sp.lambdify(U, sp.diff(Cexpr, U), 'numpy')
    return f, df
def make_H(rule, M, nu=None, cont=False):
    if isinstance(rule, tuple) and rule[0] == 'Cl':
        f, df = rule[1]
        def H(x, k):
            r = np.linalg.norm(x); u = M/r
            c = f(u); gc = df(u)*(-M/r**2)*x/r
            return c*theta(k), c*gtheta(k), theta(k)*gc
        return H
    raise ValueError
R.make_H = make_H
tr = {}
for nm, (clk, lam) in cands.items():
    if nm.startswith('B0') or nm.startswith('C3') or nm.startswith('A2') and False: pass
    Cx = sp.simplify(clk/lam)
    fd = mkC(Cx); rows_ = []
    for b in (20., 40.):
        M = 5e-4*b/40.
        a, dt, v0 = light_case(('Cl', fd), M, b, 0.05)
        S = Lshap(300*b, 300*b, b)
        rows_.append(dict(b=b, K=a*b/(2*M), shapiro=dt/(2*M*S)))
    tr[nm] = rows_
    print(f"{nm:75s} K {rows_[0]['K']:+.4f} {rows_[1]['K']:+.4f}  Shapiro {rows_[0]['shapiro']:+.4f} {rows_[1]['shapiro']:+.4f}", flush=True)
OUT['ray_trace'] = tr
# ---------------------------------------------------------------- body law at speed v: E^2 = (m N)^2 + C^2 c^2 k^2 ; ratio to Newton predicted 1 + (kappa-1) v^2
def body_ratio(fd, v, m=0.1, b=40., p=1):
    f, df = fd
    k = m*v/(C0*np.sqrt(1-v*v)); M = 5e-4*b*v*v
    Nf = lambda u: ((2-u)/(2+u))**p; dN = lambda u: -p*((2-u)/(2+u))**(p-1)*4/(2+u)**2
    def H(x, kk):
        r = np.linalg.norm(x); u = M/r; n = Nf(u); c = f(u)
        gu = (-M/r**2)*x/r
        kk2 = C0**2*(kk@kk); E = np.sqrt((m*n)**2 + c*c*kk2)
        dEdx = (m*m*n*dN(u) + c*df(u)*kk2)/E*gu
        return E, c*c*C0**2*kk/E, dEdx
    X = 300*b; x0 = np.array([-X, b, 0.]); k0 = np.array([k, 0, 0.])
    a, t, y, v0 = trace(H, x0, k0, X)
    vv = v0[0]/C0
    return vv, a/(2*M/(b*vv**2))
bod = {}
for nm in ['R1 as it stands (clock on mass only)', 'A  clock N=n_a/n_w on everything', 'A3 clock = sqrt(N) per chi, pair event', 'B6 length = meetings of two bits, (2w)^2 per LENGTH (old STA-005 reading)', 'B1 places per VOLUME ~ n_w (denser where bits are more)', 'C2 lazy walk, delay ~ n_a met (kappa=1)', 'E2 pair hop = product of the two chi rates, each chi at N']:
    clk, lam = cands[nm]; fd = mkC(sp.simplify(clk/lam)); K = -rows[nm]['speed_coef']
    rr = []
    for v in (0.05, 0.3, 0.6, 0.9):
        vv, ra = body_ratio(fd, v); rr.append((vv, ra, 1+(K-1)*vv**2))
    bod[nm] = rr
    print(nm[:50], [(round(a, 3), round(b_, 4), round(c, 4)) for a, b_, c in rr], flush=True)
# E2 hostile consistency: pair event r^2 with r = N for EVERYTHING (rest phase nu N^2 too)
fdE2 = mkC(sp.simplify(N**2)); e2 = []
for v in (0.05, 0.5):
    vv, ra = body_ratio(fdE2, v, p=2); e2.append((vv, ra))
print('E2 with rest phase nu N^2 too: body ratio to Newton', e2, flush=True)
bod['E2 consistent (rest phase N^2 too)'] = e2
OUT['body_ratio_(v,measured,1+(K-1)v^2)'] = bod
# ---------------------------------------------------------------- D: isotropic changes of the scattering on the net's spin-1 bands
sys.path.insert(0, '<local-path>')
import importlib.util
spec = importlib.util.spec_from_file_location('lib53', '<local-path>'); m_ = importlib.util.module_from_spec(spec); spec.loader.exec_module(m_)
L, Rr, order, S8, Rev = m_.L, m_.R, m_.order, m_.S8, m_.Rev
def F(a, k, G): return np.cos(k/2)*np.eye(4) - np.sin(k/2)*G[a]
def blk(A, B): return np.block([[A, np.zeros((4, 4))], [np.zeros((4, 4)), B]])
def Vst(k, S):
    A = F(2, k[2], L)@F(1, k[1], L)@F(0, k[0], L); B = F(0, k[0], L)@F(1, k[1], L)@F(2, k[2], L)
    return Rev@blk(A, B)@S
u8 = np.ones(8)/np.sqrt(8); P = np.outer(u8, u8)
print('S8 = 2P - 1 check', np.abs(S8 - (2*P - np.eye(8))).max())
def Sgen(phi, chi):   # unitary scalar deformations: phase phi on the uniform vector, chi on all the rest (general isotropic one)
    return np.exp(1j*chi)*(np.eye(8) - P) * (-1) + np.exp(1j*(chi+phi))*P*1.0 if False else (-np.exp(1j*chi))*(np.eye(8)-P) + np.exp(1j*(chi+phi))*P
def eig(U_): return np.linalg.eigvals(U_)
def dshift(k, p, c, eps=1e-6):
    base = eig(Vst(k, Sgen(0, 0))); a = eig(Vst(k, Sgen(p*eps, c*eps))); b = eig(Vst(k, Sgen(-p*eps, -c*eps)))
    out = []
    for l0 in base:
        la = a[np.argmin(abs(a-l0))]; lb = b[np.argmin(abs(b-l0))]
        out.append((float(np.angle(l0)), float(np.angle(la/lb)/(2*eps))))
    return sorted(out)
chk = 0
dres = {}
for kk in (0.02, 0.1, 0.3):
    k = np.array([1., .7, .4]); k = k/np.linalg.norm(k)*kk
    th = 0.5*np.arccos(np.prod(np.cos(k)))
    out = {}
    for lab, (p, c) in {'phi: phase on uniform vector only': (1, 0), 'chi: phase on all other vectors': (0, 1), 'global phase on all links (phi=chi)': (1, 1)}.items():
        out[lab] = dshift(k, p, c)
    dres[str(kk)] = out
    print('k', kk, 'theta(k) =', round(th, 5))
    for lab, o in out.items(): print('  ', lab, [(round(x, 4), round(y, 3)) for x, y in o])
OUT['D_isotropic_scattering'] = dres
json.dump(OUT, open('<local-path>', 'w'), indent=1, default=float)
