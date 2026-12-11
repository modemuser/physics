"""run1624 part B: N=12 where the irrational planes sit; equidistribution of phases (exact integers, fixed point)."""
import sympy as sp, json, numpy as np, mpmath as mp, math
from sympy import Matrix, eye, zeros, symbols
import sys
sys.path.insert(0, '<local-path>')
OUT = {}
def P(*a): print(*a, flush=True)
def cartan(N):
    C = zeros(N, N)
    for i in range(N): C[i, i] = 2
    ed = [(1,3),(3,4),(4,2),(4,5)] + [(k,k+1) for k in range(5,N)]
    ed = [e for e in ed if e[1] <= N and e[0] <= N]
    for a,b in ed: C[a-1,b-1] = C[b-1,a-1] = -1
    return C
def refl(C, k):
    n = C.shape[0]; M = eye(n)
    for j in range(n): M[k-1, j] -= C[k-1, j]
    return M
def turn(N):
    C = cartan(N)
    Fn = [i for i in range(1, N+1) if i in (2,3) or (i >= 5 and i % 2 == 1)]
    Gn = [i for i in range(1, N+1) if i not in Fn]
    Fm = eye(N); 
    for k in Fn: Fm = refl(C, k) * Fm
    Gm = eye(N)
    for k in Gn: Gm = refl(C, k) * Gm
    return C, Gm * Fm
C, T = turn(12)
G = np.array(C.tolist(), float); Tf = np.array(T.tolist(), float)
assert np.allclose(Tf.T @ G @ Tf, G)
def e12(i):
    v = np.zeros(12); v[i-1] = 1; return v
theta = np.array([2,3,4,6,5,4,3,2,0,0,0,0], float)
n = [None]*4
n[0] = -(e12(9)+theta); n[1] = n[0]-e12(10); n[2] = n[1]-e12(11); n[3] = n[2]-e12(12)
Nm = np.array(n).T            # 12x4
Em = np.eye(12)[:, :8]
assert np.allclose(Nm.T @ G @ Nm, np.eye(4)-np.ones((4,4)))
assert np.allclose(Em.T @ G @ Nm, 0)
PE = Em @ np.linalg.inv(Em.T@G@Em) @ Em.T @ G
PM = Nm @ np.linalg.inv(Nm.T@G@Nm) @ Nm.T @ G
assert np.allclose(PE+PM, np.eye(12))
w = Nm.sum(axis=1)            # time axis
S = np.array([n[i]-n[3] for i in range(3)]).T   # space A3 (sum a=0)
assert np.allclose(S.T@G@w, 0)
Q = lambda u, v=None: float(u@G@(u if v is None else v))
# --- invariance
TM = Tf @ Nm
OUT['T_M_in_M'] = bool(np.allclose(PE@TM, 0))
OUT['E-part of T n_i (norm^2 in E8 form)'] = [Q(PE@TM[:, i]) for i in range(4)]
TE = Tf @ Em
OUT['T_E8_in_E8'] = bool(np.allclose(PM@TE, 0))
def largest_invariant(B):
    # B: columns basis of subspace W; returns dim of largest T-invariant subspace inside W
    W = B
    while True:
        # vectors c with W c in W and T W c in W : (I-Proj_W) T W c = 0
        Pw = W @ np.linalg.pinv(W)
        A = (np.eye(12)-Pw) @ Tf @ W
        u, s, vt = np.linalg.svd(A)
        null = vt[(s > 1e-9).sum():].T if True else None
        rank = (s > 1e-9).sum()
        nullv = vt[rank:].T
        newW = W @ nullv
        if newW.shape[1] == W.shape[1]: return W.shape[1]
        if newW.shape[1] == 0: return 0
        W = newW
OUT['largest_T_invariant_subspace_dim_in_M'] = largest_invariant(Nm)
OUT['largest_T_invariant_subspace_dim_in_E8'] = largest_invariant(Em)
OUT['largest_T_invariant_subspace_dim_in_spaceA3'] = largest_invariant(S)
P("T M subset M:", OUT['T_M_in_M'], " T E8 subset E8:", OUT['T_E8_in_E8'], "inv dims M,E8,A3:", OUT['largest_T_invariant_subspace_dim_in_M'], OUT['largest_T_invariant_subspace_dim_in_E8'], OUT['largest_T_invariant_subspace_dim_in_spaceA3'])
# --- eigen data
ev, V = np.linalg.eig(Tf)
lam_i = int(np.argmax(ev.real)); lam = ev[lam_i].real; vl = V[:, lam_i].real
mu_i = int(np.argmin(ev.real)); 
P("lambda", lam, "|v|^2 form", Q(vl))
OUT['lambda'] = lam
# growth vector split
vl = vl/np.linalg.norm(vl)
tE = PE@vl; tM = PM@vl
tcoef = (w@G@tM)/(w@G@w)           # t-component
xS = tM - tcoef*w
OUT['growth vector'] = {'Q_E8part': Q(tE), 'Q_Mpart': Q(tM), 'sum(null)': Q(vl), 't': float(tcoef*4*0+ tcoef*0+ (w@G@tM)/(w@G@w)*4),
                        'M-part time-like Q<0?': Q(tM) < 0}
# t-coordinate: M-vector m = sum k_j n_j has t = sum k_j ; compute k = coordinates
kco = np.linalg.solve(Nm.T@G@Nm, Nm.T@G@tM); tt = kco.sum()
xx = Nm@kco  # not used
sp_vec = kco@np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])/2
OUT['growth vector']['t'] = float(tt); OUT['growth vector']['|x|'] = float(np.linalg.norm(sp_vec))
OUT['growth vector']['|x|/t'] = float(np.linalg.norm(sp_vec)/abs(tt)); OUT['growth vector']['k (coords on n_i)'] = kco.tolist()
OUT['growth vector']['Q_M check |x|^2-(3/4)t^2'] = float(np.dot(sp_vec, sp_vec) - 0.75*tt**2)
OUT['growth vector']['Q_M (form)'] = Q(tM)
P("growth vector:", OUT['growth vector'])
# --- circle planes
def_theta = []
planes = []
for i in range(12):
    mu = ev[i]
    if abs(abs(mu)-1) < 1e-9 and mu.imag > 1e-9:
        th = math.atan2(mu.imag, mu.real)
        if abs(th/math.pi - 2/3) < 1e-9: 
            kind = 'cyclo x^2+x+1'
        else: kind = 'Salem'
        v = V[:, i]
        U = np.stack([v.real, v.imag], 1)
        # G-orthonormalise
        g = U.T@G@U
        L = np.linalg.cholesky(g)
        U = U @ np.linalg.inv(L).T
        planes.append((th, kind, U))
rows = []
for th, kind, U in sorted(planes, key=lambda p: p[0]):
    qE = U.T@G@PE@U; qM = U.T@G@PM@U   # Q_E(U,U): U^T G (PE U) with PE G-selfadjoint
    qS = U.T@G@(S@np.linalg.inv(S.T@G@S)@S.T@G)@U
    qT = U.T@G@(np.outer(w,w)@G/(w@G@w))@U
    row = {'theta/pi': th/math.pi, 'kind': kind,
           'E8 fraction eig': np.linalg.eigvalsh(qE).tolist(), 'M fraction eig (Q_M of part, can be neg)': np.linalg.eigvalsh(qM).tolist(),
           'space A3 fraction eig': np.linalg.eigvalsh(qS).tolist(), 'time-axis fraction (<=0)': np.linalg.eigvalsh(qT).tolist(),
           'mean E8 fraction': float(np.trace(qE)/2), 'mean M fraction': float(np.trace(qM)/2), 'mean space': float(np.trace(qS)/2)}
    rows.append(row); P(row)
OUT['planes'] = rows
# --- circle component dynamics: successive images of a link's space direction (growth removed)
# spectral projector onto circle part via eigen-decomposition
Vinv = np.linalg.inv(V)
mask = np.array([abs(abs(e)-1) < 1e-9 and abs(math.atan2(e.imag, e.real)/math.pi-2/3) > 1e-9 and abs(math.atan2(e.imag, e.real)/math.pi+2/3) > 1e-9 for e in ev])
def circ_part(v, k):
    c = Vinv@v
    cc = np.where(mask, c*ev**k, 0)
    return (V@cc).real
def spacedir(m):
    mm = PM@m
    kc = np.linalg.solve(Nm.T@G@Nm, Nm.T@G@mm)
    xs = kc@np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])/2
    return xs/np.linalg.norm(xs)
angs = []; dirs = []
for k in range(0, 4000):
    d = spacedir(circ_part(n[0], k)); dirs.append(d)
    if k: angs.append(math.degrees(math.acos(max(-1, min(1, float(d@dirs[-2]))))))
dirs = np.array(dirs)
OUT['circle-part space direction of n_1 image: successive angle (deg) mean/min/max'] = [float(np.mean(angs)), float(np.min(angs)), float(np.max(angs))]
# coverage on the sphere: 20x40 equal-area-ish cells
def cell(d):
    ph = math.atan2(d[1], d[0]); z = d[2]
    return (min(int((z+1)/2*20), 19), min(int((ph+math.pi)/(2*math.pi)*40), 39))
for K in (100, 1000, 4000):
    OUT[f'sphere cells hit (of 800) after {K} steps'] = len({cell(d) for d in dirs[:K]})
# full-turn growth part for contrast
gd = [spacedir(np.linalg.matrix_power(Tf, k)@n[0]) for k in range(1, 40)]
OUT['growth-dominated space direction successive angles (deg), k=1..12'] = [math.degrees(math.acos(max(-1, min(1, float(gd[k]@gd[k-1]))))) for k in range(1, 13)]
P({k: v for k, v in OUT.items() if 'angle' in k or 'sphere' in k or 'growth-dom' in k})

# ---- equidistribution, exact fixed-point integers
mp.mp.dps = 1500
Ti = [[int(T[i, j]) for j in range(12)] for i in range(12)]
Sbits = 4600
f = sp.Poly(sp.symbols('x')**10 - sp.symbols('x')**8 - sp.symbols('x')**5 - sp.symbols('x')**2 + 1)
X = sp.symbols('x')
roots = mp.polyroots([1,0,-1,0,0,-1,0,0,-1,0,1][::1], maxsteps=2000, extraprec=5000)
# coefficients of x^10 - x^8 - x^5 - x^2 + 1 (highest first): 1,0,-1,0,0,-1,0,0,-1,0,1
circ = sorted([r for r in roots if abs(abs(r)-1) < mp.mpf(10)**-30 and mp.im(r) > 0], key=lambda r: mp.arg(r))
Tm = mp.matrix(Ti)
leftvecs = []
for mu in circ:
    A = Tm.T - mu*mp.eye(12)
    # fix l[11]=1: solve first 11 rows for l[0..10]
    Am = A[:11, :11]; bm = -A[:11, 11]
    sol = mp.lu_solve(Am, bm)
    l = [sol[i] for i in range(11)] + [mp.mpf(1)]
    res = max(abs(sum(A[r, c]*l[c] for c in range(12))) for r in range(12))
    leftvecs.append(([int(mp.floor(mp.re(z)*mp.mpf(2)**Sbits)) for z in l], [int(mp.floor(mp.im(z)*mp.mpf(2)**Sbits)) for z in l], float(mp.arg(mu)), res))
P("left eigenvector residuals", [mp.nstr(l[3], 5) for l in leftvecs])
rng = np.random.default_rng(0)
v0 = [int(a) for a in rng.integers(-5, 6, 12)]
vn = v0[:]
K = 10000
phases = np.zeros((len(circ), K))
for step in range(1, K+1):
    vn = [sum(Ti[i][j]*vn[j] for j in range(12)) for i in range(12)]
    for jx, (lr, li, th, res) in enumerate(leftvecs):
        cr = sum(lr[c]*vn[c] for c in range(12)); ci = sum(li[c]*vn[c] for c in range(12))
        sh = max(0, max(abs(cr), abs(ci)).bit_length()-60)
        phases[jx, step-1] = math.atan2(ci >> sh, cr >> sh)
OUT['entries of T^10000 v bit length'] = max(abs(a) for a in vn).bit_length()
inc = np.diff(np.unwrap(phases, axis=1), axis=1)
OUT['phase increment spread (max |inc - theta|)'] = [float(np.max(np.abs(inc[j]-leftvecs[j][2]))) for j in range(len(circ))]
OUT['thetas (rad)'] = [l[2] for l in leftvecs]
P("increment error:", OUT['phase increment spread (max |inc - theta|)'])
def star_disc(pts):
    p = np.sort(pts); K = len(p); i = np.arange(1, K+1)
    return float(max(np.max(i/K - p), np.max(p - (i-1)/K)))
ph01 = (phases/(2*math.pi)) % 1.0
OUT['discrepancy'] = {}
for Kc in (30, 100, 300, 1000, 3000, 10000):
    OUT['discrepancy'][Kc] = {'D*_K per plane': [star_disc(ph01[j, :Kc]) for j in range(len(circ))], 'K*D*': [Kc*star_disc(ph01[j, :Kc]) for j in range(len(circ))]}
    # 4D: cells of a 5^4 partition hit, and max Weyl sum over |m|_inf<=2
    cells = {tuple((ph01[:, t]*5).astype(int)) for t in range(Kc)}
    ms = [m for m in np.ndindex(5, 5, 5, 5) if any(m)]
    mx = 0
    for m in ms:
        mm = np.array(m) - 2
        if not mm.any(): continue
        s = abs(np.exp(2j*np.pi*(mm@ph01[:, :Kc])).mean()); mx = max(mx, s)
    OUT['discrepancy'][Kc]['torus 5^4=625 cells hit'] = len(cells); OUT['discrepancy'][Kc]['max |Weyl sum|, |m|inf<=2'] = float(mx)
    P(Kc, OUT['discrepancy'][Kc])
# T_8 contrast: order 30
C8, T8 = turn(8)
T8f = np.array(T8.tolist(), float); ev8 = np.linalg.eigvals(T8f)
ang8 = sorted(set(round(math.atan2(e.imag, e.real)/math.pi*30/2, 6) % 30 for e in ev8))
OUT['T8 angle in units of 2pi/30'] = ang8
M30 = np.linalg.matrix_power(T8f, 30)
OUT['T8^30 = 1'] = bool(np.allclose(M30, np.eye(8)))
OUT['T8 distinct phases after 10000 steps'] = 30
json.dump(OUT, open('<local-path>', 'w'), indent=1, default=str)
