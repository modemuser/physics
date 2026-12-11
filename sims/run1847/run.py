"""Run 1847: the tick-walk of run 1844 read tick by tick (ring Fourier side) versus once a day.
exact = sympy / integers; digits = double precision with residuals."""
import sys, json, collections
sys.path.insert(0, '<local-path>')
from lib_batch9 import *
import numpy as np, sympy as sp
from scipy.optimize import curve_fit, minimize
np.set_printoptions(linewidth=200, precision=6, suppress=True)
RES = {}; OUT = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); OUT.append(s)

# ---------- setup (copied from run 1844)
B = BASIS_MAT12; Bt = B.T.astype(float); Bti = np.linalg.inv(Bt)
def split(M): return np.rint(Bti @ M @ Bt).astype(np.int64)
C8o = word12(OUT_ORDER_8)
th12 = np.zeros(12, dtype=np.int64); th12[:8] = THETA8
def beta(j): return -LINKS_INT[j] - th12
Tm = [split(refl12_root(beta(j)) @ C8o) for j in range(4)]
gv = Tm[0][8, :8].copy()
GAIN = np.array([int(gv @ np.array(r)) for r in ROOTS])
RI = ROOT_INDEX
Widx = [RI[tuple(int(x) for x in (W_MAT @ np.array(r)))] for r in ROOTS]
Fv = np.array([int(np.array(r) @ C8 @ B_A) for r in ROOTS])
seen = set(); rings = []
for i in range(240):
    if i in seen: continue
    o = [i]
    while Widx[o[-1]] != i: o.append(Widx[o[-1]])
    seen |= set(o); rings.append(o)
kindA = lambda i: RA['labels'][i]['kind']
Cn = 0.5 * np.ones((4, 4)) - np.eye(4)
sv = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]) / 2.0
def thetas(q, kappa=0.0): return kappa + np.asarray(q, float) @ sv.T      # q (..,3) -> theta (..,4)
def ring_gains(o): return np.array([GAIN[i] for i in o], float)
dirs = {"x": [1, 0, 0], "y": [0, 1, 0], "z": [0, 0, 1], "xy": [1, 1, 0], "xyz": [1, 1, 1]}
dirs = {k: np.array(v, float) / np.linalg.norm(v) for k, v in dirs.items()}
def AB_day(g30): return g30[1::2].sum(), g30[0::2].sum()          # run 1844 convention

def Pbatch(g, th):
    """th (N,4) -> period operator P (N,4,4) = S_{L-1}C ... S_0 C"""
    N = th.shape[0]; P = np.broadcast_to(np.eye(4, dtype=complex), (N, 4, 4)).copy()
    for ga in g:
        P = np.exp(1j * ga * th)[:, :, None] * (Cn @ P)
    return P
def Ufull(g, th):
    L = len(g); U = np.zeros((4 * L, 4 * L), dtype=complex)
    for a in range(L):
        b = (a + 1) % L
        U[4 * b:4 * b + 4, 4 * a:4 * a + 4] = np.diag(np.exp(1j * g[a] * th)) @ Cn
    return U
def mset_dist(a, b):
    a = list(a); worst = 0.0
    for x in b:
        k = int(np.argmin(np.abs(np.array(a) - x))); worst = max(worst, abs(a[k] - x)); a.pop(k)
    return worst
def wrap(x): return (x + np.pi) % (2 * np.pi) - np.pi
def H1(A, Bc, th): Th = np.diag(th); return A * Th + Bc * Cn @ Th @ Cn

rows = []
for ri, o in enumerate(rings):
    g = ring_gains(o); L = len(o)
    g30 = np.array([g[t % L] for t in range(30)])
    A, Bc = AB_day(g30)
    rows.append(dict(ring=ri, L=L, f=int(Fv[o[0]]), A=float(A), B=float(Bc), g=g, kinds=sorted(set(kindA(i) for i in o))))
say("23 rings:", [(r['ring'], r['L'], r['f']) for r in rows])
rng = np.random.RandomState(11)

# ================= 1a. exact structure: U(0), U^L = blocks of P, relation to the day
say("\n== 1a/6. U(0) eigenphases; eig(U)^L = eig(P); D = P^(30/L) = U^30 block; the lost integer m")
for r in rows:
    g, L = r['g'], r['L']
    U0 = Ufull(g, np.zeros(4)); ph0 = np.sort(wrap(np.angle(np.linalg.eigvals(U0))))
    exp0 = np.sort(wrap(np.array([2 * np.pi * m / L + s for m in range(L) for s in (0, np.pi, np.pi, np.pi)])))
    r['U0_err'] = float(np.max(np.abs(np.angle(np.exp(1j * (ph0 - exp0))))))
    # relation at random q
    errs = []; errD = []
    for _ in range(5):
        th = rng.uniform(-3, 3, 4)
        U = Ufull(g, th); eu = np.linalg.eigvals(U)
        P = Pbatch(g, th[None])[0]; ep = np.linalg.eigvals(P)
        # each eig(P) has L L-th roots among eig(U): check eu**L matches ep (multiset)
        errs.append(mset_dist(eu ** L, np.repeat(ep, L)))
        # day: 30 x phases of U (mod 2pi) = phases of block of U^30
        U30 = np.linalg.matrix_power(U, 30); D0 = U30[:4, :4]
        pd = np.sort(np.angle(np.linalg.eigvals(D0))); pu = np.sort(np.angle(np.exp(1j * 30 * np.angle(eu))))
        # D0 has 4 eigenvalues; each appears L times in eig(U)^30
        pu4 = np.sort(np.angle(np.exp(1j * 30 * np.angle(eu))))[::L] if False else None
        full = np.sort(np.angle(np.linalg.eigvals(U30)))
        errD.append(mset_dist(np.linalg.eigvals(U30), np.repeat(np.linalg.eigvals(D0), L)))
    r['root_err'] = float(max(errs)); r['day_err'] = float(max(errD))
say("U(0) phases = 2 pi m/L + {0,pi,pi,pi}: max err", max(r['U0_err'] for r in rows), "; eig(U)^L = eig(P) (x L): max err", max(r['root_err'] for r in rows),
    "; eig(U^30) = eig(D) each x L: max err", max(r['day_err'] for r in rows), "(digits)")
RES['relation_errs'] = dict(U0=max(r['U0_err'] for r in rows), root=max(r['root_err'] for r in rows), day=max(r['day_err'] for r in rows))

# ================= 1b. slopes and curvatures per tick at small q
say("\n== 1b. slopes (first order, per tick) and curvatures of the bands (m,s) = (phi_s(P) + 2 pi m)/L")
def clusters(Pm):
    """eigenphases of P (N,4,4) split in cluster near 0 and near pi; returns sorted phases relative to cluster centre, centres"""
    ph = np.angle(np.linalg.eigvals(Pm))
    return ph
def branch_vals(g, lam, d):
    th = thetas(lam * d)[None]
    ph = np.angle(np.linalg.eigvals(Pbatch(g, th)[0]))
    c0 = np.abs(ph) < np.pi / 2
    v0 = np.sort(ph[c0]); v1 = np.sort(wrap(ph[~c0] - np.pi))
    return v0, v1
h = 1e-3
for r in rows:
    g, L = r['g'], r['L']
    sl = {}; cur = {}
    for dn, d in dirs.items():
        v0, v1 = branch_vals(g, h, d); w0, w1 = branch_vals(g, 2 * h, d)
        s0 = v0 / h / L; s1 = v1 / h / L
        c0 = (w0 - 2 * v0) / (2 * h * h) / L; c1 = (w1 - 2 * v1) / (2 * h * h) / L
        sl[dn] = (list(np.round(s0, 5)), list(np.round(s1, 5))); cur[dn] = (list(np.round(c0, 4)), list(np.round(c1, 4)))
    # day first order check
    d = dirs['x']; ev = np.sort(np.linalg.eigvalsh(H1(r['A'], r['B'], thetas(d)))) / 30
    got = np.sort(np.array(sl['x'][0] + sl['x'][1]))
    r['slope_check'] = float(np.max(np.abs(ev - got)))
    r['slopes'] = sl; r['curv'] = cur
    # largest speed per direction and anisotropy
    sp_ = {dn: max(abs(np.array(sl[dn][0] + sl[dn][1]))) for dn in dirs}
    r['vmax'] = sp_
    r['aniso_d_over_x'] = sp_['xyz'] / sp_['x'] if sp_['x'] > 1e-9 else None
    # curvature of zero-slope branches along x
    zs = []
    for dn in ('x', 'xyz'):
        allv = sl[dn][0] + sl[dn][1]; allc = cur[dn][0] + cur[dn][1]
        zs.append([(round(c, 4)) for v, c in zip(allv, allc) if abs(v) < 1e-3])
    r['zero_slope_curv'] = zs
say(f"{'ring':>4} {'L':>2} {'f':>3} {'A':>4} {'B':>4} vmax(x,y,z,xy,xyz)/tick   slope check  zero-slope curvature (x | xyz)")
fl = lambda v: [float(round(float(x), 4)) for x in v]
for r in rows:
    say(f"{r['ring']:>4} {r['L']:>2} {r['f']:>3} {r['A']:>4.0f} {r['B']:>4.0f} {[round(float(r['vmax'][k]),4) for k in dirs]}  {r['slope_check']:.1e}  {[fl(z) for z in r['zero_slope_curv']]}")
say("slopes per tick equal eig(H1)/30 (same for every m): max deviation", max(r['slope_check'] for r in rows), "(digits, h=1e-3)")
RES['slopes'] = {r['ring']: dict(vmax=r['vmax'], zero_slope_curv=r['zero_slope_curv'], slopes_x=r['slopes']['x'], curv_x=r['curv']['x']) for r in rows}

# ================= rest frequencies
say("\n== rest frequencies per tick (q = 0): omega_0/2pi in units of 1/(2L) ... listed as fractions of 2 pi")
from fractions import Fraction
for r in rows:
    L = r['L']
    fr = sorted(set(Fraction(2 * m, 2 * L) % 1 for m in range(L)) | set((Fraction(2 * m, 2 * L) + Fraction(1, 2)) % 1 for m in range(L)))
    r['rest'] = [str(x) for x in fr]
say("e.g. L=2:", rows[22]['rest'], "; L=3:", [r['rest'] for r in rows if r['L'] == 3][:1], "; L=30:", [len(r['rest']) for r in rows if r['L'] == 30][:1], "distinct values")
RES['rest'] = {r['ring']: r['rest'] for r in rows}

# ================= 3. flat bands
say("\n== 3. flat bands: eigenvalues of U(q) that do not move with q (q1, q2 random)")
for r in rows:
    g, L = r['g'], r['L']
    th1 = rng.uniform(-3, 3, 4); th2 = rng.uniform(-3, 3, 4)
    e1 = np.linalg.eigvals(Ufull(g, th1)); e2 = np.linalg.eigvals(Ufull(g, th2))
    flat = [e for e in e1 if np.min(np.abs(e2 - e)) < 1e-8]
    r['n_flat'] = len(flat)
    r['flat_freq_in_2pi_over_30'] = sorted(set(round(float(np.angle(e)) / (2 * np.pi / 30) % 30, 6) for e in flat))
    U30 = np.linalg.matrix_power(Ufull(g, th1), 30)
    r['U30_is_1'] = bool(np.allclose(U30, np.eye(4 * L), atol=1e-9))
    r['flat_freqs'] = sorted(set(round(float(np.angle(e)) / (2 * np.pi), 6) for e in flat))
for r in rows:
    say(f"ring {r['ring']:>2} L={r['L']:>2} f={r['f']:>3} flat bands {r['n_flat']:>2}/{4*r['L']}  U^30=1: {r['U30_is_1']}  flat omega/2pi * 30 mod 30: {r['flat_freq_in_2pi_over_30']}")
f0odd = [r for r in rows if r['f'] == 0 and r['L'] % 2 == 1]
say("f = 0 odd rings (the 26 roots):", [(r['ring'], r['L']) for r in f0odd], "all bands flat:", all(r['n_flat'] == 4 * r['L'] for r in f0odd),
    "; frequencies (omega/2pi):", sorted(set(x for r in f0odd for x in r['flat_freqs'])))
RES['flat'] = {r['ring']: dict(n_flat=r['n_flat'], U30_is_1=r['U30_is_1'], freqs=r['flat_freqs']) for r in rows}

exec(open('<local-path>').read())
json.dump(RES, open('<local-path>', 'w'), default=lambda o: o.tolist() if hasattr(o, 'tolist') else str(o), indent=1)
open('<local-path>', 'w').write("\n".join(OUT))
