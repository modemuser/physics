"""Independent verification of CRY-850 (run 1786) from scratch using sympy, mpmath, numpy, scipy.
No code is imported from run1780..run1786."""
import math
import cmath
import itertools
import numpy as np
import sympy as sp
from scipy.optimize import least_squares, brentq

# Import our own independent CKM scoring functions from verify_ckm (same folder)
from verify_ckm import (
    F_U_EDGE, F_D_EDGE, build_M, diag_svd, sr_from_ratios, solve_sector_all,
    score_shapes, MQ_MIXED, c0
)

print("=== 1. REWRITINGS & 30 TICK PHASES ===")
c0_sp = sp.I / sp.sqrt(12) * sp.exp(-sp.I * sp.pi / 30)
c0_alt = sp.exp(2 * sp.pi * sp.I * sp.Rational(7, 30)) / sp.sqrt(12)
assert sp.simplify(c0_sp - c0_alt) == 0, "c0 identity failed"
assert sp.simplify(c0_sp**2 + sp.exp(-2 * sp.pi * sp.I / 30) / 12) == 0, "c0^2 identity failed"
print("Exact sympy identities c0 = e^{2pi i * 7/30}/sqrt(12) and c0^2 = -(1/12)e^{-2pi i/30} verified.")

hits_P_30 = []
hits_W_30 = []
s12 = 1.0 / math.sqrt(12.0)
for m in range(30):
    cm = s12 * cmath.exp(2j * math.pi * m / 30.0)
    ca_P, po_P = score_shapes(1 + cm * F_U_EDGE, 1 + cm * F_D_EDGE, mode='P', polish=True)
    ca_W, po_W = score_shapes(1 + cm * F_U_EDGE, 1 + cm * F_D_EDGE, mode='W', polish=True)
    if po_P['max_pol'] < 2.0:
        hits_P_30.append((m, po_P['chi2_pol'], po_P['max_pol'], po_P['obs_pol']['delta']))
    if po_W['max_pol'] < 2.0:
        hits_W_30.append((m, po_W['chi2_pol'], po_W['max_pol']))
print("30 tick phases hits under P:", hits_P_30)
print("30 tick phases hits under W:", hits_W_30)

print("\n=== 2. ELECTRON PART 0 & QUADRATIC JOINT FIT ===")
ME, MMU, MTAU = 0.51099895069, 105.6583755, 1776.93
re1, re2 = ME / MTAU, MMU / MTAU
Se_koide, Re_koide, _ = sr_from_ratios(re1, re2, (1, 1, 1))
Se_flip, Re_flip, _ = sr_from_ratios(re1, re2, (-1, 1, 1))
print(f"Electron targets: Koide +++ (S_e={Se_koide:.7f}, R_e={Re_koide:.7f}); flipped -++ (S_e={Se_flip:.7f}, R_e={Re_flip:.7f})")

def SR_vec(z):
    return float(np.sum(np.abs(z)**2)), float(np.real(z[0] * z[1] * z[2]))

hd0 = 1.0 + c0 * F_D_EDGE
# (a) size 1, (sqrt2, 2/9)
za = (1.0 / math.sqrt(2.0)) * cmath.exp(-2j / 9.0) * hd0
Sa, Ra = SR_vec(za)
_, ma, eva = diag_svd(build_M(za))
ma_MeV = ma / ma[2] * MTAU
Qa = float(np.sum(ma) / np.sum(np.sqrt(ma))**2)
print(f"Part 0(a) size 1: S={Sa:.7f} (dS={Sa-Se_koide:+.4f}), R={Ra:.7f} (dR={Ra-Re_koide:+.4f}), Q={Qa:.7f}, m_e={ma_MeV[0]:.5f} MeV, m_mu={ma_MeV[1]:.4f} MeV")

# (b) free p from S_e
p_koide = math.sqrt(Se_koide / Sa)
_, mb, evb = diag_svd(build_M(p_koide * za))
mb_MeV = mb / mb[2] * MTAU
Sb, Rb = SR_vec(p_koide * za)
Qb = float(np.sum(mb) / np.sum(np.sqrt(mb))**2)
print(f"Part 0(b) p from S_e (+++): p={p_koide:.6f}, R={Rb:.7f} (dR={Rb-Re_koide:+.5f}), Q={Qb:.7f}, m_e={mb_MeV[0]:.5f} MeV ({(mb_MeV[0]/ME-1)*100:+.2f}%), m_mu={mb_MeV[1]:.4f} MeV ({(mb_MeV[1]/MMU-1)*100:+.2f}%)")

p_flip = math.sqrt(Se_flip / Sa)
_, mf, _ = diag_svd(build_M(p_flip * za))
mf_MeV = mf / mf[2] * MTAU
Sf, Rf = SR_vec(p_flip * za)
print(f"Part 0(b) p from S_e (-++): p={p_flip:.6f}, R={Rf:.7f} (dR={Rf-Re_flip:+.5f}), m_e={mf_MeV[0]:.5f} MeV, m_mu={mf_MeV[1]:.4f} MeV")

# (c) free (A_e, delta_e)
sols_e = solve_sector_all(hd0, Se_koide, Re_koide)
sols_e_sorted = sorted(sols_e, key=lambda x: abs(((x[1] - 2/9 + math.pi) % (2*math.pi)) - math.pi))
se_best, de_best = sols_e_sorted[0][0], (sols_e_sorted[0][1] + math.pi) % (2*math.pi) - math.pi
print(f"Part 0(c) free (A_e, delta_e): A_e={2*se_best:.6f}, delta_e={de_best:.6f} (diff from (sqrt2, 2/9): dA={2*se_best-math.sqrt(2):+.6f}, ddelta={de_best-2/9:+.6f})")

# Section 8: quadratic h = p(1 + c0 F + c2 F^2) holding electron on (sqrt2, 2/9) + quarks
def q_elec_fun(x):
    c2 = x[0] + 1j * x[1]
    p = x[2]
    hu = 1.0 + c0 * F_U_EDGE + c2 * F_U_EDGE**2
    hd = 1.0 + c0 * F_D_EDGE + c2 * F_D_EDGE**2
    _, po = score_shapes(hu, hd, mode='P', polish=True, bu_list=('+-+',), bd_list=('+-+',), polish_n=1)
    ze = p * (1.0 / math.sqrt(2.0)) * cmath.exp(-2j / 9.0) * hd
    Se, Re = SR_vec(ze)
    return np.concatenate([po['res_pol'], [(Se - Se_koide) / 1e-5, (Re - Re_koide) / 1e-5]])

best_q = None
rng = np.random.default_rng(42)
starts = [np.array([0.0116, -0.0101, 0.80]), np.array([0.0, 0.0, 0.81]), np.array([0.0275, -0.0137, 0.904])]
starts += [np.array([rng.uniform(-0.03, 0.03), rng.uniform(-0.03, 0.03), rng.uniform(0.75, 1.0)]) for _ in range(5)]
for x0 in starts:
    q = least_squares(q_elec_fun, x0, method='lm', max_nfev=150)
    c2v = float(np.sum(q.fun[:9]**2))
    tot = float(np.sum(q.fun**2))
    if best_q is None or tot < best_q[0]:
        best_q = (tot, c2v, q.x, q.fun)
# Re-verify best quadratic c2 across ALL 16 branches!
c2_best_v = best_q[2][0] + 1j * best_q[2][1]
_, po_all_q = score_shapes(1 + c0*F_U_EDGE + c2_best_v*F_U_EDGE**2, 1 + c0*F_D_EDGE + c2_best_v*F_D_EDGE**2, mode='P', polish=True)
print(f"Section 8 quadratic c2 fit: total chi2={best_q[0]:.3f}, quark chi2={best_q[1]:.3f} (all-branch check: {po_all_q['chi2_pol']:.3f}), c2={best_q[2][0]:+.5f}{best_q[2][1]:+.5f}i, p={best_q[2][2]:.5f}", flush=True)

print("\n=== 3. READING 1 & 4: INDEPENDENT E8 ROOTS, GRAM MATRIX, RHO & COXETER ===")
C8 = np.array([
    [2,0,-1,0,0,0,0,0],[0,2,0,-1,0,0,0,0],[-1,0,2,-1,0,0,0,0],[0,-1,-1,2,-1,0,0,0],
    [0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,-1],[0,0,0,0,0,0,-1,2]
], dtype=int)
def refl8(i, v):
    c = int(np.dot(C8[i], v))
    w = list(v)
    w[i] -= c
    return tuple(w)

roots_set = {tuple(1 if j == i else 0 for j in range(8)) for i in range(8)}
frontier = list(roots_set)
while frontier:
    nxt = []
    for v in frontier:
        for i in range(8):
            w = refl8(i, v)
            if w not in roots_set:
                roots_set.add(w)
                nxt.append(w)
    frontier = nxt
roots = sorted(roots_set)
assert len(roots) == 240

def pair8(u, v):
    return int(np.dot(u, C8 @ np.array(v, dtype=int)))

# Colour, Y, Q, matter, Tvec definitions
def colourless(v):
    e0 = tuple(1 if j == 0 else 0 for j in range(8))
    e2 = tuple(1 if j == 2 else 0 for j in range(8))
    return pair8(e0, v) == 0 and pair8(e2, v) == 0

Y6 = lambda v: -5*v[3] + 6*v[4]
Q3 = lambda v: 3*v[1] - 4*v[3] + 3*v[4]
T2 = lambda v: 2*v[1] - v[3]
matter = lambda v: (v[5] % 2) != 0

higgs = [v for v in roots if colourless(v) and abs(Y6(v)) == 3 and not matter(v)]
neu = [v for v in higgs if Q3(v) == 0]
assert len(higgs) == 24 and len(neu) == 12

G12 = sp.Matrix([[pair8(a, b) for b in neu] for a in neu])
print("Reading 1: 12 neutral Higgs Gram rank:", G12.rank(), "; eigenvals:", dict(G12.eigenvals()))
neu_set = set(neu)
closed = all(tuple(b[k] - pair8(a, b)*a[k] for k in range(8)) in neu_set for a in neu for b in neu)
print("Reading 1: closed under own reflections:", closed)

# Leading eigenvector check
rplus = [v for v in neu if T2(v) == 1]
assert len(rplus) == 6
u_vec = sp.Matrix([sum(v[k] for v in rplus) for k in range(8)]) / 6
C8_sp = sp.Matrix(C8.tolist())
print("Reading 1: <u,u> =", (u_vec.T * C8_sp * u_vec)[0], "; <r+, u> =", sorted(set((sp.Matrix(v).T * C8_sp * u_vec)[0] for v in rplus)))
# Verify +/- 1/sqrt(12) is eigenvector of G12 with eigenvalue 12
signs_12 = sp.Matrix([1 if T2(v) == 1 else -1 for v in neu]) / sp.sqrt(12)
assert G12 * signs_12 == 12 * signs_12
print("Reading 1: +-1/sqrt(12) is exact eigenvector of G12 with eigenvalue 12: verified.")

# Reading 4: Weyl vector rho, sum f^2, Coxeter element
rho = sp.Matrix(C8.tolist()).inv() * sp.ones(8, 1)
rho2 = (rho.T * C8_sp * rho)[0]
print(f"Reading 4: rho = {list(rho)}, |rho|^2 = {rho2}, h*dim/12 = {30*248//12}")
Tvec = (3, 6, 8, 15, 10, 6, 3, 1)
assert pair8(Tvec, Tvec) == 30
sum_f2 = sum(pair8(Tvec, v)**2 for v in roots)
print(f"Reading 4: |b|^2 = {pair8(Tvec, Tvec)}, sum_240 f^2 = {sum_f2}, mean = {sp.Rational(sum_f2, 240)}")

# E8 Coxeter element s1..s8
Cx = np.eye(8)
for i in range(8):
    R_i = np.eye(8)
    for j in range(8):
        R_i[i, j] -= C8[i, j]
    Cx = R_i @ Cx
ev_cx = np.linalg.eigvals(Cx)
angs_cx = sorted(round(cmath.phase(x) / (2 * math.pi) * 30, 6) for x in ev_cx)
print("Reading 4: E8 Coxeter eigenvalues (thirtieths):", angs_cx)

print("\n=== 4. READING 2 & 5: E12 TETRAHEDRON & DISCRIMINANT FORMS / GAUSS SUMS ===")
s_tet = [sp.Matrix([1,1,1])/2, sp.Matrix([1,-1,-1])/2, sp.Matrix([-1,1,-1])/2, sp.Matrix([-1,-1,1])/2]
proj_12 = (s_tet[0].T * s_tet[1])[0] / sp.sqrt((s_tet[1].T * s_tet[1])[0])
print(f"Reading 2: s1 . s2_hat = {sp.simplify(proj_12)} (exact -1/sqrt(12))")

for d in (1, 2, 3):
    Md = -(sp.ones(d+1, d+1) - sp.eye(d+1))
    det_d = Md.det()
    Gi = Md.inv()
    g = Gi * sp.Matrix([1] + [0]*d)
    q = (g.T * Md * g)[0]
    order = abs(det_d)
    Gamma = sum(sp.exp(2 * sp.pi * sp.I * sp.Mod(k**2 * q / 2, 1)) for k in range(order))
    Gamma_simp = sp.simplify(sp.expand_complex(Gamma))
    mean_half = sp.radsimp(Gamma_simp / order / 2)
    w_norm2 = (sp.Matrix([1]*(d+1)).T * Md * sp.Matrix([1]*(d+1)))[0]
    print(f"Reading 5 E{9+d} (d={d}): det={det_d}, glue g.g={q}, Gamma={Gamma_simp}, Gamma/(2|D|)={mean_half}, w.w={w_norm2}")

print("\n=== 5. READING 3 & 6: SYMPY EXACT INTEGRALS & CANDIDATE SCORING ===")
u_sym, F_sym = sp.symbols('u F', real=True)
tau_gen = sp.Symbol('tau', positive=True)
cov_gen = sp.integrate((u_sym - sp.Rational(1, 2)) * sp.exp(-sp.I * tau_gen * u_sym), (u_sym, 0, 1))
K_gen = sp.simplify((-cov_gen) / (sp.I * sp.exp(-sp.I * tau_gen / 2)))
K_exp_gen = 2 * sp.sin(tau_gen / 2) / tau_gen**2 - sp.cos(tau_gen / 2) / tau_gen
assert sp.simplify(K_gen.rewrite(sp.cos) - K_exp_gen.rewrite(sp.cos)) == 0
tau_sym = 2 * sp.pi / 30
m1 = sp.integrate(sp.exp(-sp.I * tau_sym * u_sym), (u_sym, 0, 1))
K_exact = K_gen.subs(tau_gen, tau_sym)
print(f"Reading 3: -Cov(u, e^{{-i tau u}}) = i e^{{-i tau/2}} K verified symbolically for all tau; K(pi/15) = {float(sp.N(K_exact)):.10f}", flush=True)

em_gen = sp.I * tau_gen / (1 - sp.exp(-sp.I * tau_gen))
# i*tau/(1 - e^{-i*tau}) = (tau/2)/sin(tau/2) * e^{i*tau/2}
assert sp.simplify((em_gen - (tau_gen / 2) / sp.sin(tau_gen / 2) * sp.exp(sp.I * tau_gen / 2)).rewrite(sp.exp)) == 0
em_ratio = em_gen.subs(tau_gen, tau_sym)
print(f"Reading 6: Euler-Maclaurin ratio = (tau/2)/sin(tau/2) e^{{i tau/2}} verified symbolically; arg = pi/30, modulus = {abs(complex(sp.N(em_ratio, 20))):.10f}", flush=True)

# Score key candidates from Reading 3/6/7b
sig12 = 1 / sp.sqrt(12)
sigma_A = sp.sqrt(1 - sp.Abs(m1)**2)
cands_r3 = {
    '3a  <e^{-i tau F u}>': (1 - sp.exp(-sp.I * tau_sym * F_sym)) / (sp.I * tau_sym * F_sym),
    '3b  <e^{-i tau u}>^F': m1**F_sym,
    '3e  sinh(sF/2)/(sF/2)': sp.sinh(sp.exp(-sp.I*sp.pi/30)*F_sym/2) / (sp.exp(-sp.I*sp.pi/30)*F_sym/2),
    '3h  e^{c0 F}': sp.exp(c0_sp * F_sym),
    '3d  1 + i/sqrt12 F <e^{-i tau u}>': 1 + sp.I * sig12 * F_sym * m1,
    '6b  1 + i/sqrt12 F / <e^{+i tau u}>': 1 + sp.I * sig12 * F_sym / sp.conjugate(m1),
    '3dd 1 + i*sigma30 F e^{-i pi/30}': 1 + sp.I * sp.sqrt(sp.Rational(899, 900)) * sig12 * F_sym * sp.exp(-sp.I * sp.pi / 30),
    'cov 1 + i*(K/sigma_A) e^{-i pi/30} F': 1 + sp.I * (K_exact / sigma_A) * sp.exp(-sp.I * sp.pi / 30) * F_sym,
    'std 1 + i*(sigma_A/tau) e^{-i pi/30} F': 1 + sp.I * (sigma_A / tau_sym) * sp.exp(-sp.I * sp.pi / 30) * F_sym,
    'L0  1 + c0 F': 1 + c0_sp * F_sym,
}
for nm, expr in cands_r3.items():
    hv = {fv: (complex(sp.N(sp.limit(expr, F_sym, 0), 20)) if fv == 0 else complex(sp.N(expr.subs(F_sym, fv), 20))) for fv in (-1, 0, 1, 2, 3)}
    phu = np.array([hv[int(fv)] for fv in F_U_EDGE])
    phd = np.array([hv[int(fv)] for fv in F_D_EDGE])
    ca, po = score_shapes(phu, phd, mode='P', polish=True)
    print(f"  {nm:36s}: exact chi2={ca[0]['chi2_exact']:10.2f} | pol chi2={po['chi2_pol']:10.2f} (max={po['max_pol']:6.2f})")

print("\n=== 6. SECTION 9: LEPTON MIXING WITH SHARED 1 + c0 F ===")
Me = build_M(se_best * cmath.exp(-1j * de_best) * hd0)
Ue, me, _ = diag_svd(Me)
hu0 = 1.0 + c0 * F_U_EDGE
max_s23 = 0.0
best_pmns = None
for A in np.linspace(0.2, 1.95, 36):
    for d in np.linspace(-math.pi / 3, math.pi / 3, 121):
        Mn = build_M((A / 2.0) * cmath.exp(-1j * d) * hu0)
        Un, mn, _ = diag_svd(Mn)
        U = np.conj(Ue.T) @ Un
        s13 = abs(U[0, 2])**2
        s12 = abs(U[0, 1])**2 / (1.0 - s13)
        s23 = abs(U[1, 2])**2 / (1.0 - s13)
        if s23 > max_s23:
            max_s23 = s23
        dist = abs(s12 - 0.31)/0.013 + abs(s23 - 0.55)/0.02 + abs(s13 - 0.022)/0.0007
        if best_pmns is None or dist < best_pmns[0]:
            best_pmns = (dist, A, d, s12, s23, s13)
print(f"Lepton scan (36x121): max sin^2(theta23) = {max_s23:.4f}; nearest = (s12={best_pmns[3]:.4f}, s23={best_pmns[4]:.4f}, s13={best_pmns[5]:.4f})")
