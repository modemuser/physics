"""run1680: the coordinator's candidate for Koide's circulant, joint by joint.
Run: cd <local-path>; .venv/bin/python sims/run1680/run.py  -> sims/run1680/results.json
Exploration; leads. Measured masses are a GUIDE only."""
import json, itertools, random
import numpy as np, sympy as sp
from sympy import I, sqrt, exp, pi, Rational as R, simplify, Matrix, eye, symbols, cos, sin

RES = {}
d = symbols('d', real=True)
lam = symbols('lam')
P = Matrix([[0, 0, 1], [1, 0, 0], [0, 1, 0]])   # P e_n = e_{n+1}
Pi = P.inv()
assert P**3 == eye(3)
def Z(M): return M.applyfunc(lambda x: sp.simplify(sp.expand(x)))
def is0(M): return Z(M) == sp.zeros(*M.shape)

# ---------- Task 2: the event of two on the two steps
X = exp(I*d)*P; Y = exp(-I*d)*Pi
Ep = (X + Y)/sqrt(2); Em = (X - Y)/sqrt(2)
RES['XY_is_1 (X unitary, Y = X^dagger)'] = bool(is0(X*Y - eye(3)) and is0(X.H - Y))
RES['Ep_hermitian'] = bool(is0(Ep - Ep.H)); RES['Em_antihermitian'] = bool(is0(Em + Em.H))
RES['Pythagoras: Ep*Ep^H + Em*Em^H = 2*1'] = bool(is0(Ep*Ep.H + Em*Em.H - 2*eye(3)))
RES['Ep^2 - Em^2 = 2*1'] = bool(is0(Ep**2 - Em**2 - 2*eye(3)))
RES['XX^H + YY^H = 2*1 (the kept thing)'] = bool(is0(X*X.H + Y*Y.H - 2*eye(3)))
# quarter-turn relation
Epq = Ep.subs(d, d + pi/2)
RES['Ep(d+pi/2) = i*Em(d)'] = bool(is0(Epq - I*Em))
# characteristic polynomial of Ep vs expected (lam^3 - 3/2 lam - cos(3d)/sqrt2)
cp = sp.expand(Ep.charpoly(lam).as_expr())
exp_cp = lam**3 - R(3, 2)*lam - cos(3*d)/sqrt(2)
RES['charpoly(Ep) - expected = 0'] = bool(sp.simplify(sp.expand_trig(cp - exp_cp)) == 0)
# eigenvalues numerically at several d
def eigM(dv, a=1.0, r=1/np.sqrt(2)):
    Pn = np.array([[0,0,1],[1,0,0],[0,1,0]], complex)
    Mn = a*np.eye(3) + r*(np.exp(1j*dv)*Pn + np.exp(-1j*dv)*Pn.T)
    return np.sort(np.linalg.eigvalsh(Mn))
chk = []
for dv in [0.0, 0.2222222, 0.9, -0.4]:
    ev = eigM(dv); br = np.sort([1+np.sqrt(2)*np.cos(dv+2*np.pi*n/3) for n in range(3)])
    chk.append(float(np.max(abs(ev - br))))
RES['M=1+Ep eigenvalues vs 1+sqrt2 cos(d+2pi n/3): max err'] = max(chk)
# E8 skew coupling: Y8 = c (P - P^-1) ; Em(0) = (P - P^-1)/sqrt2
RES['Em(0) = (P-P^-1)/sqrt2 = Y8/(c sqrt2) (same operator up to scale)'] = bool(is0(Em.subs(d, 0) - (P - Pi)/sqrt(2)))
RES['iY8 hermitian circulant at delta=pi/2: i(P-P^-1) = e^{i pi/2}P + e^{-i pi/2}P^-1'] = bool(is0(I*(P - Pi) - (exp(I*pi/2)*P + exp(-I*pi/2)*Pi)))

# R2: event of two on a pair of COPIES, summed over the triangle
def Hpair(i, j, dd):
    """event of two on wires i (first) and j (second): sum output on i, difference output on j; phases e^{+-i dd} on the cross terms (j<-i forward)."""
    H = eye(3)
    for a in (i, j):
        H[a, a] = 0
    H[i, i] = 1/sqrt(2); H[j, j] = -1/sqrt(2)
    H[j, i] = exp(I*dd)/sqrt(2); H[i, j] = exp(-I*dd)/sqrt(2)
    return H
# H must be a Hermitian involution, identity on the third wire
H01 = Hpair(0, 1, d)
RES['H (pair event with phase) Hermitian'] = bool(is0(H01 - H01.H))
RES['H^2 = 1 (done twice gives back what went in)'] = bool(is0(H01*H01 - eye(3)))
S = Hpair(0, 1, d) + Hpair(1, 2, d) + Hpair(2, 0, d)
Mexact = eye(3) + (exp(I*d)*P + exp(-I*d)*Pi)/sqrt(2)
RES['SUM over the three pair events (1,2),(2,3),(3,1), cyclic orientation = M exactly'] = bool(is0(S - Mexact))
# reversed orientation (-1 on the first wire) also cancels on the diagonal
def Hrev(i, j, dd):
    H = Hpair(i, j, dd); H[i, i] = -1/sqrt(2); H[j, j] = 1/sqrt(2); return H
Srev = Hrev(0, 1, d) + Hrev(1, 2, d) + Hrev(2, 0, d)
RES['reversed consistent orientation also = M'] = bool(is0(Srev - Mexact))
Smix = Hpair(0, 1, d) + Hpair(1, 2, d) + Hrev(2, 0, d)
RES['mixed orientation diagonal'] = str(sp.simplify(Smix.diagonal()))
# Bloch axis: H_d = (cos d sx + sin d sy + sz)/sqrt2 on the pair block
sx = Matrix([[0, 1], [1, 0]]); sy = Matrix([[0, -I], [I, 0]]); sz = Matrix([[1, 0], [0, -1]])
Hb = Matrix([[1/sqrt(2), exp(-I*d)/sqrt(2)], [exp(I*d)/sqrt(2), -1/sqrt(2)]])
# H[1,0]=e^{id}/sqrt2 : cos d sx + sin d sy has entry (1,0) = cos d + i sin d
RES['pair event = (cos d sx + sin d sy + sz)/sqrt2 (axis tilted 45 degrees from z, azimuth = d)'] = bool(is0(Hb - (cos(d)*sx + sin(d)*sy + sz)/sqrt(2)))
# E8's skew hop alone is the sigma_y part: pure sy event [[0,-i],[i,0]] squares to 1, but share (0,1); and the real rotation [[0,1],[-1,0]]^2 = -1
Rot = Matrix([[0, 1], [-1, 0]])
RES['E8 skew pair hop = rotation [[0,1],[-1,0]]: square = -1 (not an event of two: shares 0 and 1)'] = bool(Rot*Rot == -eye(2))
# gauge test: random phases on the three links: spectrum depends on the sum only
rng = random.Random(5)
gerr = 0
Pn = np.array([[0,0,1],[1,0,0],[0,1,0]], complex)
for _ in range(5):
    ph = [rng.uniform(-3, 3) for _ in range(3)]
    Mg = np.eye(3, dtype=complex)
    for n in range(3):
        a, b = n, (n+1) % 3
        Mg[b, a] += np.exp(1j*ph[n])/np.sqrt(2); Mg[a, b] += np.exp(-1j*ph[n])/np.sqrt(2)
    ev = np.sort(np.linalg.eigvalsh(Mg)); ev2 = eigM(sum(ph)/3)
    gerr = max(gerr, float(np.max(abs(ev - ev2))))
RES['gauge: link phases phi_n: spectrum = M(delta = sum phi /3): max err'] = gerr
# modes: M(0) = (1+sqrt2) P_t + (1-1/sqrt2) P_s
Pt = sp.ones(3, 3)/3; Ps = eye(3) - Pt
M0 = Mexact.subs(d, 0)
RES['M(d=0) = (1+sqrt2) P_t + (1-1/sqrt2) P_s'] = bool(is0(M0 - ((1 + sqrt(2))*Pt + (1 - 1/sqrt(2))*Ps)))
# S_theta commutes with all permutations of three copies; P does not
Sth = lambda th: exp(-I*th)*Pt - exp(I*th)*Ps
swap = Matrix([[0, 1, 0], [1, 0, 0], [0, 0, 1]])
RES['S_theta commutes with transposition (12)'] = bool(is0(Sth(d)*swap - swap*Sth(d)))
RES['P commutes with transposition (12)'] = bool(is0(P*swap - swap*P))
RES['M(delta) commutes with (12) only at delta = 0 or pi/2 mod...: [M,(12)] at delta=0'] = bool(is0((Mexact*swap - swap*Mexact).subs(d, 0)))
RES['[M,(12)] at delta = 2/9 is zero?'] = bool(is0((Mexact*swap - swap*Mexact).subs(d, R(2, 9))))

# Task 2b: circulants reachable from E8's skew hop Y = P - P^-1 and its powers
Y8 = P - Pi
RES['Y^2 = P + P^-1 - 2'] = bool(is0(Y8**2 - (P + Pi - 2*eye(3))))
RES['Y^3 = -3 Y (so {1,Y,Y^2} spans all circulants)'] = bool(is0(Y8**3 + 3*Y8))
h0, h1, h2 = symbols('h0 h1 h2', real=True)
Hh = h0*eye(3) + h1*I*Y8 + h2*Y8**2
RES['general Hermitian element: a = h0 - 2 h2 ; b = h2 + i h1 (coeff of P)'] = bool(is0(Hh - ((h0 - 2*h2)*eye(3) + (h2 + I*h1)*P + (h2 - I*h1)*Pi)))
# with h0 = 0: eigenvalue on the constant vector
one = Matrix([1, 1, 1])
RES['h0=0: constant vector is a zero mode'] = bool(is0((Hh.subs(h0, 0))*one))
# Koide modulus (|b|/|a| = 1/sqrt2) with h0=0: h1 = +-h2.  Effective phase
def eff_delta(h1v, h2v):
    a = -2*h2v; b = h2v + 1j*h1v
    # eigenvalues a + 2 |b| cos(arg b + 2 pi n/3); if a<0 flip sign: -(|a| - 2|b|cos(..)) = |a|*( -1 + ...) -> |a|(1 + 2(|b|/|a|) cos(arg b + pi + ..))
    ph = np.angle(b) + (np.pi if a < 0 else 0)
    ph = (ph + np.pi/3) % (2*np.pi/3) - np.pi/3
    return float(ph), float(abs(b)/abs(a))
fam = []
for h1v, h2v in [(1, 1), (-1, 1), (1, -1), (-1, -1)]:
    ph, r = eff_delta(h1v, h2v)
    Mn = h1v*1j*np.array((Pn - Pn.T), complex) + h2v*np.array((Pn + Pn.T - 2*np.eye(3)), complex)
    ev = np.linalg.eigvalsh(Mn)
    fam.append(dict(h1=h1v, h2=h2v, r=r, delta_eff=ph, pi_over_12=float(np.pi/12), eig=sorted(map(float, ev)),
                    mass_ratio_ratio=float(sorted(abs(ev))[2]/sorted(abs(ev))[1]) if sorted(abs(ev))[1] > 1e-9 else None))
RES['E8 skew + its square, Koide modulus: effective phase'] = fam
RES['2+sqrt3 = ratio of the two nonzero sqrt-masses at the edge'] = float(2 + np.sqrt(3))
# the pi/4 claim of the brief: raw arg b = +-pi/4; shifts
RES['brief: raw arg b'] = float(np.angle(1 + 1j))

# Q of moduli for the circulant with eigenvalues lambda: Q = sum lam^2 / (sum |lam|)^2
def Qmod(ev):
    ev = np.abs(np.array(ev)); return float(np.sum(ev**2)/np.sum(ev)**2)
RES['Q at edge d=pi/12 (moduli as sqrt m)'] = Qmod([1 + np.sqrt(2)*np.cos(np.pi/12 + 2*np.pi*n/3) for n in range(3)])

# ---------- the tower's overlaps (run 746)
x = [1, 0, 0]; pp = sp.Rational(1, 3)
cov = [sp.Rational(sum(x[t]*x[(t+k) % 3] for t in range(3)), 3) - pp*pp for k in range(3)]
RES['run746 overlaps (ninths)'] = [str(c*9) for c in cov]
Cc = Matrix(3, 3, lambda i, j: cov[(j - i) % 3])
RES['tower overlap circulant = (1/3)(1 - J/3)'] = bool(is0(Cc - (eye(3) - sp.ones(3, 3)/3)/3))
RES['tower overlap eigenvalues'] = [str(v) for v in Cc.eigenvals().keys()]
RES['= (2/9)cos(2 pi k/3)'] = [bool(sp.simplify(cov[k] - R(2, 9)*cos(2*pi*k/3)) == 0) for k in range(3)]

# ---------- Task 4: the square
Msq = Z((eye(3) + Ep)**2)
a2 = 2; b2 = sqrt(2)*exp(I*d) + exp(-2*I*d)/2
RES['M^2 = 2 + (sqrt2 e^{id} + e^{-2id}/2) P + h.c.'] = bool(is0(Msq - (a2*eye(3) + b2*P + sp.conjugate(b2)*Pi)))
dv = 2/9
bv = complex(np.sqrt(2)*np.exp(1j*dv) + np.exp(-2j*dv)/2)
RES['M^2 at delta=2/9: |b|, arg b, |b|/a'] = [abs(bv), float(np.angle(bv)), abs(bv)/2]
# M^2 = 3 + sum over ordered pairs of distinct events
Hs = [Hpair(0, 1, d), Hpair(1, 2, d), Hpair(2, 0, d)]
cross = sp.zeros(3, 3)
for i in range(3):
    for j in range(3):
        if i != j: cross += Hs[i]*Hs[j]
RES['M^2 = 3*1 + sum_{i != j} H_i H_j  (each event done twice gives 1)'] = bool(is0(Z(S*S) - (3*eye(3) + cross)))
# the cross terms: commutator vanishes in the sum, so no hand; anticommutators
RES['commutators [H_i,H_j] sum_{i<j} zero? (sign of hand)'] = bool(is0(Z(Hs[0]*Hs[1] - Hs[1]*Hs[0] + Hs[1]*Hs[2] - Hs[2]*Hs[1] + Hs[2]*Hs[0] - Hs[0]*Hs[2])))

# ---------- Task 3/5: numbers (guide)
me, mmu, mtau = 0.51099895, 105.6583755, 1776.86
def table_row(name, dv, power=2):
    lam_ = np.array([1 + np.sqrt(2)*np.cos(dv + 2*np.pi*n/3) for n in range(3)])
    m = np.sort(np.abs(lam_)**power)
    row = dict(name=name, delta=float(dv), eig=[float(v) for v in np.sort(lam_)], positive=bool((lam_ >= -1e-12).all()),
               Q_masses=float(m.sum()/np.sum(np.sqrt(m))**2))
    if m[0] > 1e-12:
        row['mu/e'] = float(m[1]/m[0]); row['tau/mu'] = float(m[2]/m[1])
    else:
        row['mu/e'] = None; row['tau/mu'] = float(m[2]/m[1]) if m[1] > 0 else None
    return row
cands = [('2/9 (per tick, BOT-126)', 2/9), ('2 pi/30 (E8 tick phase, T_8 eigenphase m=1)', 2*np.pi/30),
         ('pi/12 = 2 pi/24 (one step of the turn of 24; = edge of window)', np.pi/12),
         ('2/27 (per third of a tick)', 2/27), ('0', 0.0),
         ('0.2222248 (the measured-mass fit, GUIDE)', 0.2222248),
         ('pi/4 (coordinator, raw arg b)', np.pi/4),
         ('8 ticks x 2/9 = 16/9 (P = (turn of 24)^8) mod 2pi/3', 16/9),
         ('30 ticks x 2/9 = 20/3 (one frame/day of 30) mod 2pi', 20/3),
         ('24 ticks x 2/9 = 16/3 (day of 24)', 16/3), ('3 x 2/9 = 2/3 (three ticks)', 2/3)]
tab = []
for nm, dv in cands:
    tab.append(table_row(nm, dv, 2))
RES['table: Brannen masses (lambda^2) at the candidate phases'] = tab
RES['measured (GUIDE)'] = dict(mu_e=mmu/me, tau_mu=mtau/mmu)
# linear law: masses proportional to |lambda| (framework's linear dependence on the singular value of crossing M)
lin = [table_row(nm, dv, 1) for nm, dv in cands[:1] + cands[1:2]]
RES['linear law (mass ~ |lambda| of M itself) at 2/9 and 2pi/30'] = lin
# reduce each phase mod 2 pi/3 to [-pi/3, pi/3]
def red(dv): return float((dv + np.pi/3) % (2*np.pi/3) - np.pi/3)
RES['phases reduced mod 2pi/3 (window |delta|<=pi/12 = 0.2618)'] = {nm: red(dv) for nm, dv in cands}
# E8's tick phases 2 pi m/30 reduced mod 2 pi/3
ms = [1, 7, 11, 13, 17, 19, 23, 29]
RES['T_8 eigenphases 2 pi m/30 reduced mod 2pi/3'] = {m_: red(2*np.pi*m_/30) for m_ in ms}
# 2/9 as radians per count: readings
RES['readings of 2/9 (exact rationals)'] = {
    'alpha*omega at 1/3,2/3': '2/9', 'p(1-p) uniform over 3 copies, p=1/3': '2/9',
    'flux around triangle 3*delta': '2/3 = omega', 'per third of a tick': '2/27', 'frame of 30 ticks mod 2pi': float(20/3 - 2*np.pi),
    'day of 24 mod 2pi': float(16/3 - 2*np.pi), 'M row probabilities (stay, hop, hop) = |amp|^2/norm': '(1/2,1/4,1/4)'}
RES['delta=2/9 vs 2pi/30 relative'] = float((2/9)/(2*np.pi/30) - 1)

json.dump(RES, open('<local-path>', 'w'), indent=1, default=str)
for k, v in RES.items():
    if k.startswith('table'):
        print(k)
        for r in v: print('  ', r)
    else:
        print(k, ':', v)
