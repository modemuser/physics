"""226c Step 3 theory (sympy): can a tensor count close the 2PN ruler?
Metric: N = T/H(U), gamma_ij = H^4 delta_ij + K_ij with K second order. U = M1/r1 + M2/r2.
Paper result (general harmonic U): linearised Ricci dR[K] = 1/2(d_k d_i K_kj + d_k d_j K_ki - lap K_ij - d_i d_j K_kk)
needs dR[K] = -S/2, S_ij = U d_ij U - 3 d_iU d_jU + delta |grad U|^2  =>  K = U^2/2 delta - 4 chi, lap chi_ij = d_iU d_jU.
Here: explicit cross part with Fock's g = ln(r1 + r2 + r12) (lap g = 1/(r1 r2)); chi_cross = M1 M2 (d1_i d2_j + d1_j d2_i) g."""
import time, random, sympy as sp
t0 = time.time()
x, y, z = sp.symbols('x y z', real=True)
a1x, a1y, a1z, a2x, a2y, a2z = sp.symbols('a1x a1y a1z a2x a2y a2z', real=True)
X = [x, y, z]; A1 = [a1x, a1y, a1z]; A2 = [a2x, a2y, a2z]
r1 = sp.sqrt(sum((X[i] - A1[i]) ** 2 for i in range(3))); r2 = sp.sqrt(sum((X[i] - A2[i]) ** 2 for i in range(3)))
r12 = sp.sqrt(sum((A1[i] - A2[i]) ** 2 for i in range(3)))
g = sp.log(r1 + r2 + r12)
lapg = sum(sp.diff(g, v, 2) for v in X)
pt = {x: 0.3, y: 1.7, z: -0.4, a1x: 1.5, a1y: 0.0, a1z: 0.0, a2x: -1.5, a2y: 0.0, a2z: 0.0}
print('Fock check: lap g - 1/(r1 r2) =', float((lapg - 1 / (r1 * r2)).subs(pt)))
u1, u2 = 1 / r1, 1 / r2           # unit masses; cross terms carry M1 M2
chi = [[sp.diff(g, A1[i], A2[j]) + sp.diff(g, A1[j], A2[i]) for j in range(3)] for i in range(3)]
# check lap chi_ij = d_i u1 d_j u2 + d_j u1 d_i u2
lc = sum(sp.diff(chi[0][1], v, 2) for v in X)
print('chi check (0,1):', float((lc - (sp.diff(u1, x) * sp.diff(u2, y) + sp.diff(u1, y) * sp.diff(u2, x))).subs(pt)))
def dR(K):
    Kt = sum(K[k][k] for k in range(3))
    return [[sp.Rational(1, 2) * (sum(sp.diff(K[k][j], X[k], X[i]) + sp.diff(K[k][i], X[k], X[j]) for k in range(3))
             - sum(sp.diff(K[i][j], v, 2) for v in X) - sp.diff(Kt, X[i], X[j])) for j in range(3)] for i in range(3)]
# S cross part: S(U) bilinear; cross = S(u1+u2) - S(u1) - S(u2)
def S(U):
    gU = [sp.diff(U, v) for v in X]
    return [[U * sp.diff(U, X[i], X[j]) - 3 * gU[i] * gU[j] + (1 if i == j else 0) * sum(q ** 2 for q in gU) for j in range(3)] for i in range(3)]
Su, S1, S2 = S(u1 + u2), S(u1), S(u2)
Kc = [[(u1 * u2 if i == j else 0) - 4 * chi[i][j] for j in range(3)] for i in range(3)]
R = dR(Kc)
rnd = random.Random(1)
worst = 0
for trial in range(4):
    p = dict(pt); p.update({x: rnd.uniform(-3, 3), y: rnd.uniform(-3, 3), z: rnd.uniform(-3, 3)})
    for i in range(3):
        for j in range(i, 3):
            resid = float((R[i][j] + (Su[i][j] - S1[i][j] - S2[i][j]) / 2).subs(p))
            ref = float(((Su[i][j] - S1[i][j] - S2[i][j]) / 2).subs(p))
            worst = max(worst, abs(resid))
            if trial == 0: print(f'  ({i},{j}): dR[K] + S12/2 = {resid:+.2e}   (S12/2 = {ref:+.3e})')
print('max |residual| over 4 random points, 6 components:', worst)
# alternatives: isotropic-only fixes (K = c U1 U2 delta) cannot work: best c by least squares
c = sp.symbols('c')
Ki = [[(c * u1 * u2 if i == j else 0) for j in range(3)] for i in range(3)]
Ri = dR(Ki)
rows = []
for trial in range(6):
    p = dict(pt); p.update({x: rnd.uniform(-3, 3), y: rnd.uniform(-3, 3), z: rnd.uniform(-3, 3)})
    for i in range(3):
        for j in range(i, 3):
            e = sp.expand((Ri[i][j] + (Su[i][j] - S1[i][j] - S2[i][j]) / 2).subs(p))
            rows.append((float(e.coeff(c, 1)), float(e.coeff(c, 0))))
import numpy as np
Am = np.array(rows); cb = -np.dot(Am[:, 0], Am[:, 1]) / np.dot(Am[:, 0], Am[:, 0])
res = Am[:, 0] * cb + Am[:, 1]
print('isotropic-only best c = %.4f, residual rms %.3e vs S rms %.3e' % (cb, np.sqrt((res ** 2).mean()), np.sqrt((Am[:, 1] ** 2).mean())))
print('t = %.1f s' % (time.time() - t0))
