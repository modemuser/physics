"""226c Step 3b: add a strut (line stress between the bodies) to the tensor count and fit its coefficients.
K = U1U2 delta - 4 chi_field + cs * (n n) L + cd * delta L, L = line potential of the segment."""
import random, sympy as sp, numpy as np
x, y, z = sp.symbols('x y z', real=True); X = [x, y, z]
d = sp.Rational(3); A1 = [d / 2, 0, 0]; A2 = [-d / 2, 0, 0]
r1 = sp.sqrt(sum((X[i] - A1[i]) ** 2 for i in range(3))); r2 = sp.sqrt(sum((X[i] - A2[i]) ** 2 for i in range(3)))
# field chi via Fock with symbolic body positions, then substitute
b = sp.symbols('b1x b1y b1z b2x b2y b2z', real=True); B1, B2 = b[:3], b[3:]
R1 = sp.sqrt(sum((X[i] - B1[i]) ** 2 for i in range(3))); R2 = sp.sqrt(sum((X[i] - B2[i]) ** 2 for i in range(3)))
R12 = sp.sqrt(sum((B1[i] - B2[i]) ** 2 for i in range(3)))
g = sp.log(R1 + R2 + R12)
sub = {B1[0]: d / 2, B1[1]: 0, B1[2]: 0, B2[0]: -d / 2, B2[1]: 0, B2[2]: 0}
chi = [[(sp.diff(g, B1[i], B2[j]) + sp.diff(g, B1[j], B2[i])).subs(sub) for j in range(3)] for i in range(3)]
u1, u2 = 1 / r1, 1 / r2
L = sp.log((r1 + r2 + d) / (r1 + r2 - d))
cs, cd = sp.symbols('cs cd')
K = [[((u1 * u2) if i == j else 0) - 4 * chi[i][j] + cs * (L if i == j == 0 else 0) + cd * (L if i == j else 0)
      for j in range(3)] for i in range(3)]
def dR(K):
    Kt = sum(K[k][k] for k in range(3))
    return [[sp.Rational(1, 2) * (sum(sp.diff(K[k][j], X[k], X[i]) + sp.diff(K[k][i], X[k], X[j]) for k in range(3))
             - sum(sp.diff(K[i][j], v, 2) for v in X) - sp.diff(Kt, X[i], X[j])) for j in range(3)] for i in range(3)]
def S(U):
    gU = [sp.diff(U, v) for v in X]
    return [[U * sp.diff(U, X[i], X[j]) - 3 * gU[i] * gU[j] + (1 if i == j else 0) * sum(q ** 2 for q in gU) for j in range(3)] for i in range(3)]
Su, S1, S2 = S(u1 + u2), S(u1), S(u2)
R = dR(K)
rnd = random.Random(7)
rows, rhs = [], []
pts = [{x: rnd.uniform(-4, 4), y: rnd.uniform(0.3, 4), z: rnd.uniform(-4, 4)} for _ in range(8)]
for p in pts:
    for i in range(3):
        for j in range(i, 3):
            e = sp.expand((R[i][j] + (Su[i][j] - S1[i][j] - S2[i][j]) / 2).subs(p).evalf())
            rows.append([float(e.coeff(cs)), float(e.coeff(cd))]); rhs.append(-float(e.subs({cs: 0, cd: 0})))
A = np.array(rows); bb = np.array(rhs)
sol, *_ = np.linalg.lstsq(A, bb, rcond=None)
res = A @ sol - bb
print('fit cs = %.6f, cd = %.6f; residual max %.2e (no strut: %.2e)' % (sol[0], sol[1], np.abs(res).max(), np.abs(bb).max()))
print('expected (strut force F = M1M2/d^2 = %.6f): cs = -4F? %.6f, cd = +4F? %.6f' % (1 / 9, -4 / 9, 4 / 9))
