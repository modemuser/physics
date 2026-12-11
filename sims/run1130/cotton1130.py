"""Run 1130: the Cotton tensor of the tensor count for one body and for a pair (see lab_notes.md)."""
import sympy as sp, itertools
x = sp.symbols('x0:3', real=True); y1 = sp.symbols('a0:3', real=True); y2 = sp.symbols('b0:3', real=True); m1, m2 = sp.symbols('m1 m2', positive=True)
r1 = sp.sqrt(sum((x[i] - y1[i]) ** 2 for i in range(3))); r2 = sp.sqrt(sum((x[i] - y2[i]) ** 2 for i in range(3))); d = sp.sqrt(sum((y1[i] - y2[i]) ** 2 for i in range(3)))
I3 = sp.eye(3); lnS = sp.log(r1 + r2 + d)
own = lambda m, r, y: sp.Matrix(3, 3, lambda i, j: m ** 2 * (I3[i, j] - (x[i] - y[i]) * (x[j] - y[j]) / r ** 2) / (4 * r ** 2))
pair = sp.Matrix(3, 3, lambda i, j: m1 * m2 * (sp.diff(lnS, y1[i], y2[j]) + sp.diff(lnS, y1[j], y2[i])))
pt = {x[0]: sp.Rational(13, 10), x[1]: sp.Rational(47, 10), x[2]: sp.Rational(-29, 10), y1[0]: -10, y1[1]: 0, y1[2]: 0, y2[0]: 10, y2[1]: 0, y2[2]: 0}
def num(e, mm=(1, sp.Rational(7, 10))): return sp.N(e.subs(pt).subs({m1: mm[0], m2: mm[1]}), 30)
# check the pair's part: its Laplacian is d_iU1 d_jU2 + d_iU2 d_jU1
U1 = m1 / r1; U2 = m2 / r2; w = 0
for i, j in ((0, 0), (0, 1), (1, 2)):
    lap = sum(sp.diff(pair[i, j], x[k], 2) for k in range(3)); want = sp.diff(U1, x[i]) * sp.diff(U2, x[j]) + sp.diff(U2, x[i]) * sp.diff(U1, x[j]); w = max(w, abs(num(lap - want)) / abs(num(want)))
print("pair's part of chi: Laplacian against d_iU1 d_jU2 + d_iU2 d_jU1: relative difference %.1e" % w)
def cotton(h):
    tr = h.trace(); R = sp.Matrix(3, 3, lambda i, j: (sum(sp.diff(h[j, k], x[k], x[i]) + sp.diff(h[i, k], x[k], x[j]) for k in range(3)) - sum(sp.diff(h[i, j], x[k], 2) for k in range(3)) - sp.diff(tr, x[i], x[j])) / 2)
    Rs = R.trace(); S = R - I3 * Rs / 4
    return sp.Matrix(3, 3, lambda i, j: sum(sp.LeviCivita(i, k, l) * sp.diff(S[l, j], x[k]) for k in range(3) for l in range(3)))
def size(C, mm=(1, sp.Rational(7, 10))): return max(abs(num(C[i, j], mm)) for i in range(3) for j in range(3))
C_own = cotton(own(m1, r1, y1)); print("C1. one body's own chi: largest entry of the Cotton tensor %.1e (its second slopes are about %.1e)" % (size(C_own), abs(num(sp.diff(own(m1, r1, y1)[0, 0], x[0], 2)))))
C_pair = cotton(pair); s1 = size(C_pair); s2 = size(C_pair, (2, sp.Rational(7, 10))); s3 = size(C_pair, (1, sp.Rational(21, 10)))
print("C2. the pair's part: largest entry %.4e; with m1 doubled %.4e (x%.3f); with m2 tripled %.4e (x%.3f)" % (s1, s2, s2 / s1, s3, s3 / s1))
Cn = sp.Matrix(3, 3, lambda i, j: num(C_pair[i, j])); print("    the tensor at the place:\n%s" % sp.N(Cn, 5))
print("C3. its trace %.1e; its lack of symmetry %.1e; its divergence (largest part) %.1e" % (abs(Cn.trace()), max(abs(Cn[i, j] - Cn[j, i]) for i in range(3) for j in range(3)), max(abs(num(sum(sp.diff(C_pair[i, j], x[i]) for i in range(3)))) for j in range(3))))
