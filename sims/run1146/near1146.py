"""Run 1146: first-order equations for clock part a, ruler part b (alike in all directions), flow f; one body in slow motion."""
import sympy as sp
t, x, y, z, M = sp.symbols('t x y z M'); X = [t, x, y, z]; d = sp.diff; sg = [-1, 1, 1, 1]
def ricci(h):
    tr = sum(sg[l] * h[l, l] for l in range(4)); R = sp.zeros(4, 4)
    for m in range(4):
        for n in range(m, 4):
            R[m, n] = R[n, m] = (sum(sg[l] * d(h[l, n], X[l], X[m]) for l in range(4)) + sum(sg[l] * d(h[l, m], X[l], X[n]) for l in range(4))
                                 - sum(sg[l] * d(h[m, n], X[l], 2) for l in range(4)) - d(tr, X[m], X[n])) / 2
    return R
def build(a, b, f): return sp.Matrix(4, 4, lambda m, n: a if m == n == 0 else (f[n - 1] if m == 0 else (f[m - 1] if n == 0 else (b if m == n else 0))))
lap = lambda q: sum(d(q, s, 2) for s in (x, y, z)); div = lambda f: sum(d(f[i], X[i + 1]) for i in range(3))
a = sp.Function('a')(*X); b = sp.Function('b')(*X); f = [sp.Function('f%d' % i)(*X) for i in (1, 2, 3)]
R = ricci(build(a, b, f))
print("N1. R_00 - (1/2)[2 d_t div f - lap a - 3 b_tt] =", sp.simplify(R[0, 0] - (2 * d(div(f), t) - lap(a) - 3 * d(b, t, 2)) / 2))
print("    R_01 - (1/2)[-2 d_1 d_t b + d_1 div f - lap f_1] =", sp.simplify(R[0, 1] - (-2 * d(b, t, x) + d(div(f), x) - lap(f[0])) / 2))
zeta = sp.Function('zeta')(t); r = sp.sqrt(x ** 2 + y ** 2 + (z - zeta) ** 2); U = M / r; v = d(zeta, t); V = [0, 0, M * v / r]
pt = {x: sp.Rational(7, 5), y: sp.Rational(-3, 5), z: sp.Rational(11, 10)}
def show(name, a, b, f):
    R = ricci(build(a, b, f)); vals = [sp.simplify(R[0, 0]), sp.simplify(R[0, 1]), sp.simplify(R[0, 2]), sp.simplify(R[0, 3])]
    print("%s: R_00 = %s; R_0i = %s" % (name, vals[0], vals[1:])); return vals
aH = 2 * U + M * d(r, t, 2); show("N2. paper III's labelling", aH, 2 * U, [-4 * q for q in V])
print("    its clock contains the acceleration:", aH.has(sp.Derivative(zeta, (t, 2))))
xi0 = M * d(r, t) / 2; a2 = sp.simplify(aH - 2 * d(xi0, t)); f2 = [sp.simplify(-4 * V[i] - d(xi0, X[i + 1])) for i in range(3)]
n = [x / r, y / r, (z - zeta) / r]; W = [M * v * n[2] * n[i] / r for i in range(3)]
print("N3. after the relabelling of time: clock - 2U =", sp.simplify(a2 - 2 * U), "; contains the acceleration:", a2.has(sp.Derivative(zeta, (t, 2))))
print("    flow + (7/2) V + (1/2) W =", [sp.simplify(f2[i] + sp.Rational(7, 2) * V[i] + W[i] / 2) for i in range(3)])
print("    div f' - 3 dU/dt =", sp.simplify(div(f2) - 3 * d(U, t)), "; paper III: div f - 4 dU/dt =", sp.simplify(div([-4 * q for q in V]) - 4 * d(U, t)))
show("    count-down's labelling", a2, 2 * U, f2)
vals = show("N4. mixed: the count-down's clock with paper III's flow", 2 * U, 2 * U, [-4 * q for q in V])
print("    that R_00 - d_t^2 U =", sp.simplify(vals[0] - d(U, t, 2)))
