"""Run 1782, part A: exact algebra (sympy).
(1) hop weighting: M = 1 + Z + Z^dagger, the c terms cancel; characteristic polynomial in S = sum|z|^2, R = Re(z0 z1 z2).
(2) Koide for nonnegative eigenvalues: Q = (3 + 2S)/9.
(3) real amounts shared with the electron: S_e, R_e held  <=>  sum h^2 = 3, h0 h1 h2 = 1  =>  |h_b| = 1 (AM-GM; checked symbolically
    by Lagrange: the only critical points of prod h^2 on the sphere sum h^2 = 3 at prod = 1 are |h| = 1).
(4) whole weighting: the diagonal entries.
(5) the rephasing of the copies: which combinations of the z_b are invariant.
Output exact_output.txt."""
import sympy as sp
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)

s, c, d = sp.symbols('s c delta', real=True)
u = sp.exp(sp.I*d)
h = sp.symbols('h0:3')            # complex amounts as symbols; conjugates separate
hb = sp.symbols('hb0:3')
def E(i, j):
    m = sp.zeros(3, 3); m[i, j] = 1; return m
M = sp.zeros(3, 3)
for b in range(3):
    i, j, k = b, (b+1) % 3, (b+2) % 3
    M += c*(E(i, i) - E(j, j)) + E(k, k) + s*(sp.conjugate(u)*h[b]*E(i, j) + u*hb[b]*E(j, i))
say("(1) hop weighting: diagonal of M =", [sp.simplify(M[a, a]) for a in range(3)], "(c has cancelled)")
z = sp.symbols('z0:3'); zb = sp.symbols('zb0:3')
Mz = sp.eye(3)
for b in range(3):
    Mz += z[b]*E(b, (b+1) % 3) + zb[b]*E((b+1) % 3, b)
lam = sp.symbols('lambda')
cp = sp.expand((lam*sp.eye(3) - Mz).det())
S = sum(z[b]*zb[b] for b in range(3)); P3 = z[0]*z[1]*z[2]; P3b = zb[0]*zb[1]*zb[2]
guess = lam**3 - 3*lam**2 + (3 - S)*lam - (1 - S + P3 + P3b)
say("    char poly = lambda^3 - 3 lambda^2 + (3 - S) lambda - (1 - S + 2 Re(z0 z1 z2)):", sp.simplify(cp - guess) == 0)
say("    so the spectrum depends on S = sum |z_b|^2 and R = Re(z0 z1 z2) only (exact).")
# (2) Koide
say("(2) sum of eigenvalues = 3, sum of squares = tr M^2 = 3 + 2S:",
    sp.simplify((Mz*Mz).trace() - (3 + 2*S)) == 0, "; for nonnegative eigenvalues Q = (3 + 2S)/9, = 2/3 iff S = 3/2")
# circulant values
say("    circulant z_b = s conj(u): S = 3 s^2, R = s^3 cos(3 delta); Koide base s = 1/sqrt2: S = 3/2, R = cos(3 delta)/(2 sqrt2)")
# (3) real amounts shared with e: z_e = s_e conj(u_e) h_b, h real
hr = sp.symbols('x0:3', real=True)
Se = sp.Rational(1, 2)*sum(x**2 for x in hr)
Re_ = (1/(2*sp.sqrt(2)))*sp.cos(sp.Rational(2, 3))*hr[0]*hr[1]*hr[2]
say("(3) real amounts h on the electron's sides: S_e = (1/2) sum h^2, R_e = cos(2/3)/(2 sqrt2) h0 h1 h2;")
say("    held at the uniform values (3/2, cos(2/3)/(2 sqrt2))  <=>  sum h^2 = 3 and h0 h1 h2 = 1 (cos(2/3) =",
    sp.N(sp.cos(sp.Rational(2, 3)), 6), "is not 0)")
# AM-GM: (h0^2 h1^2 h2^2)^(1/3) <= (sum h^2)/3 = 1, equality iff h0^2 = h1^2 = h2^2. Lagrange check:
L = sp.symbols('L')
eqs = [sp.diff(hr[0]**2*hr[1]**2*hr[2]**2 - L*(sum(x**2 for x in hr) - 3), x) for x in hr] + [sum(x**2 for x in hr) - 3]
sol = sp.solve(eqs, list(hr) + [L], dict=True)
crit = sorted(set(tuple(sp.Abs(so.get(x, x)) for x in hr) + (sp.simplify((so.get(hr[0], hr[0])*so.get(hr[1], hr[1])*so.get(hr[2], hr[2]))**2),) for so in sol), key=str)
say("    critical points of (h0 h1 h2)^2 on sum h^2 = 3 (|h0|,|h1|,|h2|, prod^2):", crit)
say("    maximum of (h0 h1 h2)^2 on the sphere is 1, reached only at |h_b| = 1: so h0 h1 h2 = 1 forces |h_b| = 1 (exact).")
# sign patterns with product +1 are a rephasing:
say("    the sign patterns with product +1, e.g. (-1,-1,+1), are the rephasing diag(1,-1,1) of the copies (z_b -> z_b d_b/d_{b+1}).")
# small deviations: h = 1 + eta, S = 3 + eps1 (sum h^2), prod = 1 + eps2  =>  sum eta^2 = (eps1 - 2 eps2)/2 + O(eta^3)
e = sp.symbols('e0:3', real=True); t = sp.symbols('t', positive=True)
hh = [1 + t*x for x in e]
eps1 = sp.expand(sum(x**2 for x in hh) - 3); eps2 = sp.expand(hh[0]*hh[1]*hh[2] - 1)
c2 = sp.expand(eps1 - 2*eps2).coeff(t, 2)
say("    linear terms of (sum h^2 - 3) - 2 (prod h - 1) cancel:", sp.expand(eps1 - 2*eps2).coeff(t, 1) == 0)
c2s = sp.factor(sp.expand(c2.subs(e[2], -e[0] - e[1])))
say("    on sum eta = 0 (forced at first order by prod h = 1) its t^2 coefficient is", c2s, "=",
    "(2/3) sum_{b<c} (eta_b - eta_c)^2:", sp.simplify(c2s - sp.Rational(2, 3)*((e[0]-e[1])**2 + (e[1]+e[0]+e[1])**2 + (e[0]+e[0]+e[1])**2)) == 0)
say("    so holding the electron's S and R to eps1, eps2 bounds the spread of the amounts: (2/3) sum (eta_b - eta_c)^2 ~ eps1 - 2 eps2")
# (4) whole weighting diagonal
hw = sp.symbols('w0:3', real=True)
Mw = sp.zeros(3, 3)
for b in range(3):
    i, j, k = b, (b+1) % 3, (b+2) % 3
    Mw += hw[b]*(c*(E(i, i) - E(j, j)) + E(k, k)) + s*hw[b]*(sp.conjugate(u)*E(i, j) + u*E(j, i))
say("(4) whole weighting, real h: diagonal =", [sp.simplify(Mw[a, a]) for a in range(3)],
    "; off-diagonal (b, b+1) = s conj(u) h_b; the overall scale of h drops out of every ratio")
# (5) rephasing
ph = sp.symbols('p0:3', real=True)
say("(5) rephasing D = diag(e^{i p_a}): z_b -> z_b e^{i(p_b - p_{b+1})}; invariants per sector |z_b| and arg(z0 z1 z2);"
    " across sectors arg(z^u_b conj z^d_b) - arg(z^u_c conj z^d_c). Real parameters seen by the observables: 3+3 moduli, 2 fluxes, 2 relative = 10.")
open('<local-path>', 'w').write("\n".join(out) + "\n")
