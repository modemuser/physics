"""run2236: the rest-frame distance (mu = 1) as the retarded reading with one arrival-rate factor (textbook Lienard-Wiechert identity, checked exactly).
Source moves uniformly with V along x through the origin at t = 0; field point (X, Y) at t = 0.
Retarded time t_r < 0 solves |x - x_s(t_r)| = -t_r; r_ret = -t_r; n_ret = (x - x_s(t_r))/r_ret; D_ret = 1/(gamma (1 - V n_ret,x)).
Claim: D_ret / r_ret = 1/R_rest, R_rest = sqrt(gamma^2 X^2 + Y^2) (the rest-frame distance at lab-simultaneous time)."""
import sympy as sp
V, X, Y, tr = sp.symbols('V X Y t_r', real=True)
g = 1/sp.sqrt(1-V**2)
sol = sp.solve(sp.Eq((X - V*tr)**2 + Y**2, tr**2), tr)
for trr in sol:
    rr = -trr; nx = (X - V*trr)/rr; Dr = 1/(g*(1 - V*nx))
    val = (Dr/rr - 1/sp.sqrt(g**2*X**2 + Y**2))
    num = [sp.N(val.subs({V: sp.Rational(3, 5), X: a, Y: b}), 30) for a, b in ((1, 2), (-3, 1), (2, -5))]
    print('root t_r =', sp.simplify(trr), '\n   D_ret/r_ret - 1/R_rest at three points:', [sp.nsimplify(z, tolerance=1e-25) for z in num],
          ' (t_r at V=3/5, X=1, Y=2:', sp.N(trr.subs({V: sp.Rational(3, 5), X: 1, Y: 2})), ')')
# 1PN: 1/R_rest = (1/r)(1 - (n.V)^2/2 + O(V^4)), i.e. mu = 1
r, c = sp.symbols('r c', positive=True)
e = sp.series((1/sp.sqrt(g**2*(r*c)**2 + r**2*(1 - c**2))).subs(g, 1/sp.sqrt(1 - V**2)), V, 0, 4).removeO()
print('1/R_rest to V^2:', sp.simplify(e), ' (c = n.V/|V|)')
