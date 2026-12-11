"""226a (T4): general solution of the O(J) vacuum ODE for the read-out factor F(r)."""
import sympy as sp
r, M = sp.symbols('r M', positive=True)
F = sp.Function('F')
H = 1 + M/(2*r)
ode = (-M**3*r**2*F(r).diff(r,2) + 2*M**3*F(r) - 2*M**2*r**3*F(r).diff(r,2) - 12*M**2*r*F(r)
       + 4*M*r**4*F(r).diff(r,2) - 8*M*r**3*F(r).diff(r) + 32*M*r**2*F(r) + 8*r**5*F(r).diff(r,2) - 16*r**4*F(r).diff(r))
for cand in [1/H**2, r**3*H**4, 1]:
    print(cand, '->', sp.simplify(ode.subs(F(r), cand).doit()))
# Wronskian nonzero => {1/H^2, r^3 H^4} is a basis
w = sp.simplify(sp.Matrix([[1/H**2, r**3*H**4], [sp.diff(1/H**2, r), sp.diff(r**3*H**4, r)]]).det())
print('Wronskian:', sp.factor(w))
