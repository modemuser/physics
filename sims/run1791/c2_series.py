"""Series of the k-space area A(E) inside a level line of the plane bands (grid units kappa = k/2), for the cyclotron law.
w band: cos w = cos kx cos ky ; theta band: cos 2 th = cos 2kx cos 2ky."""
import sympy as sp
E, ph, b, c = sp.symbols('E phi b c', real=True)
out = {}
for name, f in (('w', lambda r: sp.cos(r*sp.cos(ph))*sp.cos(r*sp.sin(ph)) - sp.cos(E)),
                ('theta', lambda r: sp.cos(2*r*sp.cos(ph))*sp.cos(2*r*sp.sin(ph)) - sp.cos(2*E))):
    r = E + b*E**3 + c*E**5
    ser = sp.series(f(r), E, 0, 8).removeO()
    sol_b = sp.solve(sp.trigsimp(sp.expand(ser).coeff(E, 4)), b)[0]
    ser2 = sp.expand(ser.subs(b, sol_b))
    sol_c = sp.solve(sp.trigsimp(ser2.coeff(E, 6)), c)[0]
    rr = sp.expand((E + sol_b*E**3 + sol_c*E**5)**2)
    A = sp.integrate(sp.Rational(1, 2)*sp.series(rr, E, 0, 7).removeO(), (ph, 0, 2*sp.pi))
    A = sp.simplify(sp.expand(A))
    print(name, ': A(E) =', sp.expand(A))
    out[name] = str(sp.expand(A))
# cyclotron: Onsager A(E_n) = 2 pi beta (n + gamma) ; omega_c = dE/dn = 2 pi beta / A'(E).  Continuum (A = pi E^2): omega_c = beta/E.
