"""Run 1991: the cyclotomic factors of the turn of E_n (the Coxeter polynomial), n = 8 to 70. Exact (sympy).
E_n(x) = (x^(n-2) (x^3 - x - 1) + (x^3 + x^2 - 1)) / (x - 1): the characteristic polynomial of the product of the n simple
reflections of the diagram T(2, 3, n - 3) (textbook; checked here against the project's own matrices for n = 8..16)."""
import sys; sys.dont_write_bytecode = True
import sympy as sp
x = sp.symbols('x')
def En(n): return sp.Poly(sp.cancel((x ** (n - 2) * (x ** 3 - x - 1) + (x ** 3 + x ** 2 - 1)) / (x - 1)), x)
# check against the project's Cartan matrices: the product of the simple reflections
import physics.spacetime as S
def cox(n):
    C = sp.Matrix(S.cartan(n)); M = sp.eye(n)
    for i in range(n):
        R = sp.eye(n); R[i, :] = R[i, :] - C[i, :]          # reflection in simple root i, on coefficient vectors
        M = R * M
    return sp.Poly(M.charpoly(x).as_expr(), x)
for n in range(8, 17):
    assert cox(n) == En(n) or cox(n) == sp.Poly(En(n).as_expr().subs(x, x), x), n
print('formula equals the characteristic polynomial of the product of the simple reflections for n = 8..16')
cyc = {m: sp.Poly(sp.cyclotomic_poly(m, x), x) for m in range(1, 200)}
rows = {}
for n in range(8, 71):
    p = En(n); fac = [m for m, c in cyc.items() if sp.div(p, c)[1].is_zero]
    rows[n] = fac; print(n, 'links', n - 8, 'space', n - 9, 'Phi_m with m =', fac)
print('Phi_2 exactly when 2 | n - 9:', all((2 in rows[n]) == ((n - 9) % 2 == 0 and n != 9 or n == 9) for n in rows))
print('Phi_3 exactly when 3 | n - 9:', all((3 in rows[n]) == ((n - 9) % 3 == 0) for n in rows))
print('Phi_5 exactly when 5 | n - 9:', all((5 in rows[n]) == ((n - 9) % 5 == 0) for n in rows))
for m, h in ((8, 'D5'), (12, 'E6'), (18, 'E7'), (30, 'E8')):
    print('Phi_%d (the Coxeter number of %s) at n =' % (m, h), [n for n in rows if m in rows[n]])
print('same factors at n and n + 30, n = 10..40:', all(rows[n] == rows[n + 30] for n in range(10, 41)))
print('n = 8 against 38:', rows[8], rows[38], '; n = 9 against 39:', rows[9], rows[39])
