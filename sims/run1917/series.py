import sympy as sp, os
s = sp.symbols('s')  # x = e^s, s = i theta  (even-analytic)
x = sp.exp(s)
R = -(x**3+x**2-1)/(x**3-x-1)
L = sp.series(sp.log(R), s, 0, 6).removeO()
# (n-2) s = L  ->  n = 2 + L/s
n = sp.expand(2 + L/s)
out = f"n(s) = {n}   [s = i*theta (angle) or s = eta (rapidity)]\n"
th = sp.symbols('theta')
out += f"in theta: n = {sp.expand(n.subs(s, sp.I*th))}\n"
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'series_out.txt'), 'w').write(out); print(out)
