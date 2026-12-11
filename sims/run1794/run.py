"""Run 1794: how fast do bodies of the other four-link kinds of E16 move through our space? Exact (sympy).
Links n_1..n_8 with Gram 1 - J. Ours = {1,2,3,4}, rest direction w = sum of our links.
For a kind B sharing k links: (1) a body at rest there (direction w_B); (2) the slowest any body of B can be relative to us:
the direction in span(B) closest to w, i.e. the projection of w for the form."""
import sympy as sp, json
G = sp.eye(8) - sp.ones(8, 8)
vec = lambda S: sp.Matrix([1 if i in S else 0 for i in range(8)])
ip = lambda a, b: (a.T*G*b)[0]
w = vec({0, 1, 2, 3}); v = lambda g: sp.sqrt(1 - 1/g**2); out = {}
for k, B in [(3, {0, 1, 2, 4}), (2, {0, 1, 4, 5}), (1, {0, 4, 5, 6}), (0, {4, 5, 6, 7})]:
    wB = vec(B); g_rest = abs(ip(w, wB))/sp.sqrt(ip(w, w)*ip(wB, wB))
    Bm = sp.Matrix.hstack(*[vec({i}) for i in sorted(B)]); c = (Bm.T*G*Bm).solve(Bm.T*G*w); Pw = Bm*c
    g_min = sp.sqrt(ip(Pw, Pw)/ip(w, w))
    out[k] = dict(gamma_rest=str(g_rest), v_rest=str(sp.nsimplify(v(g_rest))), v_rest_f=float(v(g_rest)), slowest_coeffs=[str(x) for x in c],
                  gamma_min=str(sp.nsimplify(g_min)), v_min=str(sp.simplify(v(g_min))), v_min_f=float(v(g_min)))
    print(k, out[k])
json.dump(out, open(__file__.replace('run.py', 'results.json'), 'w'), indent=1)
