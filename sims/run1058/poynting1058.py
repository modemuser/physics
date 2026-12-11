"""Run 1058: the leftover of run 1057 against (grad u) x (curl L) (see lab_notes.md)."""
import os, json
import sympy as sp
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "..", "run1057", "mixed1057.py")).read().split("# what is left, written in slopes")[0]
src = src.replace('json.dump', '#json.dump')
exec(src)
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
gu = [sp.diff(u, v) for v in X]
P = [sp.expand(sum(gu[k] * (sp.diff(Lv[k], X[i]) - sp.diff(Lv[i], X[k])) for k in range(3))) for i in range(3)]
# the same as a cross product
curl = [sp.diff(Lv[2], y) - sp.diff(Lv[1], z), sp.diff(Lv[0], z) - sp.diff(Lv[2], x), sp.diff(Lv[1], x) - sp.diff(Lv[0], y)]
cross = [gu[1] * curl[2] - gu[2] * curl[1], gu[2] * curl[0] - gu[0] * curl[2], gu[0] * curl[1] - gu[1] * curl[0]]
print("P_i = d_ku d_iL_k - d_ku d_kL_i is (grad u) x (curl L):", all(sp.expand(P[i] - cross[i]) == 0 for i in range(3)))
lam = sp.Symbol("lam"); eqs = []
for i in range(3):
    expr = sp.expand(S[i] - lam * P[i])
    if expr != 0:
        eqs += sp.Poly(expr, *allsyms).coeffs()
sol = sp.solve([sp.factor(e) for e in set(eqs) if e != 0], [c, lam], dict=True)
print("W1, W2: values of (c, lam) with R_0i = lam x (grad u) x (curl L) for every u and L:", sol)
OUT["solution"] = str(sol)
divP = sp.expand(sum(sp.diff(P[i], X[i]) for i in range(3))); print("divergence of P:", divP)
json.dump(OUT, open(os.path.join(HERE, "res_poynting.json"), "w"), indent=1)
