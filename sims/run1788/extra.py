"""Run 1788: the eighth vector E_0 = tau_1 - alpha_6; A7 on nodes 6..12; g(u), g(w) decomposed (exact)."""
import sys; sys.argv=['x']
import io, contextlib
buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    exec(open('<local-path>').read().replace("open('<local-path>', 'w').write", "(lambda s: None)"))
out = []
def say(*a):
    s_ = " ".join(str(x) for x in a); print(s_); out.append(s_)
E0 = lin((1, tau[0]), (-1, e(6)))
say("E_0 = tau_1 - alpha_6 =", fmt(E0), "; norm", ip(E0, E0), "; <E_0, E_a> =", [ip(E0, x) for x in E], "; <E_0, tau_j> =", [ip(E0, x) for x in tau],
    "; <E_0, u> =", ip(E0, u), "; <E_0, n_j> =", [ip(E0, x) for x in n], "; <b, E_0> =", ip(b, E0))
E8row = [E0] + E
say("A7 on nodes 6..12: alpha_{6+a} = E_{a+1}-E_a for a = 0..6:", [lin((1, E8row[a+1]), (-1, E8row[a])) == e(6+a) for a in range(7)],
    "; Gram 8x8 identity:", [[ip(x, y) for y in E8row] for x in E8row] == [[int(i == j) for j in range(8)] for i in range(8)])
from base import roots as R8, copy_of, name, kind
vals = {}
for v in R8:
    k = kind(v); vals.setdefault(k, set()).add(ip(ext(v), E0))
say("<E_0, root> by kind:", {k: sorted(x) for k, x in vals.items()})
mv = {}
for v in R8:
    if copy_of(v):
        mv.setdefault((copy_of(v), name(v)), set()).add(ip(ext(v), E0))
say("<E_0, member> by (copy, name):", {k: sorted(x) for k, x in sorted(mv.items())})
say("E_0 + u, E_0 - u norms:", ip(lin((1,E0),(1,u)), lin((1,E0),(1,u))), "; is 2E_0 in E8 lattice:", all((2*x).denominator == 1 for x in E0))
Em = lin(*[(Fr(1,1), x) for x in E8row])
say("sum of the eight E:", fmt(Em), "; norm", ip(Em, Em))
# next down: node 5 breaks
say("<E_0, alpha_5> =", ip(E0, e(5)), "(an orthonormal E_{-1} = E_0 - alpha_5 needs +1)")
# g(u), g(w) decomposition: x = e8part + sum c_j n_j ; c from pairings: <x, n_i> = sum_j c_j n_j.n_i
import sympy as sp
Mg = sp.Matrix(4, 4, lambda i, j: 0 if i == j else -1)
def dec(x):
    pn = sp.Matrix([ip(x, z) for z in n]); c = Mg.inv()*pn
    rest = lin((1, x), *[(-Fr(int(sp.numer(ci)), int(sp.denom(ci))), n[j]) for j, ci in enumerate(c)])
    return list(c), rest
for nm, x in [("g(u)", g(u)), ("g(w)", g(w)), ("g(n_1)", g(n[0])), ("w0(u)", word(w0, u))]:
    c, rest = dec(x)
    say(f"{nm}: link coefficients {c}; E8 part {fmt(rest[:8])} (zero beyond node 8: {all(v == 0 for v in rest[8:])}); "
        f"<E8 part, tau_j> = {[ip(rest, z) for z in tau]}; |E8 part|^2 = {ip(rest, rest)}")
open('<local-path>', 'w').write("\n".join(out) + "\n")
