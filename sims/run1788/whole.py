"""Run 1788 part B, the whole object: E_0..E_7 orthonormal and nu = w - 3 tau_4 = 2 u_perp; links, copies, u, w in these terms (exact)."""
import io, contextlib, itertools
buf = io.StringIO()
with contextlib.redirect_stdout(buf):
    exec(open('<local-path>').read().replace("open('<local-path>', 'w').write", "(lambda s: None)"))
out = []
def say(*a):
    s_ = " ".join(str(x) for x in a); print(s_); out.append(s_)
E0 = lin((1, tau[0]), (-1, e(6)))
S = lin(*[(1, E[a]) for a in range(3, 7)]); SE = lin(*[(1, x) for x in E])
nu = lin((1, w), (-3, tau[3]))
say("nu = w - 3 tau_4 =", fmt(nu), "; <nu,nu> =", ip(nu, nu), "; nu perp E_0..E_7:", [ip(nu, x) for x in [E0] + E])
say("u = (1/2)(sum E_a + nu):", u == lin((Fr(1, 2), SE), (Fr(1, 2), nu)))
say("n_j = (E_4+..+E_7) - E_{3+j} + nu:", [n[j] == lin((1, S), (-1, E[3+j]), (1, nu)) for j in range(4)])
say("tau_4 = E_4+E_5+E_6+E_7 + nu:", tau[3] == lin((1, S), (1, nu)), "; w = 3(E_4+..+E_7) + 4 nu:", w == lin((3, S), (4, nu)))
say("time part of u (outside the row) = nu/2, norm", ip(lin((Fr(1, 2), nu)), lin((Fr(1, 2), nu))), "; time part of each link = nu, norm", ip(nu, nu))
# E12 directions orthogonal to E_0..E_7 and nu
import sympy as sp
vecs = [E0] + E + [nu]
Cm = sp.Matrix(C)
A = sp.Matrix([[sum(Fr(v[i])*C[i][j] for i in range(N)) for j in range(N)] for v in vecs])
ns = A.nullspace()
say("complement of span(E_0..E_7, nu) in E12 (x) Q: dimension", len(ns))
B = sp.Matrix.hstack(*ns)
say("  Gram of a basis:", (B.T*Cm*B).tolist())
# lattice vectors in the complement: search small integer vectors x (root coordinates) with x perp all vecs; use basis of integer kernel
# integer kernel via smith/hermite: scale basis to integer then LLL-free: just test roots of E8 (in E12: E8 roots) and e(k)
comp_roots = [v for v in R8 if all(ip(ext(v), x) == 0 for x in vecs)]
say("  E8 roots in the complement:", len(comp_roots), [fmt(v) for v in comp_roots][:12])
# what spans the complement: the E8-perp of span(tau) and E_0, inside E8 (3-dim)
say("  complement lies in E8 (zero on nodes 9..12 after clearing):", [list(v) for v in ns])
open('<local-path>', 'w').write("\n".join(out) + "\n")
