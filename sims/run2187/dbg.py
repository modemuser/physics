import sys, math; sys.dont_write_bytecode = True
import numpy as np, run as R
bx = R.Ball("A4", 32, 2, math.pi/4, "V", 1.1)
D, Rm = R.sym_mats("A4", math.pi/4)
rng = np.random.default_rng(5); v = rng.normal(size=bx.dim) + 1j*rng.normal(size=bx.dim); v /= np.linalg.norm(v)
for k in ("C2x", "C4y", "P"):
    p = bx.perm(Rm[k]); op = lambda a: bx.to_a(bx.to_chi(a)[p] @ D[k].T)
    print(k, "||[H,C]v|| =", np.linalg.norm(bx.matvec(op(v)) - op(bx.matvec(v))), " ||Cv||=", np.linalg.norm(op(v)))
    # kinetic only / band covariance: does D map band(R^-1 q) into band(q)?
    chi = bx.to_chi(v); c2 = chi[p] @ D[k].T
    print("   band leak of C v:", np.linalg.norm(c2 - bx.to_chi(bx.to_a(c2))))
# check covariance of U directly on the ball momenta
U = R.Bd.lib03.U_b(bx.q, math.pi/4)
for k in ("C2x",):
    p = bx.perm(Rm[k]); Dk = D[k]
    # (R chi)(q) = D chi(R^-1 q) ; need D U(R^-1 q) D^-1 = U(q)
    print("cov", abs(Dk @ U[p] @ np.linalg.inv(Dk) - U).max())
    print("perm check q[p] = R^-1 q:", abs(bx.q[p] - bx.q @ np.linalg.inv(Rm[k]).T).max())
print("---- eigen check")
from scipy.sparse.linalg import LinearOperator, eigsh
op = LinearOperator((bx.dim, bx.dim), matvec=bx.matvec, dtype=complex)
ev, vec = eigsh(op, k=4, which="SA", tol=1e-12)
print(ev)
for i in range(4):
    v = vec[:, i]
    for k in ("C2x", "C4y"):
        p = bx.perm(Rm[k]); cv = bx.to_a(bx.to_chi(v)[p] @ D[k].T)
        print(i, k, "<v|Cv>", np.round(np.vdot(v, cv), 4), "||Hcv - E cv||", np.linalg.norm(bx.matvec(cv) - ev[i]*cv), "overlaps with found:", np.round(np.abs(vec.conj().T @ cv), 3))
