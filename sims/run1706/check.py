"""run 1706: exact check of the E8 pocket form 1+M, M = sum_{k<30} (c^k theta)(c^k theta)^T, in root coordinates."""
import sympy as sp
from sympy import Matrix, eye, symbols, Poly
C = Matrix([[2,0,-1,0,0,0,0,0],[0,2,0,-1,0,0,0,0],[-1,0,2,-1,0,0,0,0],[0,-1,-1,2,-1,0,0,0],
            [0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,-1],[0,0,0,0,0,0,-1,2]])
def mir(i):
    M = eye(8)
    for j in range(8): M[i-1,j] -= C[i-1,j]
    return M
F = eye(8)
for k in (2,3,5,7): F = mir(k)*F
G = eye(8)
for k in (1,4,6,8): G = mir(k)*G
c = G*F
theta = Matrix([2,3,4,6,5,4,3,2])
M = sp.zeros(8,8); rho = theta
for k in range(30):
    M += rho*rho.T*C
    rho = c*rho
y = symbols('y')
p = Poly(y**4-30*y**3+240*y**2-720*y+720, y)
print("c^30 =1:", c**30 == eye(8), " c^15=-1:", c**15 == -eye(8))
print("M =", M.tolist())
print("charpoly M:", sp.factor(M.charpoly(y).as_expr()))
print("p(M)=0:", (M**4-30*M**3+240*M**2-720*M+720*eye(8)) == sp.zeros(8,8))
print("p(-1)=", p.eval(-1), " det(1+M)=", (eye(8)+M).det(), " 1711^2=",1711**2, " trace M=", M.trace())
# q(y) = (p(y)-p(-1))/(y+1)
q, r = sp.div(p.as_expr(), y+1, y); print("q =", q, " r =", r)
Q = M**3-31*M**2+271*M-991*eye(8)   # q(M) check below
print("q(M) coeffs ok:", sp.expand(q))
S = -(M**3 - 31*M**2 + 271*M - 991*eye(8))/1711  # placeholder, recompute from q
qc = Poly(q, y).all_coeffs()
Qm = sum((qc[i]*M**(len(qc)-1-i) for i in range(len(qc))), sp.zeros(8,8))
print("(1+M) q(M) = -1711:", (eye(8)+M)*Qm == -1711*eye(8))
print("Qm =", Qm.tolist())
# eigenvalues numerically
import numpy as np
print(sorted(np.linalg.eigvals(np.array(M.tolist(),dtype=float)).real))
print(sorted(np.roots([1,-30,240,-720,720]).real))
# Toda masses: PF vector of Cartan, 60 PF_a^2 for a=4,2,1,7
w, v = np.linalg.eigh(np.array(C.tolist(),dtype=float)); pf = np.abs(v[:,0])
print("lambda_min", w[0], "60 PF^2:", {a:60*pf[a-1]**2 for a in range(1,9)})
