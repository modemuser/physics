# Lean coordinates of Physics/Particles/FamilyHelix.lean and IslandFromTodaMasses.lean
import sympy as sp
from fractions import Fraction as Fr
Cm = sp.Matrix([[2,0,-1,0,0,0,0,0],[0,2,0,-1,0,0,0,0],[-1,0,2,-1,0,0,0,0],[0,-1,-1,2,-1,0,0,0],
                [0,0,0,-1,2,-1,0,0],[0,0,0,0,-1,2,-1,0],[0,0,0,0,0,-1,2,-1],[0,0,0,0,0,0,-1,2]])
def mirror(i):
    M = sp.eye(8)
    for b in range(8): M[i,b] -= Cm[i,b]
    return M
F = mirror(6)*mirror(4)*mirror(2)*mirror(1)
G = mirror(7)*mirror(5)*mirror(3)*mirror(0)
c = G*F
theta = sp.Matrix([2,3,4,6,5,4,3,2])
rho = [theta]
for k in range(100): rho.append(c*rho[-1])
def Gk(k):
    M = sp.zeros(8,8)
    for j in range(k): M += rho[j]*rho[j].T
    return M
A = Gk(15)
def lean_mat(M):
    return "!![\n" + ";\n".join("    " + ", ".join(str(int(M[i,j])) for j in range(8)) for i in range(8)) + "]"
def cert(M):
    """P lower triangular integer, U upper triangular integer, P*M = U (fraction-free), M with nonzero leading minors"""
    n = 8
    E = sp.eye(n).applyfunc(sp.Rational); U = M.applyfunc(sp.Rational)
    for k in range(n):
        for i in range(k+1, n):
            m = U[i,k]/U[k,k]
            U[i,:] = U[i,:] - m*U[k,:]; E[i,:] = E[i,:] - m*E[k,:]
    P = sp.zeros(n,n); U2 = sp.zeros(n,n)
    for i in range(n):
        den = sp.ilcm(*[sp.Rational(x).q for x in list(E[i,:])+list(U[i,:])])
        P[i,:] = E[i,:]*den; U2[i,:] = U[i,:]*den
    assert P*M == U2
    return P, U2
