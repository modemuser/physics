import sys; sys.path.insert(0,"<local-path>")
from common import *
out=[]
K=Matrix(6,6,lambda i,j:{0:8,1:-1,2:1,3:2,4:1,5:-1}[(i-j)%6])
out.append("circ K=circ(8,-1,1,2,1,-1) eigenvalues: "+str(K.eigenvals()))
out.append("T_5 == principal 5x5 submatrix of K: "+str(Tr(5)==K[:5,:5])+" ; also rows 1..5: "+str(Tr(5)==K[1:,1:]))
out.append("c30(d) for d=0..6: "+str([c30(d) for d in range(7)])+"  (6-periodic only up to |d|<=4: c30(5)=4 vs c30(1)=-1)")
m=sp.symbols('m')
P20=(2*m+1)**3*(2*m+3)*(4*m+11)
G=sp.Rational('16541.46264')
for e in (sp.Rational(2,675),):
    out.append(f"eps=2/675 (found by looking at 135*eps=0.4007: a fit-like scan find): V20={sp.N(P20.subs(m,2-e),10)}, vs guide {sp.N(P20.subs(m,2-e)/G-1,3)}")
# sides in terms of m
out.append("V_20(m)=2025 prod sides with sides (2m+1)/3 x3, (2m+3)/5, (4m+11)/15, 1,1,1 -> at m=2: 5/3, 7/5, 19/15: check "+str(sp.simplify(P20-2025*((2*m+1)/3)**3*((2*m+3)/5)*((4*m+11)/15))))
# A-orthogonality and relation of zero-space and 10-space for r=5
Ai=Aop.inv()
w10=[sum((x[j]*rho[j] for j in range(5)),zeros(8,1)) for x in ([1,-1,1,0,0],[1,0,0,1,0],[0,1,0,0,1])]
K0=Matrix([list((rho[j].T*Cm)) for j in range(5)]).nullspace()
out.append("pairings <w10_i, k0_j> under C: "+str([[ip(a,b) for b in K0] for a in w10]))
out.append("pairings under A^-1: "+str([[ (a.T*Cm*Ai*b)[0] for b in K0] for a in w10]))
print("\n".join(out)); open("<local-path>","w").write("\n".join(out))
