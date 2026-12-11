from pairlib import *
Uc=coeffs(U); es=list(Uc)
def D2(X,Y): return blk(X,Y)
U08=Rev*S8
def Mcos0(Q1,Q2):
    A=S8*D2(Q1,Q2)*S8
    return sp.Matrix(sp.BlockMatrix([[A,sp.zeros(8,8)],[sp.zeros(8,8),T1*U08*A*U08.T*T1.T]]))
Q=Mcos0(Rq[0],Rq[0])
Xs=sp.Matrix(sp.BlockMatrix([[sp.zeros(8,8),T1.T],[T1,sp.zeros(8,8)]]))
Rev16=sp.diag(Rev,Rev); S16=sp.diag(S8,S8)
cands={"1":sp.eye(16),"Z":Zh,"K":K,"X (symmetric swap)":Xs,"K Z":K*Zh,"X Z":Xs*Zh,"Rev16":Rev16,"Rev16 Z":Rev16*Zh,"Rev16 K":Rev16*K,"S16":S16}
KUe=[K*Uc[e] for e in es]
def rel(Phi,sg):
    # Phi W0 = sg W0 Phi with W0=-K U_e coefficient-wise (monomials independent => for all k)
    return all(Phi*(-M)==sg*(-M)*Phi for M in KUe)
for nm,Phi in cands.items():
    r=[sg for sg in (1,-1) if rel(Phi,sg)]
    if r:
        sgQ=[t for t in (1,-1) if Phi*Q==t*Q*Phi]
        print("Phi =",nm,": Phi W = %+d W Phi  at m=pi/2 for all k;  Phi Q = s Q Phi, s ="%r[0],sgQ)
    else: print("Phi =",nm,": no relation Phi W = +-W Phi")
# Z: Z W_m Z = W_{-m}: at pi/2
print("Z W(pi/2) Z = W(-pi/2) = -W :",rel(Zh,-1))
# linear symmetry flipping Q: P=M(Ry,Ry)
P=Mcos0(Rq[1],Rq[1]); print("P=M(Ry,Ry): commutes W (in commutant):",all(P*M==M*P for M in KUe)," P Q = -Q P:",P*Q==-Q*P)
# k-independent linear maps S with S W = -W S: exact dimension
from sympy.polys.matrices import DomainMatrix
from sympy import QQ
I=sp.eye(16)
def ad_plus(M): return sp.kronecker_product(I,M.T)+sp.kronecker_product(M,I)   # X M + M X
A=sp.Matrix.vstack(*[ad_plus(M) for M in KUe]); ns=DomainMatrix.from_Matrix(A).convert_to(QQ).nullspace().to_Matrix()
print("exact dim of {S: S W + W S = 0 for all k} at m=pi/2:",ns.shape[0])
# basis check: Z in it; is it Z*A ?
Mnull=[ns[i,:].reshape(16,16) for i in range(ns.shape[0])]
print(" Z in span:",DomainMatrix.from_Matrix(sp.Matrix.hstack(*[m.reshape(256,1) for m in Mnull])).convert_to(QQ).rank()==DomainMatrix.from_Matrix(sp.Matrix.hstack(*[m.reshape(256,1) for m in Mnull]+[Zh.reshape(256,1)])).convert_to(QQ).rank())
