from pairlib import *
from sympy.polys.matrices import DomainMatrix
from sympy import QQ
import pickle
raw=pickle.load(open('comm_cos0.pkl','rb'))
B=[sp.Matrix([[sp.Rational(x) for x in r] for r in b]) for b in raw]
Uc=coeffs(U); es=list(Uc)
W0e=[-K*Uc[e] for e in es]     # W at m=pi/2 coefficient matrices; W(eps) = W0 + eps*U + O(eps^2)
# 1. norm of [Q,U(k)], Q = M(Rx,Rx) -- also over all unit (Frobenius-normalised) elements of A
def D2(X,Y): return blk(X,Y)
U08=Rev*S8
def Mcos0(Q1,Q2):
    A=S8*D2(Q1,Q2)*S8
    return sp.Matrix(sp.BlockMatrix([[A,sp.zeros(8,8)],[sp.zeros(8,8),T1*U08*A*U08.T*T1.T]]))
Q=Mcos0(Rq[0],Rq[0])
Cm=(Q*U-U*Q).applyfunc(sp.expand)
fro2=sp.expand((Cm*Cm.T).trace())
_,r=sp.reduced(fro2,[c[a]**2+s[a]**2-1 for a in range(3)],*c,*s); print("||[Q,U(k)]||_F^2 (Q=M(Rx,Rx), ||Q||_F^2=16) =",sp.factor(r))
print(" nonzero commutator:", Cm!=sp.zeros(16,16))
# numeric over k: range of ||[Q,U]||_op and F
Qn=np.array(Q.tolist(),float); rng=np.random.default_rng(1769)
vals=[]
for _ in range(200):
    k=rng.uniform(-np.pi,np.pi,3); Un=num(U,k); Cn=Qn@Un-Un@Qn
    vals.append((np.linalg.norm(Cn,'fro'),np.linalg.norm(Cn,2)))
vals=np.array(vals); print("numeric over 200 k: Frobenius min/max %.4f %.4f ; operator-norm min/max %.4f %.4f"%(vals[:,0].min(),vals[:,0].max(),vals[:,1].min(),vals[:,1].max()))
# first order existence: unknown Q1 (256) and Q0 = sum a_i B_i (8): [Q1,W0_e] + [Q0,U_e] = 0 for all e (monomials independent)
I=sp.eye(16)
def adm(M): return sp.kronecker_product(I,M.T)-sp.kronecker_product(M,I)   # vec([X,M]) = (kron(I,M^T)-kron(M,I)) vec X
rowsA=[]; rowsB=[]
for e,W0 in zip(es,W0e):
    rowsA.append(adm(W0))
    # [Q0,U_e] = -[U_e,Q0]; linear in a_i: column i = vec([B_i,U_e])
    rowsB.append(sp.Matrix.hstack(*[ (B[i]*Uc[e]-Uc[e]*B[i]).reshape(256,1) for i in range(8)]))
Msys=sp.Matrix.hstack(sp.Matrix.vstack(*rowsA),sp.Matrix.vstack(*rowsB))
dm=DomainMatrix.from_Matrix(Msys).convert_to(QQ); ns=dm.nullspace().to_Matrix()
print("first-order system nullspace dim (Q1 in A gives 8 trivial):",ns.shape[0])
# project on a-part: which Q0 admit a Q1
a_part=sp.Matrix([[ns[i,256+j] for j in range(8)] for i in range(ns.shape[0])])
print("rank of the set of admissible Q0 coordinates:",a_part.rank())
# Same, for ε^2: deformation to second order not needed
# also: time-reverse check, the actual obstruction: least-squares residual for Q0=M(Rx,Rx)
Mn=np.array(Msys.tolist(),float); 
a=np.zeros(8); 
Aco=np.array(sp.Matrix.vstack(*rowsA).tolist(),float)
bvec=-np.array(sp.Matrix.vstack(*[ (Q*Uc[e]-Uc[e]*Q).reshape(256,1) for e in es]).tolist(),float).ravel()
x,res,rk,sv=np.linalg.lstsq(Aco,bvec,rcond=None)
print("best Q1 for Q0=M(Rx,Rx): residual %.4f relative to ||b|| %.4f"%(np.linalg.norm(Aco@x-bvec),np.linalg.norm(bvec)))
