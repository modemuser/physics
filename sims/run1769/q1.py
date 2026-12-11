from pairlib import *
from sympy.polys.matrices import DomainMatrix
from sympy import QQ
import pickle
Uc=coeffs(U)
KU={e:(K*Uc[e]) for e in Uc}   # W = -K U at m=pi/2
def commutant(mats):
    # X M - M X = 0 for each M; unknown X (16x16) vec row-major index 16*i+j
    rows=[]
    I=sp.eye(16)
    for M in mats:
        A=sp.kronecker_product(I,M.T)-sp.kronecker_product(M,I)  # vec(XM)=kron(I,M^T)vec X (row-major), vec(MX)=kron(M,I)vec X
        rows.append(A)
    A=sp.Matrix.vstack(*rows)
    dm=DomainMatrix.from_Matrix(A).convert_to(QQ)
    ns=dm.nullspace().to_Matrix()
    return [ns[i,:].reshape(16,16) for i in range(ns.shape[0])]
for dim_k in [1,2,3]:
    pass
N=commutant(list(KU.values()))
print("exact commutant dim at m=pi/2, all k (8 coefficient matrices):",len(N))
pickle.dump([ [list(map(str,B.tolist()[i])) for i in range(16)] for B in N],open('comm_cos0.pkl','wb'))
# also sin m=0 and generic check
N0=commutant(list(Uc.values())); print("m=0 (W=U): dim",len(N0))
# generic m: commutator with cos m*U_e - sin m*K U_e ; take tan m = 1/3 style: cos=4/5 sin=3/5 exact
cm,sm=sp.Rational(4,5),sp.Rational(3,5)
Ng=commutant([cm*Uc[e]-sm*K*Uc[e] for e in Uc]); print("generic m (cos 4/5, sin 3/5): dim",len(Ng))
# cos m =1/3-ish with sin=2sqrt2/3 irrational: use rational point cos=5/13 sin=12/13
Ng=commutant([sp.Rational(5,13)*Uc[e]-sp.Rational(12,13)*K*Uc[e] for e in Uc]); print("cos 5/13: dim",len(Ng))
