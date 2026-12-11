from pairlib import *
import pickle
exec(open('q5.py').read().split("# 1. norm")[0])
def D2(X,Y): return blk(X,Y)
U08=Rev*S8
def Mcos0(Q1,Q2):
    A=S8*D2(Q1,Q2)*S8
    return sp.Matrix(sp.BlockMatrix([[A,sp.zeros(8,8)],[sp.zeros(8,8),T1*U08*A*U08.T*T1.T]]))
# admissible Q0 (first order): from q5 system
I=sp.eye(16)
def adm(M): return sp.kronecker_product(I,M.T)-sp.kronecker_product(M,I)
rowsA=[];rowsB=[]
for e,W0 in zip(es,W0e):
    rowsA.append(adm(W0)); rowsB.append(sp.Matrix.hstack(*[(B[i]*Uc[e]-Uc[e]*B[i]).reshape(256,1) for i in range(8)]))
from sympy.polys.matrices import DomainMatrix
from sympy import QQ
Msys=sp.Matrix.hstack(sp.Matrix.vstack(*rowsA),sp.Matrix.vstack(*rowsB))
ns=DomainMatrix.from_Matrix(Msys).convert_to(QQ).nullspace().to_Matrix()
for i in range(ns.shape[0]):
    a_=ns[i,256:]
    if any(a_): 
        Q0=sum((a_[j]*B[j] for j in range(8)),sp.zeros(16,16)); print("admissible Q0 == multiple of identity:", Q0==Q0[0,0]*sp.eye(16))
# quadratic form of the breaking over A: G_ij = tr([B_i,U]^T [B_j,U]) at random rational half-angle points
pts=[(sp.Rational(3,5),sp.Rational(4,5)),(sp.Rational(5,13),sp.Rational(12,13)),(sp.Rational(8,17),sp.Rational(15,17)),(1,0),(0,1)]
import itertools
import random
for t in range(4):
    sub={}
    for a in range(3):
        p=random.choice(pts); sub[c[a]]=p[0]; sub[s[a]]=p[1]
    Un=U.subs(sub)
    G=sp.Matrix(8,8,lambda i,j: ((B[i]*Un-Un*B[i]).T*(B[j]*Un-Un*B[j])).trace())
    print("G at a point: rank",G.rank()," eigen(G) sorted vs Gram of A (tr B_i^T B_j):")
    Gr=sp.Matrix(8,8,lambda i,j:(B[i].T*B[j]).trace())
    ev=(Gr.inv()*G).eigenvals(); print("  generalized eigenvalues of G wrt Gram:",ev)
# rank of [Q,U] for Q=M(Rx,Rx) at a point
Q=Mcos0(Rq[0],Rq[0]); Un=U.subs({c[0]:sp.Rational(3,5),s[0]:sp.Rational(4,5),c[1]:sp.Rational(5,13),s[1]:sp.Rational(12,13),c[2]:1,s[2]:0})
Cm=Q*Un-Un*Q; print("rank [Q,U] at point:",Cm.rank()); 
print("[Q,U] singular^2 eig:",(Cm.T*Cm).eigenvals())
