import numpy as np, sympy as sp, json, itertools, random
from math import log, sqrt
OUT={}
def cartan(N):
    A=np.zeros((N,N),dtype=object)
    for i in range(N): A[i,i]=2
    def e(a,b): A[a-1,b-1]=-1; A[b-1,a-1]=-1
    e(1,3); e(2,4)
    for i in range(3,N): e(i,i+1)
    return A
def refl(A,i):
    N=len(A); S=np.eye(N,dtype=object)
    for j in range(N): S[i-1,j]-=A[i-1,j]   # x -> x - (A x)_i e_i  => row i: x_i - (Ax)_i
    return S
def turn(N):
    A=cartan(N)
    Fn=[2,3]+list(range(5,N+1,2)); Gn=[1,4]+list(range(6,N+1,2))
    # node colouring: 1:G,3:F,4:G,2:F,5:F,6:G,7:F,... check bipartite
    for a in range(N):
        for b in range(N):
            if A[a,b]==-1:
                assert ((a+1) in Fn)!=((b+1) in Fn),(a+1,b+1)
    F=np.eye(N,dtype=object)
    for i in Fn: F=F.dot(refl(A,i))
    Gm=np.eye(N,dtype=object)
    for i in Gn: Gm=Gm.dot(refl(A,i))
    return A,Gm.dot(F)
def mat(A): return sp.Matrix(A.tolist())
def perp_basis(A,N):
    A8=sp.Matrix(A[:8,:].tolist())
    ns=A8.nullspace()
    B=[]
    for v in ns:
        den=sp.ilcm(*[sp.Rational(x).q for x in v]); B.append([int(x*den) for x in v])
    return B

import fractions
def direction(N,x0,K=80):
    A,T=turn(N); As=mat(A); Tm=np.array(mat(T).tolist(),dtype=object)
    A8=sp.Matrix(A[:8,:8].tolist()); A8i=A8.inv()
    B=perp_basis(A,N); Bm=sp.Matrix(B).T; P=Bm.T*As*Bm
    best=None
    for c in itertools.product(range(-3,4),repeat=len(B)):
        if not any(c): continue
        cv=sp.Matrix(c); n=(cv.T*P*cv)[0]
        if n<0 and (best is None or n>best[0]): best=(n,c)
    wn,wc=best; w=Bm*sp.Matrix(wc)
    xk=np.array(x0,dtype=object); vecs=[]
    for k in range(K+1):
        Ax=A.dot(xk); c=A8i*sp.Matrix([int(Ax[i]) for i in range(8)])
        e=c
        pv=sp.Matrix([int(a) for a in xk])-sp.Matrix(list(c)+[0]*(N-8))
        vecs.append((e,pv)); xk=Tm.dot(xk)
    def sp_ip(u,v):
        e1,p1=u; e2,p2=v
        ee=(e1.T*A8*e2)[0]
        pp=(p1.T*As*p2)[0]-((p1.T*As*w)[0]*(p2.T*As*w)[0])/wn
        return float(ee+pp)
    out=[]
    for k in (20,40,60,79):
        a=vecs[k]; b=vecs[k+1]
        out.append((k,sp_ip(a,b)/ (sp_ip(a,a)*sp_ip(b,b))**0.5))
    # also angle between k and k+10
    out10=[(k,sp_ip(vecs[k],vecs[k+10])/(sp_ip(vecs[k],vecs[k])*sp_ip(vecs[k+10],vecs[k+10]))**0.5) for k in (20,40,60,70)]
    return out,out10
for N in (10,11,12):
    v=[0]*N; v[0]=1
    print("E%d spatial direction cosine between x_k and x_{k+1}:"%N,direction(N,v))
