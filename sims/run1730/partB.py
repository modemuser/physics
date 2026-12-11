import sys; sys.path.insert(0,"<local-path>")
from lib import *
from sympy.matrices.normalforms import smith_normal_form
from sympy import ZZ
import json
C=Matrix(C8)
T,orb,h=day(C8,TH8)
print("== B1: Smith normal form of C G_k (invariant factors), k=8..45")
snf_out={}
for k in range(8,46):
    Gk=G([orb[j%30] for j in range(k)],8)
    M=C*Gk
    S=smith_normal_form(M,domain=ZZ)
    d=[abs(int(S[i,i])) for i in range(8)]
    vp=abs(M.det())
    assert sp.prod(d)==vp
    snf_out[k]=d
    print(k, "Vp=",vp, "invariant factors:",d)
json.dump(snf_out,open("snf.json","w"))
# is SNF of the link matrix itself trivial?
Lk=Matrix([list(orb[j%30]) for j in range(20)])
print("SNF of 20x8 link matrix: ", [abs(int(smith_normal_form(Lk,domain=ZZ)[i,i])) for i in range(8)])
print("== B2: eigenvectors of pencil (B_r vs A): are they in Coxeter planes?")
# Coxeter plane decomposition: eigenvectors of T (c) in C^8 with eigenvalue zeta^m ; real planes P_m (m=1,7,11,13)
import numpy as np
Tn=np.array(T.tolist(),dtype=float)
w,V=np.linalg.eig(Tn)
ang=np.angle(w)/(2*np.pi/30)
planes={}
for m in (1,7,11,13):
    idx=[i for i in range(8) if abs(ang[i]-m)<1e-6 or abs(ang[i]+m)<1e-6]
    X=np.hstack([V[:,i:i+1] for i in idx]); Q,_=np.linalg.qr(np.hstack([X.real,X.imag]))
    # real 2-plane
    U,S,Vt=np.linalg.svd(np.hstack([X.real,X.imag]),full_matrices=False)
    planes[m]=U[:,:2]
L=orb[:15]; A=G(L,8); An=np.array(A.tolist(),dtype=float)
Cn=np.array(C8,dtype=float)
# planes orthogonal w.r.t. C? check P_m are C-orthogonal
for r in (5,11,13,10,6):
    Br=G(L[:r],8); Bn=np.array(Br.tolist(),dtype=float)
    # generalized eigenproblem Bn v = lam An v
    lam,vec=np.linalg.eig(np.linalg.solve(An,Bn))
    lam=lam.real
    order=np.argsort(lam)
    print(f"r={r}: lambda",np.round(lam[order],5))
    for i in order:
        v=vec[:,i].real
        # fraction of C-norm in each plane, using projection w.r.t. C-orthogonality: coefficients by solving
        Pm=np.hstack([planes[m] for m in (1,7,11,13)])
        coef=np.linalg.solve(Pm,v)
        nrm=[ (coef[2*a:2*a+2]@(Pm[:,2*a:2*a+2].T@Cn@Pm[:,2*a:2*a+2])@coef[2*a:2*a+2]) for a in range(4)]
        nrm=np.array(nrm)/sum(nrm)
        print("   lam=%.4f  weight in planes m=1,7,11,13: %s"%(lam[i],np.round(nrm,3)))
