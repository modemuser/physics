# EXACT (sympy, rational point c=3/5,s=4/5 i.e. p=k_x/2 with cos p=3/5, sin p=4/5) band table on the x axis
import sympy as sp
from tick import L,R,Rev,S8,K
import numpy as np
Rp=[R[2],R[0],R[1]]
I=sp.I
def M(a): return sp.Matrix(sp.nsimplify(a,rational=True))
c,s=sp.Rational(3,5),sp.Rational(4,5)
Lm=[M(x) for x in L]
Fx=c*sp.eye(4)-s*Lm[0]; F=Fx  # y,z axes: c=1,s=0
Zm=sp.zeros(4); E4=sp.eye(4)
def D(X,Y=None):
    Y=X if Y is None else Y
    return sp.Matrix(sp.BlockMatrix([[X,Zm],[Zm,Y]]))
Rv=sp.Matrix(sp.BlockMatrix([[Zm,E4],[E4,Zm]]))
S=sp.ones(8,8)/4-sp.eye(8)
V=Rv*D(F,F)*S   # A=B=Fx at axis x
Kx=M(K[1]); Rvm=Rv
Sx=D((Lm[0]-M(Rp[0]))/2)   # diag spin about x (R'_x = R_z)
Hel=I*Sx                    # helicity operator iS_x (hermitian, eigenvalues 0,+-1)
Jx=I*Rv*D(Lm[0])            # i*J0_x : "left helicity" (spin-1/2 units x2)
SL=I*D(Lm[0])/2; SR=-I*D(M(Rp[0]))/2   # left and right spin about x (SL+SR=Hel)
print("check V orth", (V*V.T-sp.eye(8)).is_zero_matrix)
lam=[1,-1,(3+4*I)/5,(3-4*I)/5,-(3+4*I)/5,-(3-4*I)/5]
names=["+1","-1","e^{+ip}","e^{-ip}","-e^{+ip}","-e^{-ip}"]
for l,n in zip(lam,names):
    ns=(V-l*sp.eye(8)).nullspace()
    B=sp.Matrix.hstack(*ns)
    # orthonormalise not needed for eigenvalues of commuting ops: solve op*B = B*m
    dim=len(ns)
    out=[]
    for nm,O in [("Rev",Rv),("S8",S),("Kx",Kx),("Hel=iSx",Hel),("iLx/2",SL),("iR'x/2",SR)]:
        m=sp.simplify((B.H*B).inv()*B.H*O*B)
        # is the space invariant?
        inv=sp.simplify(O*B-B*m).is_zero_matrix
        ev=m.eigenvals() if inv else "not invariant"
        out.append(f"{nm}:{ev}")
    print(n,"dim",dim,"|"," ".join(out))
