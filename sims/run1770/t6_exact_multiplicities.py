# EXACT (sympy rational arithmetic): multiplicities and labels at rational points c_a=cos(k_a/2), s_a=sin(k_a/2)
import sympy as sp
from tick import L,R,Rev,S8,K
def M(a): return sp.Matrix(a.astype(int).tolist())
Lm=[M(x) for x in L]; Rm=[M(x) for x in R]
Zm=sp.zeros(4); E4=sp.eye(4)
def D(X,Y=None):
    Y=X if Y is None else Y
    return sp.Matrix(sp.BlockMatrix([[X,Zm],[Zm,Y]]))
Rv=sp.Matrix(sp.BlockMatrix([[Zm,E4],[E4,Zm]])); S=sp.ones(8,8)/4-sp.eye(8)
def Vs(cs):
    F=[cs[a][0]*E4-cs[a][1]*Lm[a] for a in range(3)]
    return Rv*D(F[2]*F[1]*F[0],F[0]*F[1]*F[2])*S
def nul(A): return 8-A.rank()
pts={"3/5,4/5":(sp.Rational(3,5),sp.Rational(4,5)),"5/13,12/13":(sp.Rational(5,13),sp.Rational(12,13)),"8/17,15/17":(sp.Rational(8,17),sp.Rational(15,17))}
one=(1,0)
cases=lambda p:{"generic (p,p2,p3 different)":None,"axis x":(p,one,one),"face diag xy":(p,p,one),"body diag":(p,p,p)}
p1,p2,p3=pts["3/5,4/5"],pts["5/13,12/13"],pts["8/17,15/17"]
allc={"generic":(p1,p2,p3),"axis x":(p1,one,one),"face diag xy":(p1,p1,one),"face (p,q)":(p1,p2,one),"body diag":(p1,p1,p1)}
for name,cs in allc.items():
    V=Vs(cs); W=V+V.T; n=sp.Integer(1)
    C=cs[0][0]*cs[1][0]*cs[2][0]; Pi=sp.Integer(1)
    for a in range(3): Pi*=(cs[a][0]**2-cs[a][1]**2)
    I8=sp.eye(8)
    assert (V*V.T-I8).is_zero_matrix
    Ann=(V*V-I8)*(W-2*C*I8)*(W*W-2*(1+Pi)*I8); assert Ann.is_zero_matrix
    nV1=nul(V-I8); nVm1=nul(V+I8); nOm=nul(W-2*C*I8); nTh=nul(W*W-2*(1+Pi)*I8)
    N=(W*W-2*(1+Pi)*I8).nullspace(); Nm=sp.Matrix.hstack(*N)
    s8ok=((S+I8)*Nm).is_zero_matrix if Nm.shape[1] else None
    N2=(W-2*C*I8).nullspace(); Nw=sp.Matrix.hstack(*N2)
    s8om=((S+I8)*Nw).is_zero_matrix if Nw.shape[1] else None
    revc=(Rv*V-V*Rv).is_zero_matrix
    Rcomm=[(D(Rm[b])*V-V*D(Rm[b])).is_zero_matrix for b in range(3)]
    # Rev=-1 sector projector
    P=(I8-Rv)/2
    RcommP=[((D(Rm[b])*V-V*D(Rm[b]))*P).is_zero_matrix for b in range(3)]
    print(f"{name:14s} C={C} Pi={Pi} cos(2th)=Pi cos(om)=C | dim ker(V-1)={nV1} (V+1)={nVm1} ker(W-2C)={nOm} ker(W^2-2(1+Pi))={nTh} | S8=-1 on theta-bands:{s8ok} on omega band:{s8om} | [Rev,V]=0:{revc} | [R_xyz,V]=0:{Rcomm} | [R_xyz,V]P(Rev=-1)=0:{RcommP}")

print("\n-- do the right turns D2(R_b) preserve the band eigenspaces? (exact)")
def inv(Bm,O): 
    return (sp.Matrix.hstack(Bm,O*Bm).rank()==Bm.shape[1])
I8=sp.eye(8)
for name,cs in allc.items():
    V=Vs(cs); W=V+V.T
    C=cs[0][0]*cs[1][0]*cs[2][0]; Pi=sp.Integer(1)
    for a in range(3): Pi*=(cs[a][0]**2-cs[a][1]**2)
    Nth=sp.Matrix.hstack(*(W*W-2*(1+Pi)*I8).nullspace()); Nom=sp.Matrix.hstack(*(W-2*C*I8).nullspace())
    # split theta space into +2cos(th) and -2cos(th) sectors using Rev-parity? use W sign through sqrt: do over algebraic: test the union
    res=[]
    for b in range(3):
        res.append((inv(Nth,D(Rm[b])),inv(Nom,D(Rm[b]))))
    print(f"{name:14s} (theta-space invariant, omega-space invariant) under R_x,R_y,R_z: {res}")
