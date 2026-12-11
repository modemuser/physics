import numpy as np, sympy as sp
Lx=np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]],float)
Ly=np.array([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]],float)
Lz=np.array([[0,0,0,-1],[0,0,-1,0],[0,1,0,0],[1,0,0,0]],float)
Rx=np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,1],[0,0,-1,0]],float)
Ry=np.array([[0,0,-1,0],[0,0,0,-1],[1,0,0,0],[0,1,0,0]],float)
Rz=np.array([[0,0,0,-1],[0,0,1,0],[0,-1,0,0],[1,0,0,0]],float)
L=[Lx,Ly,Lz]; R=[Rx,Ry,Rz]
Z=np.zeros((4,4)); I4=np.eye(4)
def D2(X,Y=None):
    Y=X if Y is None else Y
    return np.block([[X,Z],[Z,Y]])
Rev=np.block([[Z,I4],[I4,Z]])
S8=np.ones((8,8))/4-np.eye(8)
def Vs(k):
    c=np.cos(np.array(k)/2); s=np.sin(np.array(k)/2)
    F=[c[a]*I4-s[a]*L[a] for a in range(3)]
    A=F[2]@F[1]@F[0]; B=F[0]@F[1]@F[2]
    return Rev@D2(A,B)@S8
# sympy version
def Vs_sym(kx,ky,kz):
    Lm=[sp.Matrix(m.astype(int)) for m in L]
    c=[sp.cos(k/2) for k in (kx,ky,kz)]; s=[sp.sin(k/2) for k in (kx,ky,kz)]
    F=[c[a]*sp.eye(4)-s[a]*Lm[a] for a in range(3)]
    A=F[2]*F[1]*F[0]; B=F[0]*F[1]*F[2]
    Zm=sp.zeros(4); Rv=sp.Matrix(sp.BlockMatrix([[Zm,sp.eye(4)],[sp.eye(4),Zm]]))
    D=sp.Matrix(sp.BlockMatrix([[A,Zm],[Zm,B]]))
    S=sp.ones(8,8)/4-sp.eye(8)
    return Rv*D*S
# operators
Gl=[D2(L[a]) for a in range(3)]     # left turn on both blocks (no Rev)
Gr=[D2(R[a]) for a in range(3)]
Jl=[Rev@D2(L[a]) for a in range(3)] # J0
Jr=[Rev@D2(R[a]) for a in range(3)]
def klein(sig):
    P=np.zeros((4,4))
    for j in range(4): P[sig[j],j]=1
    return D2(P)
# Klein-4: (01)(23),(02)(13),(03)(12)
K=[klein([1,0,3,2]),klein([2,3,0,1]),klein([3,2,1,0])]
# right-multiplication triple matched to the left one through the all-ones link vector w1:
w1=np.ones(4)
Mrot=np.array([np.linalg.lstsq(np.array([R[b]@w1 for b in range(3)]).T,L[a]@w1,rcond=None)[0] for a in range(3)])
Rp=[sum(Mrot[a,b]*R[b] for b in range(3)) for a in range(3)]   # R'_a w1 = L_a w1
Sdiag=[D2((L[a]-Rp[a])/2) for a in range(3)]   # diagonal (conjugation) spin: kills w1
Cas=-(Sdiag[0]@Sdiag[0]+Sdiag[1]@Sdiag[1]+Sdiag[2]@Sdiag[2])
