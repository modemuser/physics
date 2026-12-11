from common import *
import importlib.util, math
spec=importlib.util.spec_from_file_location("lib05","<local-path>"); L=importlib.util.module_from_spec(spec); spec.loader.exec_module(L)
RUNG=[(9,5),(13,8),(18,12),(25,18),(38,30)]
res={}
def circ(X):
    beta=sum(X[(j+1)%3,j] for j in range(3))/3; gamma=sum(X[j,(j+1)%3] for j in range(3))/3
    return X.trace()/3,beta,gamma
Cn=C
for N,h in RUNG:
    pk=L.pocket(N,h)
    B=pk["B"]; G=pk["Gram"]; Gi=pk["Ginv"]; Tn=sp.Matrix(pk["T"])
    Bt=B.T
    A=(Bt.T*Bt).inv()*Bt.T*(Tn*Bt)       # d x d, T B^T = B^T A
    assert Tn*Bt==Bt*A
    assert A.T*G*A==G   # isometry in pocket metric
    d=B.shape[0]
    order=[k for k in range(1,2*h+1) if A**k==sp.eye(d)][0]
    half=(A**(h//2)==-sp.eye(d)) if h%2==0 else False
    Es=sp.zeros(N,8)
    for i in range(8): Es[i,i]=1
    W=B*pk["C"]*Es   # d x 8
    Pc_=[Gi*W*T[a] for a in range(3)]      # coordinates of P_V t_a
    Cmat=sp.Matrix.hstack(*Pc_)            # d x 3
    Sw=Cmat.T*G*Cmat                       # copy Gram 3x3 = S block
    assert Sw==SX[N][:3,:3], (Sw,SX[N][:3,:3])
    Tmx=Cmat.T*G*A*Cmat                    # <p_a, T p_b>
    rank=Sw.rank()
    sym=(Tmx+Tmx.T)/2; anti=(Tmx-Tmx.T)/2
    a_s,b_s,g_s=circ(sym); _,b_a,g_a=circ(anti)
    # circulant coefficient of antisym: beta_anti = mean anti[j+1,j]; c_T = that (anti = c(P-P^-1)): c = beta_anti
    cT=b_a
    # noncirc shares
    def nc(X):
        a_,be,ga=circ(X); Xc=a_*sp.eye(3)+be*Pc+ga*Pc.T; Nn=X-Xc
        return sum(x**2 for x in Xc), sum(x**2 for x in Nn)
    cs_sym=nc(sym); cs_anti=nc(anti)
    # axis of antisym form: n=(A32,A13,A21) (0-based: [2,1],[0,2],[1,0])
    n=sp.Matrix([anti[2,1],anti[0,2],anti[1,0]])
    nn=float(sum(x**2 for x in n))
    cosax = float((n[0]+n[1]+n[2])/ (math.sqrt(nn)*math.sqrt(3))) if nn>0 else None
    tanphi = (cT/b_s) if b_s!=0 else None
    phi = float(sp.atan2(cT,b_s)) if b_s!=0 or cT!=0 else None
    # polar angle for rank 3
    alpha=None; cosop=None
    if rank==3:
        Sn=np.array(Sw.tolist(),dtype=float); w,V=np.linalg.eigh(Sn); Sh=V@np.diag(w**-0.5)@V.T   # orthonormalising: p-basis -> orth coordinates
        Tn_=np.array(Tmx.tolist(),dtype=float)
        Tc=Sh@Tn_@Sh      # compression in orthonormal basis (rows/cols orth)
        U,s,Vt=np.linalg.svd(Tc); R=U@Vt
        if np.linalg.det(R)<0: R=-R   # make rotation (flag)
        alpha=math.acos(max(-1,min(1,(np.trace(R)-1)/2)))
        # axis
        wr,vr=np.linalg.eig(R); ax=np.real(vr[:,np.argmin(abs(wr-1))])
        axcopy=Sh@ax       # back to copy coefficients? p-basis coefficient vector c with orth coords = Sh^-1 c ; use Sw^{-1/2}... orth = Sw^{1/2} c
        Sq=V@np.diag(w**0.5)@V.T; axc=np.linalg.solve(Sq,ax)
        cosaxis=float(np.dot(axc,np.ones(3))/(np.linalg.norm(axc)*math.sqrt(3)))
        sv=s
        Mop=sp.Matrix(Sw).inv()*Tmx; cosop=(Mop.trace()-1)/2
    print("\n== E%d (h=%d) d=%d order T on pocket=%d  half turn T^(h/2)=-1: %s rank of copy block %d"%(N,h,d,order,half,rank))
    print(" Tm =",Tmx.tolist())
    print(" sym: a_T=%s b_T=%s ; anti c_T=%s"%(a_s,b_s,cT))
    print(" noncirc share sym (circ^2, nc^2)",cs_sym," anti",cs_anti)
    print(" axis cos to (1,1,1) of antisym form:",cosax)
    print(" tan phi_T = c_T/b_T =",tanphi," phi_T rad =",phi)
    if rank==3: print(" polar rot angle alpha =",alpha," singular values",sv," axis cos(copy basis, (1,1,1)) =",cosaxis," exact cos from op trace:",cosop,float(cosop))
    res[N]=dict(Tm=str(Tmx.tolist()),aT=str(a_s),bT=str(b_s),cT=str(cT),tanphi=str(tanphi),phi=phi,alpha=alpha,cosax=cosax,order=order,half=bool(half),rank=rank)
json.dump(res,open("partC.json","w"),indent=1)
