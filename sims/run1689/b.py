import sys; sys.path.insert(0,'<local-path>')
from lib89 import *
from lib54 import nullspace
R={}
dl=D2; M=Mfam(dl); Mb=Mfam(-dl); Rf=np.eye(3)[[0,2,1]].astype(complex)   # reflection 2<->3
lam=np.linalg.eigvalsh(M)
R['M eigenvalues (Brannen check)']=[np.round(lam,6).tolist(),np.round(np.sort(1+np.sqrt(2)*np.cos(dl+2*np.pi*np.arange(3)/3)),6).tolist()]
Ms=sum(sides(dl)); R['sum of three events == M']=float(np.abs(Ms-M).max())
R['events are involutions H^2=1 (max dev over sides)']=float(max(np.abs(h@h-np.eye(3)).max() for h in sides(dl)))
R['M^T = Mbar = M(-delta) = R M R']=[float(np.abs(M.T-Mb).max()),float(np.abs(M.conj()-Mb).max()),float(np.abs(Rf@M@Rf-Mb).max())]
R['reversed orientation of all events = M(-delta)']=float(np.abs(sum(sides(dl,rev=True))-Mb).max())
def rep(K,name,gL=None,gR=None,nt=3):
    sv=np.sort(np.linalg.svd(K,compute_uv=False)); 
    r={'singular values':np.round(sv,6).tolist(),'law dev':law_dev(K,gL,gR,nt)}
    if sv[0]>1e-9: r['ratios']=[round(sv[1]/sv[0],3),round(sv[2]/sv[1],3)]
    r['Q (m=sigma, sqrt m = sqrt sigma)']=Qkoide(sv) if sv.min()>1e-12 else None
    R[name]=r; return r
ref=np.sort(np.abs(lam)**2); R['guide Koide singular values lam^2']=np.round(ref,5).tolist()
rep(M,'(alpha) crossing copy part = M')
rep(M@M,'(beta, T1-transport of dressing) K = M_R M_L^dag = M M')
rep(Mb@M,'(beta, C-transport, plain W=1) K = Mbar M')
rep(Rf@Mb@Rf@M,'(beta, C twisted by R) K = (R Mbar R) M')
P=cpl(3); K8=P-P.conj().T
rep(M@K8@M,'(E8 skew dressed) K = M K8 M')
rep(M@K8,'(E8 skew, one side) K = M K8')
rep(np.eye(3),'(E12 same-copy, bare) K = 1')
rep(M@M,'(E12 same-copy dressed) K = M 1 M')
# ---- covariance of the dressing: build Y_L,Y_R and the antiunitary C on the walk
ks=[np.random.default_rng(3).uniform(-2.5,2.5,3) for _ in range(5)]
rngk=np.random.default_rng(7); ks=[rngk.uniform(-2.5,2.5,3) for _ in range(5)]
NL,_=nullspace([VL(k) for k in ks],[VR(-k) for k in ks],True)
NR,_=nullspace([VR(k) for k in ks],[VL(-k) for k in ks],True)
R['antilinear intertwiner dims (L->R(-k), R->L(-k))']=[len(NL),len(NR)]
def unit(X):
    u,s,vh=np.linalg.svd(X); return u@vh
YL=unit(NL[0]); YR=unit(NR[0])
def Cmap(W):
    # C = [[0,YR],[YL,0]] (x) W  composed with complex conjugation: returns (matrix A, antilinear) so that C psi = A conj(psi)
    nc=W.shape[0]
    Z=np.zeros((8*nc,8*nc),complex)
    return np.block([[Z,np.kron(YR,W)],[np.kron(YL,W),Z]])
def Cconj(A,O): return A@O.conj()@np.linalg.inv(A)   # C O C^-1 for antilinear C psi = A conj(psi)
nc=3
Ac=Cmap(np.eye(nc)); k0=ks[0]
U0=U0big(k0,np.eye(nc),np.eye(nc)); U0m=U0big(-k0,np.eye(nc),np.eye(nc))
R['C U0(k) C^-1 = U0(-k) dev (plain W=1)']=float(np.abs(Cconj(Ac,U0)-U0m).max())
def Ccheck(K,W,label):
    A=Cmap(W); X=Xcross(K)
    cx=Cconj(A,X)
    # try crossing operator sign: C X C^-1 = -X needed
    R['C-covariance of crossing: '+label]={'C X C^-1 = -X dev':float(np.abs(cx+X).max()),'C X C^-1 = +X dev':float(np.abs(cx-X).max())}
Ccheck(np.eye(3),np.eye(3),'K=1, W=1')
Ccheck(M@M,np.eye(3),'K=M M, W=1 (plain C)')
Ccheck(M@M,Rf,'K=M M, W=R (C twisted by the copy reflection)')
Ccheck(Mb@M,np.eye(3),'K=Mbar M, W=1')
Ccheck(Mb@M,Rf,'K=Mbar M, W=R')
Ccheck(K8,np.eye(3),'K=P-P^-1, W=1')
Ccheck(K8,Rf,'K=P-P^-1, W=R')
Ccheck(M,np.eye(3),'K=M, W=1'); Ccheck(M,Rf,'K=M, W=R')
# --- involution condition with the free tick dressed by family unitaries g (T1 route vs C route)
a=0.3
gL=expm(-1j*a*M)
for lab,gR in (('T1 route: gR=gL^-1',np.linalg.inv(gL)),('C route: gR=conj(gL)',gL.conj()),('same: gR=gL',gL)):
    U0g=U0big(k0,gL,gR); X=Xcross(np.eye(3))
    R['involution X U0 X = U0^-1 with K=1, family-dressed free tick, '+lab]=float(np.abs(X@U0g@X-np.linalg.inv(U0g)).max())
    # does the tick still give a cos law: compute rest phases
    Uk=Um(np.zeros(3),0.2,X,U0big(np.zeros(3),gL,gR)); R['rest phases (sector sorted) K=1,m=0.2, '+lab]=np.round(np.sort(np.angle(np.linalg.eigvals(Uk))),4).tolist()
# the hands relation for the family factor: K g_L^-1 K^dag = g_R needed for K unitary
# --- link-block (thirds orientation) dressing: forward links order x,y,z (+), backward z,y,x (-)
Pf=np.diag([1]*4+[0]*4).astype(float); Pb=np.eye(8)-Pf
D=np.kron(Pf,M)+np.kron(Pb,Mb)
def crossing_from_dress(DL,DR):
    # [R,L] block = DR (T1 (x) 1) DL^dag
    W=DR@np.kron(T1,np.eye(3))@DL.conj().T; return W
def rest_report(W,name,m=0.05):
    X=swapX(W); U0z=U0big(np.zeros(3),np.eye(3),np.eye(3))
    w,v=np.linalg.eigh(X); U=(v*np.exp(-1j*m*w))@v.conj().T@U0z
    ph=np.sort(np.abs(np.angle(np.linalg.eigvals(U))))
    sv=np.linalg.svd(W,compute_uv=False)
    # law deviation at a random k with sigma = sv(W) (valid only if K commutes with V and tensor)
    k=ks[1]; mm=0.3; w,v=np.linalg.eigh(X); Uk=(v*np.exp(-1j*mm*w))@v.conj().T@U0big(k,np.eye(3),np.eye(3))
    dev=cmpset(np.angle(np.linalg.eigvals(Uk)),pred_phases(k,mm,sv))
    # first-order rest masses: projector on +1 cluster
    U00=U0z; wv,vv=np.linalg.eig(U00); idx=[i for i in range(48) if abs(wv[i]-1)<1e-8]; Q,_=np.linalg.qr(vv[:,idx]); mo=Q.conj().T@X@Q
    ev=np.sort(np.abs(np.linalg.eigvalsh((mo+mo.conj().T)/2)))
    R[name]={'sv of crossing':np.round(np.unique(np.round(np.sort(sv),5)),5).tolist(),'law dev (sigma=sv(W))':float(dev),'first-order rest mass op |eigs| in +1 cluster':np.unique(np.round(ev,4)).tolist()}
Tc=np.kron(T1,np.eye(3))
rest_report(np.kron(T1,M@M),'tensor T1 (x) M M (reference)')
rest_report(crossing_from_dress(D,D),'thirds-orientation dressing, D=Pf(x)M+Pb(x)Mbar same on both hands (link-block sense)')
Dr=Tc@D@Tc.T
rest_report(crossing_from_dress(D,Dr),'thirds-orientation dressing, D_R = T1 image of D_L')
D2c=np.kron(np.eye(8),M)
rest_report(crossing_from_dress(D2c,np.kron(np.eye(8),Mb)),'link-blind dressing, C image (M_R = Mbar)')
# E12: link antisymmetric N tensor copy-part
Om4=np.array([[np.sign(j-i) for j in range(4)] for i in range(4)],float); Z4=np.zeros((4,4)); N=np.block([[Om4,Z4],[Z4,Om4]])
rest_report(np.kron(T1@(1j*N),M@M),'E12 same-copy meeting (link Omega) x dressed copies M M')
# --- (gamma) family events in the free tick: the thirds each carry an event of two between copies
Hs=sides(dl); Uf=Hs[2]@Hs[1]@Hs[0]
ev=np.linalg.eigvals(Uf); th=np.angle(ev)
R['ordered product H31 H23 H12: unitary dev, det, eigenphases']=[float(np.abs(Uf.conj().T@Uf-np.eye(3)).max()),str(np.round(np.linalg.det(Uf),6)),np.sort(th).tolist()]
R['ordered product: M-independent? |Uf| singular values']=np.linalg.svd(Uf,compute_uv=False).tolist()
for d_ in (0,dl,2*np.pi/30,np.pi/12,0.5):
    u=np.sort(np.angle(np.linalg.eigvals(np.linalg.multi_dot([event(2,0,d_),event(1,2,d_),event(0,1,d_)]))))
    R['eigenphases of H31H23H12 at delta=%.4f'%d_]=np.round(u,5).tolist()
def Vfam(k,Uf_):
    k=np.asarray(k,float); A=L57.Astar(k); B=L57.Arev(k)
    Z=np.zeros((8,8)) 
    from scipy.linalg import block_diag
    Mx=np.block([[np.kron(A,Uf_),np.zeros((12,12))],[np.zeros((12,12)),np.kron(B,Uf_.conj().T)]]) if False else None
    n=Uf_.shape[0]
    Ab=np.kron(A,Uf_); Bb=np.kron(B,Uf_.conj().T)
    blk=np.block([[Ab,np.zeros_like(Ab)],[np.zeros_like(Bb),Bb]])
    return np.kron(L57.Rev,np.eye(n))@blk@np.kron(L57.S8,np.eye(n))
# note: A,B are 4x4 blocks; kron over (link-in-block, copy) ordering is (link,copy) for 8-link space with block structure [fwd4,bwd4]
def Vfam8(k,Uf_):
    n=Uf_.shape[0]; k=np.asarray(k,float); A=L57.Astar(k); B=L57.Arev(k)
    Ab=np.kron(A,Uf_); Bb=np.kron(B,Uf_.conj().T); Z=np.zeros_like(Ab)
    return np.kron(L57.Rev,np.eye(n))@np.block([[Ab,Z],[Z,Bb]])@np.kron(L57.S8,np.eye(n))
V0=Vfam8(np.zeros(3),Uf); w0=np.sort(np.angle(np.linalg.eigvals(V0)))
R['family events in the thirds: free tick V(k=0) eigenphases (24)']=np.round(w0,5).tolist()
# per-family-sector: Vnu(0,theta)
rest={}
for t in th:
    from lib import Vnu
    ph=np.sort(np.angle(np.linalg.eigvals(Vnu(np.zeros(3),t))))
    rest[round(float(t),5)]=np.round(ph,5).tolist()
R['Vnu(k=0,theta_n) eigenphases for the three eigenphases theta_n of H31H23H12']=rest
json.dump(R,open('<local-path>','w'),indent=1,default=str)
for k_,v in R.items(): print(k_,':',v)
