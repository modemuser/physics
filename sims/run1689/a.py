import sys; sys.path.insert(0,'<local-path>')
from lib89 import *
R={}
# 0 infrastructure
rng=np.random.default_rng(1); ks=[rng.uniform(-2.5,2.5,3) for _ in range(4)]
R['T1 orth']=float(np.abs(T1@T1.T-np.eye(8)).max())
R['T1 VL T1^T = VR^-1 dev']=float(max(np.abs(T1@VL(k)@T1.T-np.linalg.inv(VR(k))).max() for k in ks))
R['VL at k=0 real orthogonal; imag max']=[float(np.abs(VL(np.zeros(3)).imag).max()),float(np.abs(VR(np.zeros(3)).imag).max()),float(np.abs(T1.imag).max())]
nc=3
# 1a E8 crossing: skew copy matrix
P=cpl(3); K8=P-P.conj().T
R['E8 K8=c(P-P^-1) singular values (c=1)']=np.linalg.svd(K8,compute_uv=False).tolist()
R['E8 3 copies law dev (cos w = cos(m sigma) cos phi)']=law_dev(K8)
conf=np.array([[0,1,1,-1],[-1,0,1,1],[-1,-1,0,-1],[-1,1,-1,0]],dtype=complex)
R['E8 4x4 conference singular values']=np.linalg.svd(conf,compute_uv=False).tolist()
R['E8 4 copies conference law dev']=law_dev(conf)
# X is an involution only after normalising K to unitary: X^2 = swap(T1 T1^T)(x) K^dag K ...
X=Xcross(K8); R['E8: X U0 X vs U0^-1 (K8 not unitary: expected off)']=float(np.abs(X@U0big(ks[0],np.eye(3),np.eye(3))@X-np.linalg.inv(U0big(ks[0],np.eye(3),np.eye(3)))).max())
Ku=K8/np.sqrt(3)
R['E8 K unitary on non-null part? singular vals K8/sqrt3']=np.linalg.svd(Ku,compute_uv=False).tolist()
# 1b E12 same-copy coupling: link-antisymmetric form
Om4=np.array([[np.sign(j-i) for j in range(4)] for i in range(4)],float)
R['Omega4 = sgn(j-i): singular values']=np.linalg.svd(Om4,compute_uv=False).tolist()
R['Omega4 eigenvalues (imag parts)']=np.sort(np.linalg.eigvals(Om4).imag).tolist()
R['(1+sqrt2, sqrt2-1)']=[1+2**.5,2**.5-1]
Z4=np.zeros((4,4))
Ns={'Om+Om (forward,backward same)':np.block([[Om4,Z4],[Z4,Om4]]),'Om,-Om':np.block([[Om4,Z4],[Z4,-Om4]]),'Om forward only':np.block([[Om4,Z4],[Z4,Z4]])}
def Wvar(N,kind):
    iN=1j*N
    return {'T1 iN':T1@iN,'iN T1':iN@T1,'iN (no T1)':iN}[kind]
res={}
kk=np.array([.3,-.5,.9]); m=0.4
vl=lambda k:VL(k)
for nn,N in Ns.items():
    R_={}
    R_['sv N']=np.round(np.linalg.svd(N,compute_uv=False),5).tolist()
    # commutant test: does N commute with V_L(k) for all k ?
    R_['max |[N,V_L(k)]| over 4 random k']=float(max(np.abs(N@VL(k)-VL(k)@N).max() for k in ks))
    for kind in ('T1 iN','iN T1','iN (no T1)'):
        W=Wvar(N,kind); X=swapX(W); U0=U0big(kk,np.eye(1),np.eye(1)) if False else np.block([[VL(kk),np.zeros((8,8))],[np.zeros((8,8)),VR(kk)]])
        w,v=np.linalg.eigh(X); U=(v*np.exp(-1j*m*w))@v.conj().T@U0
        sv=np.linalg.svd(W,compute_uv=False)
        devlaw=cmpset(np.angle(np.linalg.eigvals(U)),pred_phases(kk,m,sv))
        inv_dev=float(np.abs(X@U0@X-np.linalg.inv(U0)).max()/max(1e-12,np.abs(X@X).max()))
        # first-order mass operator at rest: projector onto eigenvalue-1 cluster of U0(0)
        U00=np.block([[VL(np.zeros(3)),np.zeros((8,8))],[np.zeros((8,8)),VR(np.zeros(3))]])
        wv,vv=np.linalg.eig(U00); idx=[i for i in range(16) if abs(wv[i]-1)<1e-8]; Q,_=np.linalg.qr(vv[:,idx])
        mo=Q.conj().T@X@Q; ev=np.linalg.eigvalsh((mo+mo.conj().T)/2)
        # unitary check and herm
        R_[kind]={'sv W':np.round(sv,5).tolist(),'law dev with sigma=sv(W) (k,m fixed)':float(devlaw),'|X U0 X-U0^-1|/|X^2|':inv_dev,
                  'X Hermitian':bool(np.abs(X-X.conj().T).max()<1e-12),'dim +1 cluster':len(idx),'first-order rest mass operator eigenvalues':np.round(ev,5).tolist()}
    res[nn]=R_
R['E12 variants']=res
# the reference: E8-type crossing (N=1) first order rest operator
X=swapX(T1); U00=np.block([[VL(np.zeros(3)),np.zeros((8,8))],[np.zeros((8,8)),VR(np.zeros(3))]])
wv,vv=np.linalg.eig(U00); idx=[i for i in range(16) if abs(wv[i]-1)<1e-8]; Q,_=np.linalg.qr(vv[:,idx]); mo=Q.conj().T@X@Q
R['reference swap(T1): rest first-order eigenvalues']=np.round(np.linalg.eigvalsh((mo+mo.conj().T)/2),5).tolist()
# spectrum of the E12 variant U(k=0) vs m for the best (T1 iN, Om+Om)
def restphases(W,m):
    X=swapX(W); U0=np.block([[VL(np.zeros(3)),np.zeros((8,8))],[np.zeros((8,8)),VR(np.zeros(3))]])
    w,v=np.linalg.eigh(X); U=(v*np.exp(-1j*m*w))@v.conj().T@U0; return np.sort(np.angle(np.linalg.eigvals(U)))
R['rest phases U(k=0), E12 (T1 iN, Om+Om), m=0.1']=np.round(restphases(T1@(1j*Ns['Om+Om (forward,backward same)']),0.1),5).tolist()
R['rest phases U(k=0), E8 swap(T1), m=0.1']=np.round(restphases(T1,0.1),5).tolist()
json.dump(R,open('<local-path>','w'),indent=1,default=str)
print(json.dumps(R,indent=1,default=str)[:6000])
