"""run1646 part A: E1 (the walk at rest: what carries nu) and E4 (frozen weight, the defect body). 8-link S_th walk on the BCC net
(primitive indices; links +e1,+e2,+e3,-(1,1,1) and reverses), S_th = e^{-i th} P_t - e^{+i th} P_s, P_t = J/8.
Writes <local-path>"""
import os; os.environ['OMP_NUM_THREADS']='2'
import numpy as np, json, time
OD='<local-path>'
V=np.array([(1,0,0),(0,1,0),(0,0,1),(-1,-1,-1),(-1,0,0),(0,-1,0),(0,0,-1),(1,1,1)])
REV=np.array([(l+4)%8 for l in range(8)])
J=np.ones((8,8))/8
def Sth(th): return np.exp(-1j*th)*J-np.exp(1j*th)*(np.eye(8)-J)
def bloch(q,th):
    S=Sth(th); U=np.zeros((8,8),complex)
    for l in range(8): U[REV[l],:]=np.exp(-1j*np.dot(q,V[l]))*S[l,:]
    return U
OUT={}
# ---------------- E1: rest spectrum, the beat
u=np.ones(8)/np.sqrt(8)
E1={}
for th in (0.05,0.1,0.3,0.6,1.0,np.pi/2):
    U=bloch(np.zeros(3),th)
    lam,Vv=np.linalg.eig(U)
    ph=np.sort(np.round(np.angle(lam)/th,6))
    # the mobile pair at k=0: eigenvectors with nonzero place amount (overlap with u)
    ov=np.abs(Vv.conj().T@u)**2
    mob=np.where(ov>1e-9)[0]
    # beat: state (u + v)/sqrt2 with v the other mobile vector (the one orthogonal to u among the pair, if degenerate-free)
    # time-part share s(t) = |<u|psi_t>|^2 for the superposition of the two mobile eigenvectors with equal weight
    # find the two mobile eigenvectors: u itself is an eigenvector (U u = e^{-i th} u); the partner is an eigenvector of eigenvalue e^{+i th} orthogonal to u
    Uu=U@u; selfph=np.angle(np.vdot(u,Uu))
    # partner: eigenvalue e^{+i th} eigenvectors; the one that U^t maps with ... use the antisymmetric-under-reversal vectors
    # build candidates: antisymmetric under reversal, zero sum: dimension 4; eigenvalue +e^{i th}
    sym_ok = np.allclose(U@u, np.exp(-1j*th)*u)
    # superposition (u + w)/sqrt2 with w = the antisymmetric vector with the largest sensitivity at small k: take w = (+1 on links 0..3, -1 on 4..7)/sqrt8 (forward minus backward)
    w=np.concatenate([np.ones(4),-np.ones(4)])/np.sqrt(8)
    Uw=U@w
    w_is_eig=np.allclose(Uw,np.exp(1j*th)*w)
    psi=(u+w)/np.sqrt(2)
    sh=[]
    for t in range(0,41):
        sh.append(float(abs(np.vdot(u,psi))**2)); psi=U@psi
    sh=np.array(sh)
    # fit frequency: share = (1+cos(Omega t))/2 -> Omega from FFT peak / direct fit
    ts=np.arange(41)
    best=min(np.linspace(0.01,3.0,3000),key=lambda Om: np.sum((sh-(1+np.cos(Om*ts))/2)**2))
    E1[f'{th:.4f}']=dict(eig_phases_over_th=list(map(float,ph)),u_eig=bool(sym_ok),w_is_eig=bool(w_is_eig),self_phase=float(selfph),Omega_fit=float(best),Omega_over_th=float(best/th),share0=float(sh[0]),share_min=float(sh.min()))
OUT['E1_rest']=E1
# time-part / fwd-bwd shares of the positive-energy rest band state vs th and k: mixing of the band eigenvector at small k
def band_vec(q,th):
    U=bloch(q,th); lam,Vv=np.linalg.eig(U)
    ov=np.abs(Vv.conj().T@u)**2
    j=ov.argmax(); v=Vv[:,j]; return v/np.linalg.norm(v)
E1b={}
for th in (0.1,0.3,1.0):
    row=[]
    for kk in (0.0,0.05,0.1,0.2,0.4):
        q=np.array([kk,0.0,0.0]) # primitive momentum
        v=band_vec(q,th)
        pt=abs(np.vdot(u,v))**2
        fb=float(np.real(np.vdot(v,np.concatenate([np.ones(4),-np.ones(4)])*v)))
        row.append(dict(k=kk,time_share=float(pt),fwd_minus_bwd=fb))
    E1b[f'{th}']=row
OUT['E1_band_shares']=E1b
print('E1',json.dumps(E1,indent=0)[:1500])
print('E1b',E1b)

# ---------------- E4: defect body, real space BCC torus
L=64
idx=np.arange(L)
def step(psi,th_arr):
    # scatter with S_th (uniform vector projection)
    tot=psi.sum(-1,keepdims=True)/8       # P_t psi coefficient (psi.u/sqrt8)... P_t psi = mean * ones
    pt=np.broadcast_to(tot,psi.shape)
    out=np.exp(-1j*th_arr)[...,None]*pt-np.exp(1j*th_arr)[...,None]*(psi-pt)
    new=np.empty_like(psi)
    for l in range(8):
        new[...,REV[l]]=np.roll(out[...,l],shift=tuple(V[l]),axis=(0,1,2))
    return new
# projector onto frozen bands of the massless net via k-space eig
q1=2*np.pi*np.fft.fftfreq(L)
QQ=np.array(np.meshgrid(q1,q1,q1,indexing='ij')).reshape(3,-1).T
t0=time.time()
def Pfrozen_blocks():
    n=QQ.shape[0]
    U=np.zeros((n,8,8),complex)
    S=Sth(0.0)
    for l in range(8):
        U[:,REV[l],:]=np.exp(-1j*(QQ@V[l].astype(float)))[:,None]*S[l,:][None,:]
    lam,Vv=np.linalg.eig(U)
    fro=(np.abs(lam-1)<1e-6)|(np.abs(lam+1)<1e-6)
    return lam,Vv,fro
lam,Vv,fro=Pfrozen_blocks()
# frozen projector per k as (n,8,8): P = sum_j v_j v_j^H over frozen bands (bands are orthogonal at generic k; the flat eigenspace is 3+3, orthonormalise within each eigenspace by QR)
n=QQ.shape[0]
Pf=np.zeros((n,8,8),complex)
for sgn in (1,-1):
    msk=np.abs(lam-sgn)<1e-6
    # Vv columns for each k with msk true; orthonormalise via projector from SVD of selected columns
    for kidx in range(0,0):
        pass
# vectorised: build masked matrix B = Vv * msk (columns zeroed), P = B (B^H B)^+ B^H via pinv on Gram
B=Vv*(fro[:,None,:])
Gm=np.einsum('nli,nlj->nij',B.conj(),B)
Gp=np.linalg.pinv(Gm,hermitian=True,rcond=1e-9)
Pf=np.einsum('nli,nij,nmj->nlm',B,Gp,B.conj())
print('frozen projector built',time.time()-t0,'trace mean',np.trace(Pf,axis1=1,axis2=2).real.mean())
OUT['trace_Pf_mean']=float(np.trace(Pf,axis1=1,axis2=2).real.mean())
def frozen_share(psi):
    F=np.fft.fftn(psi,axes=(0,1,2)).reshape(-1,8)
    fz=np.einsum('nl,nlm,nm->n',F.conj(),Pf,F).real.sum()
    tot=(np.abs(F)**2).sum()
    return float(fz/tot)
def run_defect(th,start,T=64,tag=''):
    th_arr=np.zeros((L,L,L)); th_arr[0,0,0]=th
    psi=np.zeros((L,L,L,8),complex)
    if start=='uniform': psi[0,0,0,:]=1/np.sqrt(8)
    elif start=='link': psi[0,0,0,0]=1.0
    elif start=='mobileunif':   # uniform vector at origin, as a wave with place amount, projected... plain u at origin
        psi[0,0,0,:]=1/np.sqrt(8)
    psi0=psi.copy()
    # graph distance: primitive coordinate distance via min over torus: use Chebyshev-ish |n|_inf and also the BCC graph distance (nn = 8 links): d_graph = max(|n1|,|n2|,|n3|, |n1+n2+n3|... ) ; use ball of radius R by physical distance
    g=np.indices((L,L,L)); g=np.where(g>L//2,g-L,g)
    S3=np.array([(1,1,1),(1,-1,-1),(-1,1,-1)])/2.0
    pos=g[0][...,None]*S3[0]+g[1][...,None]*S3[1]+g[2][...,None]*S3[2]
    rr=np.linalg.norm(pos,axis=-1)
    res=dict(t=[],w_in_1p5=[],w_origin=[],amp=[],fro=[])
    for t in range(T+1):
        if t%8==0 or t==T:
            w=(np.abs(psi)**2).sum(-1)
            res['t'].append(t); res['w_in_1p5'].append(float(w[rr<1.5].sum())); res['w_origin'].append(float(w[0,0,0]))
            res['amp'].append(complex(np.vdot(psi0.ravel(),psi.ravel())).__repr__())
            res['fro'].append(frozen_share(psi))
        psi=step(psi,th_arr)
    res['norm']=float((np.abs(psi)**2).sum())
    return res
E4={}
for start in ('uniform','link'):
    for th in (0.1,0.3,0.6,1.0,np.pi/2):
        t1=time.time()
        r=run_defect(th,start)
        E4[f'{start}_{th:.4f}']=r
        print(start,round(th,3),'t',r['t'][-1],'w1.5',[round(x,4) for x in r['w_in_1p5']],'fro',[round(x,4) for x in r['fro']],'norm',r['norm'],round(time.time()-t1,1),flush=True)
# reference: th = 0 (massless net, no defect) for the same starts
for start in ('uniform','link'):
    r=run_defect(0.0,start); E4[f'{start}_0']=r
    print(start,'0','w1.5',[round(x,4) for x in r['w_in_1p5']],'fro',[round(x,4) for x in r['fro']],flush=True)
OUT['E4']=E4
json.dump(OUT,open(OD+'resA.json','w'),indent=1,default=str)
