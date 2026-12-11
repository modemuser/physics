import sys, io, contextlib, numpy as np, itertools, json
from scipy.linalg import expm
sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>')
with contextlib.redirect_stdout(io.StringIO()):
    from lib2 import VL,VR,T1,T2
    import lib as L57
np.set_printoptions(precision=5,suppress=True,linewidth=170)
cmpset=L57.cmpset; fl=L57.fl; order8=L57.order
D2=2/9
def cpl(nc=3):
    return np.roll(np.eye(nc),1,axis=0).astype(complex)   # P|c>=|c+1>
def Mfam(delta,nc=3):
    P=cpl(nc); u=np.exp(1j*delta)
    return np.eye(nc)+(u*P+np.conj(u)*P.conj().T)/np.sqrt(2)
def event(i,j,delta,nc=3):
    """event of two on pair (i->j): H[j,i]=u, H[i,j]=ubar, diag (1/sqrt2,-1/sqrt2), identity on the rest"""
    u=np.exp(1j*delta); H=np.eye(nc,dtype=complex)
    H[i,i]=1/np.sqrt(2); H[j,j]=-1/np.sqrt(2); H[j,i]=u/np.sqrt(2); H[i,j]=np.conj(u)/np.sqrt(2)
    return H
def sides(delta,nc=3,rev=False):
    out=[]
    for i in range(nc):
        j=(i+1)%nc
        out.append(event(j,i,delta,nc) if rev else event(i,j,delta,nc))
    return out
def swapX(W):
    n=W.shape[0]; Z=np.zeros_like(W)
    return np.block([[Z,W.conj().T],[W,Z]])
def U0big(k,gL,gR):
    a=np.kron(VL(k),gL); b=np.kron(VR(k),gR); Z=np.zeros_like(a)
    return np.block([[a,Z],[Z,b]])
def Xcross(Kx): return swapX(np.kron(T1,Kx))
def Um(k,m,X,U0): 
    w,v=np.linalg.eigh(X); return (v*np.exp(-1j*m*w))@v.conj().T@U0
def pred_phases(k,m,sig):
    ph=np.angle(np.linalg.eigvals(VL(k))); out=[]
    for s in sig:
        for p in ph:
            w=np.arccos(np.clip(np.cos(m*s)*np.cos(p),-1,1)); out+= [w,-w]
    return np.array(out)
def law_dev(Kx,gL=None,gR=None,nt=3,seed=0):
    nc=Kx.shape[0]; gL=np.eye(nc) if gL is None else gL; gR=np.eye(nc) if gR is None else gR
    rng=np.random.default_rng(seed); sig=np.linalg.svd(Kx,compute_uv=False); dev=0
    for _ in range(nt):
        k=rng.uniform(-2.5,2.5,3); m=rng.uniform(0.1,0.9)
        U=Um(k,m,Xcross(Kx),U0big(k,gL,gR)); assert np.abs(U.conj().T@U-np.eye(len(U))).max()<1e-9
        dev=max(dev,cmpset(np.angle(np.linalg.eigvals(U)),pred_phases(k,m,sig)))
    return float(dev)
def Qkoide(m):
    m=np.sort(np.abs(m)); return float(m.sum()/np.sqrt(m).sum()**2)
GUIDE=np.array([0.00163,0.3367,5.662])
