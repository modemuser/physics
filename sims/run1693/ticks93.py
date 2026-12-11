import sys; sys.path.insert(0,'<local-path>')
from lib93 import *
from sect import *
import json
rng=np.random.default_rng(1693)
R={}
def real(Mc): return np.block([[Mc.real,-Mc.imag],[Mc.imag,Mc.real]])
LR=[real(1j*g) for g in G5]                      # Cl(0,5) on R^8 (= C^4 realified)
Li=[sum(v*LR[A] for A,v in enumerate(np.r_[s[i],1/np.sqrt(5)])) for i in range(5)]
def tick_gen(Af,n,u,mode='T2'):
    w=np.concatenate([u,u])/np.sqrt(2); S=2*np.outer(w,w.conj())-np.eye(2*n); Rev=np.kron(np.array([[0,1],[1,0]]),np.eye(n))
    def U(k):
        k=np.asarray(k,float); A=Af(k); B=Af(-k).conj().T if mode=='T2' else A.conj().T
        Z0=np.zeros((n,n)); return Rev@np.block([[A,Z0],[Z0,B]])@S
    return U,S
al=1/np.sqrt(5)
def C2R(alpha):
    def A(k):
        M=np.eye(8)
        for i in range(5): M=expm(-alpha*(s[i]@k)*Li[i])@M
        return M
    return A
def Wax(lam):
    def A(k):
        M=np.eye(8)
        for a in range(4): M=expm(-lam*k[a]*LR[a])@M
        return M
    return A
def C2c(alpha):
    def A(k):
        M=np.eye(4,dtype=complex)
        for i in range(5): M=expm(1j*alpha*(s[i]@k)*Gam[i])@M
        return M
    return A
def short(r): return {k:(round(v,4) if isinstance(v,float) else v) for k,v in r.items() if k!='speed_mean_sorted'}
def ana(U,S,n,label=''):
    ks=[rng.uniform(-1.2,1.2,4) for _ in range(5)]
    r={}
    r['unitary']=float(max(np.abs(U(k).conj().T@U(k)-np.eye(2*n)).max() for k in ks))
    r['T2_err']=float(max(np.abs(S@U(-k)@S@U(k)-np.eye(2*n)).max() for k in ks))
    r['pair_vs_net_err']=float(max(max(min(abs(np.linalg.eigvals(U(k))-np.exp(1j*sg*omnet(k*al*np.sqrt(5) if False else k)))) for sg in(1,-1)) for k in ks))
    r['even_err']=float(max(mind(ph(U(k)),ph(U(-k))) for k in ks))
    sp=speeds(U,D4)
    r['n_states']=2*n; r['n_flat(speed<0.02)']=int((sp[0]<0.02).sum()); r['n_moving']=int((sp[0]>=0.02).sum())
    mv=[row[row>=0.02] for row in sp]
    r['speed_values']=np.unique(np.round(np.concatenate(mv),3)).tolist()
    return r
