import sys; sys.path.insert(0,'<local-path>')
from lib93 import *
import json
rng=np.random.default_rng(11)
def tick_gen(Af,n,u,mode='T2',sign=1):
    # coin: reflection about w=(u,u)/sqrt2 (plus sign=-1 for chirality-minus choice)
    w=np.concatenate([u,u])/np.sqrt(2); S=2*np.outer(w,w.conj())-np.eye(2*n)
    Rev=np.kron(np.array([[0,1],[1,0]]),np.eye(n))
    def U(k):
        k=np.asarray(k,float); A=Af(k)
        B=Af(-k).conj().T if mode=='T2' else A.conj().T if mode=='T1' else Af(-k)
        Z0=np.zeros((n,n))
        return Rev@np.block([[A,Z0],[Z0,B]])@S
    return U,S
def C2(alpha,order=(0,1,2,3,4)):
    def A(k):
        M=np.eye(4,dtype=complex)
        for i in order: M=expm(1j*alpha*(s[i]@k)*Gam[i])@M
        return M
    return A
u=np.array([1,0,0,0],complex)   # gamma5 = Z(x)Z: |00> has +1
print('g5 u',G5[4]@u)
def ana(U,S,n,rng):
    ks=[rng.uniform(-1.2,1.2,4) for _ in range(5)]
    r={}
    r['unitary']=max(np.abs(U(k).conj().T@U(k)-np.eye(2*n)).max() for k in ks)
    r['T2_err']=max(np.abs(S@U(-k)@S@U(k)-np.eye(2*n)).max() for k in ks)
    r['pair_err_net']=max(max(min(abs(np.linalg.eigvals(U(k))-np.exp(1j*sg*omnet(k)))) for sg in (1,-1)) for k in ks)
    r['even_err']=max(mind(ph(U(k)),ph(U(-k))) for k in ks)
    sp=speeds(U,D4)
    r['n_flat']=int((sp[0]<0.02).sum()); r['speed_sets']=[np.unique(np.round(row[row>=0.02],3)).tolist() for row in sp[:6]]
    return {k:(round(float(v),4) if not isinstance(v,(list,int)) else v) for k,v in r.items()}
for alpha in (1.0,0.5,1/np.sqrt(5)):
  for mode in ('T2','T1'):
    U,S=tick_gen(C2(alpha),4,u,mode); print('C2 alpha=%.3f %s'%(alpha,mode),json.dumps(ana(U,S,4,rng)))
