"""run1646 part E: frozen share of various bodies (k-space projector onto the six flat bands of the 8-link net, L=64 torus). Writes resE.json"""
import os; os.environ['OMP_NUM_THREADS']='2'
import numpy as np, json
V=np.array([(1,0,0),(0,1,0),(0,0,1),(-1,-1,-1),(-1,0,0),(0,-1,0),(0,0,-1),(1,1,1)])
REV=np.array([(l+4)%8 for l in range(8)]); J=np.ones((8,8))/8
EPS=np.array([(1,1,1),(1,-1,-1),(-1,1,-1)])
L=64
q1=2*np.pi*np.fft.fftfreq(L); QQ=np.array(np.meshgrid(q1,q1,q1,indexing='ij')).reshape(3,-1).T
n=QQ.shape[0]; S=2*J-np.eye(8)   # massless S = P_t - P_s  (J/8*2 -1)
U=np.zeros((n,8,8),complex)
for l in range(8): U[:,REV[l],:]=np.exp(-1j*(QQ@V[l].astype(float)))[:,None]*S[l,:][None,:]
lam,Vv=np.linalg.eig(U)
fro=(np.abs(lam-1)<1e-6)|(np.abs(lam+1)<1e-6)
B=Vv*fro[:,None,:]; Gm=np.einsum('nli,nlj->nij',B.conj(),B); Gp=np.linalg.pinv(Gm,hermitian=True,rcond=1e-9)
Pf=np.einsum('nli,nij,nmj->nlm',B,Gp,B.conj())
print('trace Pf mean',np.trace(Pf,axis1=1,axis2=2).real.mean())
g=np.indices((L,L,L)); g=np.where(g>L//2,g-L,g)
pos=(g[0][...,None]*EPS[0]+g[1][...,None]*EPS[1]+g[2][...,None]*EPS[2])/2.0
def share(psi):
    F=np.fft.fftn(psi,axes=(0,1,2)).reshape(-1,8)
    return float(np.einsum('nl,nlm,nm->n',F.conj(),Pf,F).real.sum()/(np.abs(F)**2).sum())
out={}
for sigma in (2.0,4.0):
    env=np.exp(-(pos**2).sum(-1)/(4*sigma**2))
    for kind,vec in (('forward',np.r_[np.ones(4),np.zeros(4)]),('backward',np.r_[np.zeros(4),np.ones(4)]),('uniform',np.ones(8)),('antisym w',np.r_[np.ones(4),-np.ones(4)]),
                     ('one link',np.r_[1.0,np.zeros(7)])):
        psi=env[...,None]*vec
        out[f'{kind}_sigma{sigma}']=share(psi)
        print(kind,sigma,out[f'{kind}_sigma{sigma}'],flush=True)
# single link at one place
psi=np.zeros((L,L,L,8),complex); psi[0,0,0,0]=1; out['one link, one place']=share(psi)
psi=np.zeros((L,L,L,8),complex); psi[0,0,0,:]=1; out['uniform, one place']=share(psi)
psi=np.zeros((L,L,L,8),complex); psi[0,0,0,0:4]=1; out['forward, one place']=share(psi)
print(out)
json.dump(out,open('<local-path>','w'),indent=1)
