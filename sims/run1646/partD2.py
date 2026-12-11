"""run1646 part D2: the bounce needs BOTH a mobile and a frozen part. Body = envelope x (cos phi u + sin phi w); w = forward minus backward vector (almost entirely frozen at k != 0).
Live bounce rate m = mean_t sum_x |dF_x| against 2 nu/pi, and the frozen share of the initial state. Writes resD2.json"""
import os; os.environ['OMP_NUM_THREADS']='2'
import numpy as np, json, sys
sys.argv=['x']
exec(open('<local-path>').read().split('OUT={}')[0])      # step, run-style helpers, pos
# projector
J=np.ones((8,8))/8; S0=2*J-np.eye(8)
q1=2*np.pi*np.fft.fftfreq(L); QQ=np.array(np.meshgrid(q1,q1,q1,indexing='ij')).reshape(3,-1).T; n=QQ.shape[0]
U=np.zeros((n,8,8),complex)
for l in range(8): U[:,REV[l],:]=np.exp(-1j*(QQ@V[l].astype(float)))[:,None]*S0[l,:][None,:]
lam,Vv=np.linalg.eig(U); fro=(np.abs(lam-1)<1e-6)|(np.abs(lam+1)<1e-6)
B=Vv*fro[:,None,:]; Gm=np.einsum('nli,nlj->nij',B.conj(),B); Gp=np.linalg.pinv(Gm,hermitian=True,rcond=1e-9)
Pf=np.einsum('nli,nij,nmj->nlm',B,Gp,B.conj())
def share(psi):
    F=np.fft.fftn(psi,axes=(0,1,2)).reshape(-1,8)
    return float(np.einsum('nl,nlm,nm->n',F.conj(),Pf,F).real.sum()/(np.abs(F)**2).sum())
u=np.ones(8)/np.sqrt(8); w=np.r_[np.ones(4),-np.ones(4)]/np.sqrt(8)
OUT={}
for sigma in (4.0,):
  env=np.exp(-(pos**2).sum(-1)/(4*sigma**2))
  for nu in (0.3,0.8):
    for phi in (0.0,np.pi/16,np.pi/8,3*np.pi/16,np.pi/4,3*np.pi/8,np.pi/2):
        psi=env[...,None]*(np.cos(phi)*u+np.sin(phi)*w)
        psi=psi.astype(complex); psi/=np.sqrt((np.abs(psi)**2).sum())
        f=share(psi)
        mbar=np.zeros((L,L,L))
        p=psi.copy()
        for t in range(40):
            p,dF=step(p,nu); mbar+=np.abs(dF)
        m=float(mbar.sum()/40)
        OUT[f'nu{nu}_phi{phi:.4f}']=dict(frozen_share=f,m=m,m_over_2nu_pi=m/(2*nu/np.pi),pred_amp=abs(np.sin(2*phi)),pred_from_f=2*np.sqrt(f*(1-f)))
        print(nu,round(phi,3),OUT[f'nu{nu}_phi{phi:.4f}'],flush=True)
json.dump(OUT,open('<local-path>','w'),indent=1)
