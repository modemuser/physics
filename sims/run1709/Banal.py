import sys, numpy as np
sys.path.insert(0,'<local-path>')
from Bgate import *
from lib88 import Vst
f=sys.argv[1]; d=np.load(f); Pi=d['Pi']; phis=d['phis']; eps=float(d['eps']); K=float(d['K']); N=int(d['N'])
walker='vstar' if 'vstar' in f else 'net'
idx=np.array([[a,b] for a in range(8) for b in range(a,8)])
B=[]
for (a,b) in idx:
    v=np.zeros(64)
    if a==b: v[a*8+a]=1
    else: v[a*8+b]=v[b*8+a]=1/np.sqrt(2)
    B.append(v)
B=np.array(B)
# triplet projector of V*(0) (eigenvalue -1 sector, rank 3)
U0=Vst(np.zeros(3)); w,V=np.linalg.eigh((U0+U0.T)/2); Vm=V[:,:3]; Pt=Vm@Vm.conj().T
PTT=B@np.kron(Pt,Pt)@B.T
print(f,'N',N,'K',K,'eps',eps,'rank P_TT',round(np.trace(PTT).real,3))
dphi=phis[1]-phis[0]
rho0=rho(Pi,phis,eps,np.zeros((36,36)))
print('free: total density integrates to',np.sum(rho0)*dphi,'(should be 36)')
cK=K/2; wsK=2*np.arccos(np.prod(np.cos(np.array([0,0,K])/2))**0)  # placeholder
gates={}
for g in (0.2,0.5,np.pi/2,np.pi): gates['e^{-igX}, g=%.3f'%g]=(np.exp(-1j*g)-1)*np.eye(36)
gates['e^{+igX} g=0.2 (other sign)']=(np.exp(1j*0.2)-1)*np.eye(36)
gates['pi meeting 1-2P_TT']=-2*PTT
gates['mu=0.2 meeting e^{i mu P_TT}']=(np.exp(0.2j)-1)*PTT
for name,Dl in gates.items():
    r=rho(Pi,phis,eps,Dl); dr=r-rho0
    top=np.argsort(-np.abs(dr))[:5]
    print('%-34s sum rho=%.3f  |drho| max %.2f at phi=%s'%(name,np.sum(r)*dphi,np.abs(dr).max(),np.round(phis[top],3).tolist()))
    # peaks of dr relative to free peak height: print dr near cK
    near=[(round(float(phis[i]),3),round(float(dr[i]),2)) for i in range(len(phis)) if abs(phis[i]-cK)<0.25 or abs(phis[i]+cK)<0.25]
    print('     near +-cK:',near)
