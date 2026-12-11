import sys, numpy as np
sys.path.insert(0,'<local-path>')
from Bgate import *
from lib88 import Vst
f=sys.argv[1]; d=np.load(f); Pi=d['Pi']; phis=d['phis']; eps=float(d['eps']); K=float(d['K']); N=int(d['N'])
idx=np.array([[a,b] for a in range(8) for b in range(a,8)])
B=[]
for (a,b) in idx:
    v=np.zeros(64)
    if a==b: v[a*8+a]=1
    else: v[a*8+b]=v[b*8+a]=1/np.sqrt(2)
    B.append(v)
B=np.array(B)
U0=Vst(np.zeros(3)); w,V=np.linalg.eigh((U0+U0.T)/2); Vm=V[:,:3]; Pt=Vm@Vm.conj().T
PTT=B@np.kron(Pt,Pt)@B.T
cK=K/2
gates={}
for g in (0.2,0.5,np.pi/2,np.pi): gates['e^{-igX} g=%.3f'%g]=(np.exp(-1j*g)-1)*np.eye(36)
gates['pi meeting 1-2P_TT']=-2*PTT
gates['mu=0.2 e^{i mu P_TT}']=(np.exp(0.2j)-1)*PTT
print(f,'N',N,'eps',eps,'  c*K =',cK)
for name,Dl in gates.items():
    s=smin(Pi,phis,eps,Dl)
    loc=[i for i in range(len(s)) if s[i]<=s[i-1] and s[i]<=s[(i+1)%len(s)]]
    loc=sorted(loc,key=lambda i:s[i])[:5]
    print('%-26s smallest sigma_min dips: %s   (eps=%.2f)'%(name,[(round(float(phis[i]),3),round(float(s[i]),3)) for i in loc],eps))
