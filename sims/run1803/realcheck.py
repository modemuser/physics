# real-space 3D pair step (explicit hops) vs exact k-space evolution of a packet, N=64
from packet import *
import json
def tick8_real(psi,G):
    PP=[(I4-1j*G[a])/2 for a in range(3)]; PM=[(I4+1j*G[a])/2 for a in range(3)]
    psi=np.einsum('ij,j...->i...',S8.astype(complex),psi); f=psi[:4]; b=psi[4:]
    def Fa(u,a): return np.roll(np.einsum('ij,j...->i...',PP[a],u),1,axis=a+1)+np.roll(np.einsum('ij,j...->i...',PM[a],u),-1,axis=a+1)
    for a in (0,1,2): f=Fa(f,a)
    for a in (2,1,0): b=Fa(b,a)
    return np.concatenate([b,f],0)
def pair_real(psi,m):
    o=np.concatenate([tick8_real(psi[:8],Lq),tick8_real(psi[8:],Rq)],0)
    return np.cos(m)*o-1j*np.sin(m)*np.einsum('ij,j...->i...',X16,o)
N=64;SIG=6.0;m=0.3;nh=np.ones(3)/np.sqrt(3)
s,_=solve_k0(nh,m,0.5)
P=make_packet(N,SIG,s*nh,nh,m,[N/2-8]*3,+1)
psi=to_real(kspace_state(P,0)); out=[]
T=30
for t in range(1,T+1):
    psi=pair_real(psi,m)
    if t in (1,10,30):
        ex=to_real(kspace_state(P,t)); out.append((t,float(np.abs(psi-ex).max()/np.abs(ex).max()),float((np.abs(psi)**2).sum()/(np.abs(to_real(kspace_state(P,0)))**2).sum())))
        print(out[-1])
json.dump(dict(case='diag m=0.3 f=0.5 N=64 sigma=6',rows=out),open('realcheck.json','w'))
