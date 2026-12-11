"""spin along x, y and the body diagonal: the moment vector against 2 S / tan m (isotropy check)."""
import numpy as np, json
from lib2186 import *
from kmoment import moment_limit
out=[]
for m in [0.3,0.8]:
    U0=U_b(np.zeros((1,3)),m)[0]; w,V=np.linalg.eig(U0)
    Q,_=np.linalg.qr(V[:,np.abs(w-np.exp(-1j*m))<1e-8])
    for n in ([1,0,0],[0,1,0],[1,1,1],[0.2,-0.5,0.84]):
        n=np.array(n,float); n/=np.linalg.norm(n)
        Jn=Q.conj().T@sum(n[a]*JT[a] for a in range(3))@Q
        ev,ef=np.linalg.eigh((Jn+Jn.conj().T)/2); ref=Q@ef[:,-1]
        M,v0=moment_limit(m,ref)
        mu=np.array([M[1,2]-M[2,1],M[2,0]-M[0,2],M[0,1]-M[1,0]])
        Svec=np.array([np.real(ref.conj()@JT[a]@ref) for a in range(3)])
        row=dict(m=m,n=n.tolist(),S=Svec.tolist(),moment=mu.tolist(),moment_over_2S_cot=(mu*np.tan(m)/(2*Svec.dot(n))).tolist())
        out.append(row); print(m,np.round(n,3),'S',np.round(Svec,6),'mu tan m/(2|S|)',np.round(mu*np.tan(m)/(2*Svec.dot(n)),7))
json.dump(out,open('kmoment_axes.json','w'),indent=1)
