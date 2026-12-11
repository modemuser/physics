from lib96 import *
from t3d import bands
import json
rng=np.random.default_rng(7)
G=np.diag(np.r_[np.ones(8),-np.ones(8)]).astype(complex)
dev1=[];dev2=[];dev3=[];n=0;fails=[]
for _ in range(60):
    k=rng.uniform(-2.5,2.5,3); m=rng.uniform(0.05,1.2); U=lambda q: Um(q,m)
    for ph,Q in bands(U,k):
        w=abs(ph); s=np.sin(m)/np.sin(w)
        bx=np.linalg.eigvalsh(Q.conj().T@X1@Q); gx=np.linalg.eigvalsh(Q.conj().T@G@Q)
        # per state in the band: take band-diagonal values (assume bx,gx simultaneously diagonal when degenerate-free); use traces average abs
        e1=max(abs(g**2+s**2-1) for g in gx)
        e2=max(abs(abs(b)-abs(np.tan(m)/np.tan(w))) for b in bx)
        dev1.append(e1); dev2.append(e2); n+=1
        if e1>1e-6 or e2>1e-6: fails.append((float(w),float(m),k.tolist(),float(e1),float(e2),int(Q.shape[1])))
print('bands tested',n,'max dev gamma5^2+s^2-1:',max(dev1),' max dev |<X1>|-|tan m/tan w|:',max(dev2),' fails',len(fails))
for f in fails[:12]: print(f)
json.dump(dict(n=n,dev1=max(dev1),dev2=max(dev2),nfails=len(fails),fails=fails[:30]),open('res3e.json','w'),indent=1)
