# spin content: helicity of left turns per band; right U(1) charge; H^2 form of the quaternionic line
from lib14 import *
import json
rng=np.random.default_rng(7); out={}; one=np.array([1.,0,0,0])
def hel(k,S,khat):
    V=tick(k,S); w,Z=np.linalg.eig(V); Lk=sum(khat[a]*L3[a] for a in range(3)); H=np.zeros((8,8),complex)
    Hf=np.zeros((8,8),complex); Hf[:4,:4]=1j*Lk/2; Hb=np.zeros((8,8),complex); Hb[4:,4:]=1j*Lk/2
    rows=[]
    for i in range(8):
        v=Z[:,i]; v=v/np.linalg.norm(v); 
        wf=np.vdot(v[:4],v[:4]).real; rows.append((float(np.angle(w[i])),round(wf,3),round((np.vdot(v,Hf@v)).real,3),round((np.vdot(v,Hb@v)).real,3)))
    return sorted(rows)
for nm,k in [('k=0.4 x',np.array([.4,0,0])),('k=0.4 (1,1,1)/sqrt3',0.4*np.ones(3)/np.sqrt(3))]:
    kh=k/np.linalg.norm(k)
    out['V* '+nm+' (phase, weight on f block, <h_f>, <h_b>)']=hel(k,coin(None,u=one),kh)
    out["V'_n=y "+nm]=hel(k,coin(np.array([0,1.,0]),u=one),kh)
json.dump(out,open('t5_results.json','w'),indent=1,default=float)
for a,b in out.items():
    print(a)
    for r in b: print('   ',r)
