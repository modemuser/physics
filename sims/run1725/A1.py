# A1: plane-wave composite h_ab = e_a(k1) e_b(k2): transverse? traceless? helicity? frequency, phase velocity
from lib25 import *
import json
out={}
rows=[]
for nm,d in (('z',[0,0,1]),('110',[1,1,0]),('111',[1,1,1]),('123',[1,2,3])):
    n=np.array(d,float); n/=np.linalg.norm(n)
    S2=np.kron(sn(n),np.eye(3))+np.kron(np.eye(3),sn(n))     # helicity operator on e_a e_b (rank-2 tensors as 9-vectors)
    for K in (0.1,0.2,0.4,0.8):
        for z in (0.5,0.3,0.1):
            k1=z*K*n; k2=(1-z)*K*n
            e1,p1,v1=pol(k1); e2,p2,v2=pol(k2)
            h=np.outer(e1,e2); hs=(h+h.T)/2
            nh=np.linalg.norm(hs)
            # transverse: n_a h_ab ; trace ; helicity expectation of the symmetric tensor ; weight of 8-vectors in triplet
            tr=abs(np.trace(hs))/nh; lon=np.linalg.norm(n@hs)/nh
            vec=hs.reshape(9); hel=(vec.conj()@S2@vec).real/np.vdot(vec,vec).real
            # asymmetric part (antisymmetric) weight
            asym=np.linalg.norm(h-h.T)/np.linalg.norm(h)/np.sqrt(2)
            hel1=(e1.conj()@sn(n)@e1).real/np.vdot(e1,e1).real
            # frequency: tick phase of qm = -(pi-theta); the product at two ticks per... use theta sum
            Esum=th(k1)+th(k2); cK=K/2; os=oms(K*n)
            # fold check of phases: p1+p2 + 2pi = theta sum
            ph=np.angle(np.exp(1j*(p1+p2)))   # = theta1+theta2-2pi folded
            rows.append(dict(dir=nm,K=K,z=z,w1=float(np.vdot(e1,e1).real),hel_single=float(hel1),hel_h=float(hel),trace=float(tr),longit=float(lon),asym=float(asym),
                             vph_over_c=float(Esum/cK),phase_fold_over_cK=float(ph/cK),omega_s_over_cK=float(os/cK),resid_over_SK3=None,
                             E_minus_oms=float(Esum-os)))
S={'z':0,'110':.25,'111':1/3,'123':.25}
for r in rows:
    s=S[r['dir']]
    r['resid_over_SK3']=None if s==0 else r['E_minus_oms']/(s*r['K']**3)
    r['pred_over_SK3']=-(r['z']-.5)**2/4   # series: -(S K^3/4)(z-1/2)^2
json.dump(rows,open(__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/A1.json','w'),indent=1)
for r in rows:
    if r['K'] in (0.2,0.8): print(r['dir'],r['K'],r['z'],'w=%.4f hel1=%.4f helh=%.4f tr=%.1e lon=%.1e asym=%.1e vph/c=%.6f  w-w_s=%.2e (r/SK3=%s, pred %.4f)'%(r['w1'],r['hel_single'],r['hel_h'],r['trace'],r['longit'],r['asym'],r['vph_over_c'],r['E_minus_oms'],None if r['resid_over_SK3'] is None else '%.4f'%r['resid_over_SK3'],r['pred_over_SK3']))
