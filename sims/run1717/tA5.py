from lib17 import *
import json
dirs=randdirs(100,3); dirs24=randdirs(24,5)
rng=np.random.default_rng(41)
# sanity: with S=1 hop part is diag(A,B)
k=rng.uniform(-2,2,3); M=I8
for j in range(3): M=Gb((0,1,2)[j],(2,1,0)[j],k)@M
print('hop part = diag(A,B):',abs(M-blockD(k)).max())
res={}
for hops in ((0,1,2),(2,1,0)):
 for label in ('fwd','bwd'):
  for d in range(3):
    f=lambda k:TIIb(k,hops,d,label)
    nm='IIb hops%s %s d%d'%(''.join('xyz'[a] for a in hops),label,d)
    T0=f(np.zeros(3)); 
    P=np.array([np.sort(np.abs(np.angle(np.linalg.eigvals(f(1e-4*dd)))))/1e-4 for dd in dirs])
    sp=[]
    for K in (0.05,0.1,0.2):
        Q=np.array([np.sort(np.abs(np.angle(np.linalg.eigvals(f(K*dd)))))/K for dd in dirs24]); sp.append(100*np.ptp(Q,axis=0).max()/Q.mean())
    # nearest-form counts
    cnt=[]
    for _ in range(100):
        k=rng.uniform(-3,3,3); C=np.prod(np.cos(k/2)); S=np.prod(np.sin(k/2)); ev=np.linalg.eigvals(f(k)); ph=np.abs(np.angle(ev))
        cnt.append((int(sum(abs(np.cos(ph)-(C+S))<1e-9)),int(sum(abs(np.cos(ph)-(C-S))<1e-9)),int(sum(abs(np.cos(ph)-C)<1e-9)),int(sum(abs(abs(ph)-0)<1e-9)),int(sum(abs(abs(ph)-np.pi)<1e-9))))
    print(nm,'k=0 dev',round(abs(T0-I8).max(),15),' |w|/eps mean',np.round(P.mean(0),3),'spread',np.round(np.ptp(P,axis=0),4),' max spread%% over bands at |k|=.05,.1,.2',np.round(sp,2),' counts (C+S,C-S,C,0,pi) sets',set(cnt) if len(set(cnt))<5 else 'many')
    res[nm]=dict(speeds=np.round(P.mean(0),4).tolist(),spread=np.round(np.ptp(P,axis=0),5).tolist(),aniso=sp)
json.dump(res,open('tA5_results.json','w'),indent=1)
