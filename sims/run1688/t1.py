import sys, json
sys.path.insert(0,'<local-path>')
from lib56 import *
rng=np.random.default_rng(0)
def phi(k,s):  # published walk, c=cos(k/2)
    k=np.asarray(k); c=np.cos(k/2); sn=np.sin(k/2)
    return np.arccos(np.clip(np.prod(c)-s*np.prod(sn),-1,1))
res={}
def err(f,g,n=500,sc=2.5):
    m=0
    for _ in range(n):
        k=rng.uniform(-sc,sc,3); m=max(m,abs(f(k)-g(k)))
    return m
res['oms=2theta(k/2)']=err(lambda k:omnet(k),lambda k:2*theta(k/2))
res['theta=oms(2k)/2']=err(lambda k:theta(k),lambda k:omnet(2*k)/2)
res['oms=phi+(k/2)+phi-(k/2)']=err(lambda k:omnet(k),lambda k:phi(k/2,1)+phi(k/2,-1))
res['oms=phi+(k)+phi-(k)']=err(lambda k:omnet(k),lambda k:phi(k,1)+phi(k,-1))
res['2theta=phi+(k)+phi-(k)']=err(lambda k:2*theta(k),lambda k:phi(k,1)+phi(k,-1))
res['oms=(phi+(k)+phi-(k))/2']=err(lambda k:omnet(k),lambda k:(phi(k,1)+phi(k,-1))/2)
res['cos oms=(cos phi+ + cos phi-)/2']=err(lambda k:np.cos(omnet(k)),lambda k:(np.cos(phi(k,1))+np.cos(phi(k,-1)))/2)
# scaling of mismatch of candidate with k
for c in [0.4,0.2,0.1,0.05]:
    k=c*np.array([1,.7,-.4])
    res['scaling c=%g'%c]=[omnet(k)-(phi(k/2,1)+phi(k/2,-1)), omnet(k)-(phi(k,1)+phi(k,-1))/2*1]
# series coefficients of  phi+(q)+phi-(q) with q=k/2 vs oms(k): ratio of quartic terms
json.dump(res,open('<local-path>','w'),indent=1)
for k,v in res.items(): print(k,v)
