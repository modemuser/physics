import sys; sys.path.insert(0,'<local-path>')
from lib93 import *
from t4 import tick_gen, C2
from t5 import C2R
al=1/np.sqrt(5)
rng=np.random.default_rng(4)
for trial in range(3):
    k=rng.uniform(-1.2,1.2,4); phi=al*(s@k)
    th=np.arccos(np.prod(np.cos(2*phi)))/2
    out=[]
    for u in (np.eye(8)[0],np.eye(8)[1],np.eye(8)[4]):
        U,S=tick_gen(C2R(al),8,u,'T2'); p=np.sort(ph(U(k))); p=p[p>0]
        out.append(np.round(p,5))
    print('k',np.round(k,2),'theta',round(th,5),'pi-theta',round(np.pi-th,5),'net omega',round(omnet(k*al/0.5*0.5),5), 'omega_net(k)',round(omnet(k),5))
    for o in out: print('   pos phases',o)
