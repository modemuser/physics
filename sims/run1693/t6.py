import sys; sys.path.insert(0,'<local-path>')
from lib93 import *
from t4 import tick_gen
from t5 import C2R, LR, Li
import json
rng=np.random.default_rng(17)
al=1/np.sqrt(5)
for ui,u in (('e1',np.eye(8)[0]),('generic',rng.normal(size=8))):
    u=u/np.linalg.norm(u); U,S=tick_gen(C2R(al),8,u,'T2')
    k=np.array([0.31,-0.22,0.4,0.17])
    p=np.sort(ph(U(k))); print(ui,'phases k:',np.round(p,6))
    p2=np.sort(ph(U(-k))); print(ui,'phases -k:',np.round(p2,6))
    k0=np.zeros(4); print('k=0 eig phases',np.round(np.sort(ph(U(k0))),4))
# u-independence
u1=np.eye(8)[0]; u2=rng.normal(size=8); u2/=np.linalg.norm(u2)
U1,_=tick_gen(C2R(al),8,u1,'T2'); U2,_=tick_gen(C2R(al),8,u2,'T2')
print('spec equal (e1 vs generic):',mind(ph(U1(k)),ph(U2(k))))
