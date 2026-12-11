import sys; sys.path.insert(0,'<local-path>')
from lib93 import *
from t5 import LR
import t16
from t16 import Wax, err_fun
rng=np.random.default_rng(41)
Om=LR[0]@LR[1]@LR[2]@LR[3]
print('Om sym',np.allclose(Om,Om.T),'Om^2',np.allclose(Om@Om,np.eye(8)),'trace',np.trace(Om))
f=err_fun(Wax,lambda k: np.arccos(np.prod(np.cos(k/2))))
ub=np.array([-0.4107,-0.5854,0.3741,0.4201,0.3588,0.0806,0.104,-0.1616]);ub/=np.linalg.norm(ub)
print('found u chirality chi=<u|L1L2L3L4|u>=',ub@Om@ub,'err',f(ub))
# eigenspaces of Om
w,V=np.linalg.eigh(Om); P=V[:,w>0]; Q=V[:,w<0]
def rand_chi(chi):
    a=rng.normal(size=4); a/=np.linalg.norm(a); b=rng.normal(size=4); b/=np.linalg.norm(b)
    c=np.sqrt((1+chi)/2); d=np.sqrt((1-chi)/2)
    return c*(P@a)+d*(Q@b)
for chi in (1,0.5,0,-0.5,-1):
    errs=[f(rand_chi(chi)) for _ in range(5)]
    print('chi=%.1f'%chi,'pair errors',np.round(errs,5))
