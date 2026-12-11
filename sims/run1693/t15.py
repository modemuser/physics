import sys; sys.path.insert(0,'<local-path>')
from lib93 import *
from t4 import tick_gen, ana
from t5 import LR
from sect import *
import json
rng=np.random.default_rng(23)
lam=0.5
def Wax(k,lam=lam):
    M=np.eye(8)
    for a in range(4): M=expm(-lam*k[a]*LR[a])@M
    return M
print('--- W: Clifford on the 4 AXES (hypercubic), real 8 per orientation')
for lab,u in (('e1',np.eye(8)[0]),('e2',np.eye(8)[1]),('generic',rng.normal(size=8))):
    u=u/np.linalg.norm(u); U,S=tick_gen(Wax,8,u,'T2')
    k=np.array([0.31,-0.22,0.4,0.17]); p=np.sort(ph(U(k))); p=p[p>0]
    th=np.arccos(np.prod(np.cos(2*lam*k)))/2
    print(lab,'pos phases',np.round(p,5),'theta(prod cos)',round(th,5),'pair law Pi cos(k/2)->',round(np.arccos(np.prod(np.cos(k/2))),5))
    print('   ',json.dumps(ana(U,S,8,rng)))
u=np.eye(8)[0]; U,S=tick_gen(Wax,8,u,'T2')
for sec in sectors(U): print('W eps',sec['eps'],'dim',sec['dim'],json.dumps(helicity_table(sec),default=str)[:400])
# E12 restriction: C2R with links 1..4 only? and C2R at k4=0
