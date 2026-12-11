from lib import *
rng=np.random.default_rng(0)
# 1. net check: cos w = 1/4 sum cos p_i ?
for _ in range(3):
    k=rng.uniform(-2,2,3); nu=rng.uniform(-1,1)
    e=ev(Nnu(k,nu)); 
    # forward links order fl: phase k.t/2 - nu
    pf=[sum(k[a]*t[a] for a in range(3))/2-nu for t in fl]
    w=np.arccos(np.clip(np.mean(np.cos(pf)),-1,1)); print('net',e,w)
    print('V',ev(Vnu(k,nu)),'Vb',ev(Vnu_b(k,nu)))
