import sys; sys.path.insert(0,'<local-path>')
from lib93 import *
from t4 import tick_gen, ana, C2
import json
rng=np.random.default_rng(13)
def real(Mc):  # realification of complex matrix: x+iy -> (x,y)
    return np.block([[Mc.real,-Mc.imag],[Mc.imag,Mc.real]])
LR=[real(1j*g) for g in G5]   # real antisymmetric, square -1, anticommuting
for a in range(5):
    assert np.allclose(LR[a]@LR[a],-np.eye(8)); 
    for b in range(a): assert np.allclose(LR[a]@LR[b]+LR[b]@LR[a],0)
Li=[sum(v*LR[A] for A,v in enumerate(np.r_[s[i],1/np.sqrt(5)])) for i in range(5)]  # v_i=(s_i,1/sqrt5) (4 spatial first, then time/chirality)
def C2R(alpha,order=range(5)):
    def A(k):
        M=np.eye(8)
        for i in order: M=expm(-alpha*(s[i]@k)*Li[i])@M
        return M
    return A
for ui,u in (('e1 (g5=+1)',np.eye(8)[0]),('e5 (Im part)',np.eye(8)[4]),('generic',rng.normal(size=8))):
    u=u/np.linalg.norm(u)
    for alpha in (1/np.sqrt(5),):
        for mode in ('T2',):
            U,S=tick_gen(C2R(alpha),8,u,mode)
            print('C2R u=%s'%ui,json.dumps(ana(U,S,8,rng)))
