from B5 import *
g=float(sys.argv[1]); K=float(sys.argv[2]); M=int(sys.argv[3]); eps=float(sys.argv[4])
pair=Pair(S4,np.array([0,0,K/2]),np.array([0,0,K/2]),0,0,M=M)
phis=np.linspace(-1.6*c*K,0.2*c*K,181)
s=scan_sym(pair,g,phis,eps); i=int(np.argmin(s))
# local refine
from scipy.optimize import minimize_scalar
Delta=np.exp(-1j*g)-1
def f(ph):
    z=(1+eps)*np.exp(1j*ph); Ps=B.T@pair.Pi(z)@B; return np.linalg.svd(np.eye(36)-Delta*(z*Ps-np.eye(36)),compute_uv=False).min()
r=minimize_scalar(f,bounds=(phis[max(i-1,0)],phis[min(i+1,180)]),method='bounded',options=dict(xatol=1e-8))
print('g=%.3f K=%.2f eps=%.4f: level phi=%.6f  phi/cK=%.5f  1+phi/cK=%.5f  sigma=%.5f (eps*? %.2f)'%(g,K,eps,r.x,r.x/(c*K),1+r.x/(c*K),r.fun,r.fun/eps))
