# Test A (cont.): is run 1715's g-independent dip at -cK the free band edge of the pair sector?
import sys; sys.path.insert(0,'<local-path>')
from libB import *
S4=frame12(); c=0.5
out={}
for K in (0.1,0.2,0.4):
  for dirn in ([0,0,1],[1,1,1]):
    d=np.array(dirn,float); d/=np.linalg.norm(d)
    for share in (0.5,0.2):
        ka=K*share*d; kb=K*(1-share)*d
        mus=np.linspace(-0.3,0.3,60001)
        s=np.array([wlaw(S4,ka,m)+wlaw(S4,kb,-m) for m in mus])
        i=s.argmin()
        edge=s[i]
        # compare with cK (c=1/2) and with omega_s(ka)+omega_s(kb) at mu=0
        w0=wlaw(S4,ka,0)+wlaw(S4,kb,0)
        # curvature: s ~ edge + a mu^2
        a=(s[i+300]-s[i])/(mus[i+300]-mus[i])**2
        out['K%.1f_%s_sh%.1f'%(K,'z' if dirn==[0,0,1] else '111',share)]=dict(mu_min=float(mus[i]),edge_over_cK=float(edge/(c*K)),edge_minus_w0=float(edge-w0),curv=float(a))
for k,v in out.items(): print(k,v)
# density of free states near the edge: count mu-grid phases -(wa+wb) within delta of the edge, scaling
K=0.2; d=np.array([0,0,1.]); ka=K/2*d; kb=K/2*d
mus=np.linspace(-np.pi,np.pi,2000001)
w=np.array([wlaw(S4,ka,m)+wlaw(S4,kb,-m) for m in mus[::20]])  # coarse: 100001 points
edge=w.min()
for delta in (1e-5,4e-5,1.6e-4,6.4e-4):
    frac=np.mean(w<edge+delta)
    print('delta',delta,'fraction of mu with free (-,-) phase within delta of the edge',frac,'ratio to sqrt(delta):',frac/np.sqrt(delta))
