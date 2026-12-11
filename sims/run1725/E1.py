# E1: what breaks the picture. (i) angle between the two quanta: invariant mass and non-TT content; (ii) the product is quadratic in the light field:
# (a) which sets of tensor-wave amplitudes are reachable, (b) crossing beams: cross term vs the sum of separate composites
import os,json,sys
sys.argv=[sys.argv[0]]
from lib25 import *
from scipy.optimize import minimize
HERE=os.path.dirname(os.path.abspath(__file__))
out={}
# (i)
def rot(n,axis,a):
    n=np.asarray(n,float); ax=np.asarray(axis,float); ax/=np.linalg.norm(ax)
    return n*np.cos(a)+np.cross(ax,n)*np.sin(a)+ax*(ax@n)*(1-np.cos(a))
print('(i) two same-helicity quanta, |k|=0.2 each, angle alpha between them (rotated about y from z). c=1/2: M^2 = w^2 - |K|^2/4; ref |k1||k2| sin^2(alpha/2)')
rows=[]
for adeg in (0,1,5,15,30,60,90,150,179,180):
    a=np.radians(adeg); n1=np.array([0,0,1.0]); n2=rot(n1,[0,1,0],a); k1=0.2*n1; k2=0.2*n2
    e1,_,_=pol(k1); e2,_,_=pol(k2); K=k1+k2
    w=th(k1)+th(k2); M2=w*w-K@K/4; ref=0.2*0.2*np.sin(a/2)**2
    h=np.outer(e1,e2); hs=(h+h.T)/2; tot=np.linalg.norm(hs)**2
    trw=abs(np.trace(hs))**2/3/tot
    if np.linalg.norm(K)>1e-9:
        nk=K/np.linalg.norm(K); lon=np.linalg.norm(nk@hs)**2/tot; vph=w/(np.linalg.norm(K)/2); vgr=np.linalg.norm(K)/2/w
    else: lon=float('nan'); vph=float('inf'); vgr=0.0
    rows.append(dict(alpha=adeg,M2=float(M2),ref=float(ref),trace_weight=float(trw),long_weight=float(lon),vphase_over_c=float(vph),vgroup_over_c=float(vgr)))
    print('  alpha=%3d: M^2=%.3e (ref %.3e)  trace weight %.4f  longitudinal weight %.4f  phase vel/c %.4f  v_signal(=|K|/2w)/c %.4f'%(adeg,M2,ref,trw,lon,vph,vgr))
out['angle']=rows
# (ii)(a) reachable set: three co-moving light modes on z (equally spaced k), product field's five tensor-mode amplitudes
ks=[0.2,0.3,0.4]; pols=[pol(np.array([0,0,k]))[0] for k in ks]
def hmodes(eps):   # amplitude (scalar coefficient of e_a e_b, same helicity) at K = 2k1, k1+k2, 2k2 (=k1+k3 too?), k2+k3, 2k3  with k1+k3=2k2 -> merge
    e1,e2,e3=eps
    return np.array([e1*e1,2*e1*e2,2*e1*e3+e2*e2,2*e2*e3,e3*e3])    # modes K = .4,.5,.6,.7,.8
rng=np.random.default_rng(1); mis=[]
for trial in range(40):
    tgt=rng.normal(size=5)+1j*rng.normal(size=5); tgt/=np.linalg.norm(tgt)
    best=9
    for s in range(30):
        x0=rng.normal(size=6)
        f=lambda x: np.linalg.norm(hmodes(x[:3]+1j*x[3:])-tgt)**2
        r=minimize(f,x0,method='BFGS'); best=min(best,r.fun)
    mis.append(best)
print('(ii a) arbitrary 5-mode tensor-wave target vs best product-of-light with 3 light modes: unreachable fraction of |target|^2: mean %.3f, min %.3f, max %.3f (40 random targets)'%(np.mean(mis),min(mis),max(mis)))
out['reach']=dict(mean=float(np.mean(mis)),min=float(min(mis)),max=float(max(mis)))
# linear field: dimension count 3 complex parameters -> 5 complex mode amplitudes
# (ii b) crossing beams: cross term vs sum of composites, at the overlap
import importlib
os.environ['SIG']='9'
import A2
A2.SIG=9.0
mA=A2.packet_modes((0,0,6)); mB=A2.packet_modes((6,0,0))
F1=A2.field(mA,0,np.zeros(3)); F2=A2.field(mB,0,np.zeros(3))
h1=np.einsum('a...,b...->ab...',F1,F1); h2=np.einsum('a...,b...->ab...',F2,F2)
cr=np.einsum('a...,b...->ab...',F1,F2); cr=cr+cr.transpose(1,0,2,3,4)
def nr(x): return float(np.sqrt((abs(x)**2).sum()))
hs=lambda h:(h+h.transpose(1,0,2,3,4))/2
tot=hs(h1+h2+cr)
print('(ii b) two beams crossing at right angles (k=0.39 each, one along z, one along x), t=0 at full overlap: |cross|/|h1+h2| = %.3f ; |h_total - h1 - h2|/|h_total| = %.3f'%(nr(cr)/nr(hs(h1+h2)),nr(tot-hs(h1)-hs(h2))/nr(tot)))
# helicity-trace content of the cross term (A1 part)
trc=np.einsum('aa...->...',cr); print('      trace weight of the cross term %.3f (of h1 and h2 each: %.1e)'%(float(np.sqrt((abs(trc)**2).sum()/3/(abs(cr)**2).sum())),float(np.sqrt((abs(np.einsum("aa...->...",hs(h1)))**2).sum()/(abs(hs(h1))**2).sum()))))
# weak amplitude: scale F by eps : composite scales eps^2, cross/sum ratio independent of eps
for eps in (1.0,0.1,0.01): print('      eps=%.2f: |cross|/|h1+h2| = %.3f (same: both quadratic)'%(eps,nr(eps**2*cr)/nr(eps**2*hs(h1+h2))))
# same ratio for co-moving beams (same direction, separated along the path): crossing absent
out['cross']=float(nr(cr)/nr(hs(h1+h2)))
json.dump(out,open(HERE+'/E1.json','w'),indent=1)
