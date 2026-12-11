from common import *
import json
from scipy.optimize import brentq
res={}
# --- net walker (N=4 links s_i) with proper-time phase nu: cos w = (1/4) sum cos(k.s_i + nu)
s=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])/2.
def w_of(k,nu):
    c=np.mean(np.cos(s@np.asarray(k,float)+nu)); return np.arccos(c)
rows=[]
for lam in [0.4,0.2,0.1,0.05]:
    # triangle in natural units: nu=lam (hypotenuse/mass leg 1), c*k = lam (c=1/2 -> |k|=2 lam) along x, y, 111
    r=[lam]
    for d in [(1,0,0),(1,1,1)]:
        d=np.array(d,float)/np.linalg.norm(d)
        w=w_of(2*lam*d,lam); r.append(w/(lam*np.sqrt(2)))
    rows.append(r)
res['omega/(sqrt2*lam) at nu=lam, ck=lam (planar triangle 1,1,sqrt2); columns lam, axis x, diag 111']=rows
# small-parameter dispersion check: w^2 vs nu^2+k^2/4
chk=[]
rng=np.random.default_rng(2)
for lam in [1e-2,1e-3]:
    d=rng.normal(size=3); d/=np.linalg.norm(d); nu=lam*0.7; k=lam*1.3*d
    w=w_of(k,nu); chk.append((w**2-nu**2-k@k/4)/lam**2)
res['(w^2-nu^2-k^2/4)/lam^2 at lam=1e-2,1e-3 (->0 as lam^2 or lam^3?)']=chk
# hyperbolic parameters of the Minkowski reading: E=sqrt2 m, p=m: v=p/E, gamma, rapidity
res['gamma, v/c, rapidity of the body with m=1,E=sqrt2,p=1']=[np.sqrt(2),1/np.sqrt(2),float(np.arcsinh(1)),float(np.log(1+np.sqrt(2)))]
# velocity on the lattice walker: group velocity at nu=0.2,k=0.4 along x: dw/dk
def vg(k,nu,d):
    h=1e-6; return (w_of((k+h)*d,nu)-w_of((k-h)*d,nu))/(2*h)
dx=np.array([1.,0,0])
res['group velocity dw/dk at nu=lam,k=2lam along x (continuum: (k/4)/w = 1/(2 sqrt2)=0.35355) for lam=0.2,0.05']=[vg(0.4,0.2,dx),vg(0.1,0.05,dx)]
# --- mass meeting of run 1714 on real V* with complex ambient i, and hyperbolic (real) variant
def mass_test(Vf,k,m,real=False):
    Vp=Vf(k); Vm=Vf(-np.asarray(k)); X=np.block([[np.zeros((8,8)),S8],[S8,np.zeros((8,8))]])
    U0_=np.block([[Vp,np.zeros((8,8))],[np.zeros((8,8)),Vm]])   # the pair (V(k),V(-k))
    if not real: U=(np.cos(m)*np.eye(16)-1j*np.sin(m)*X)@U0_
    else: U=(np.cosh(m)*np.eye(16)+np.sinh(m)*X)@U0_
    return U,X,U0_
k=np.array([0.7,-0.4,1.1]); m=0.37
U,X,U0_=mass_test(Vstar,k,m)
ph=np.angle(np.linalg.eigvals(U)); Cc,Ss=CS(k)
phi=np.angle(np.linalg.eigvals(U0_))
res['complex mass: max|cos w - cos m cos phi| (nearest)']=float(max(min(abs(np.cos(w)-np.cos(m)*np.cos(phi))) for w in ph))
res['X^2-1, X U0 X U0 -1']=[float(abs(X@X-np.eye(16)).max()),float(abs(X@U0_@X@U0_-np.eye(16)).max())]
Uh,_,_=mass_test(Vstar,k,m,real=True)
ev=np.linalg.eigvals(Uh); 
res['real hyperbolic variant: unitarity defect |U U^T -1|']=float(abs(Uh@Uh.T-np.eye(16)).max())
res['real hyperbolic variant: moduli of eigenvalues min,max']=[float(abs(ev).min()),float(abs(ev).max())]
lam_=ev; 
res['real hyperbolic variant: (l+1/l)/2 vs cosh m cos phi: max dev (nearest)']=float(max(min(abs(0.5*(l+1/l)-np.cosh(m)*np.cos(phi))) for l in ev))
json.dump(res,open('tB3_results.json','w'),indent=1,default=float)
for a,b in res.items(): print(a,b)
