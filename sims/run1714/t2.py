# Part A: bands, speeds, degeneracies, quaternionic line, averaging
from lib14 import *
import json
rng=np.random.default_rng(14)
one=np.array([1.,0,0,0]); out={}
def gh(k):
    c=np.cos(k/2); s=np.sin(k/2)
    g=np.array([c[1]*c[2]*s[0], c[0]*c[2]*s[1], c[0]*c[1]*s[2]])
    h=np.array([c[0]*s[1]*s[2], -c[1]*s[0]*s[2], c[2]*s[0]*s[1]])
    return g,h
import numpy.polynomial.polynomial as P
def roots_formula(k,n):
    C,S=CS(k); g,h=gh(k); G=n@g; H=n@h
    p1=np.array([0.5,-C,0.5]); p2=np.array([-1/(2j),G,1/(2j)])
    poly=P.polyadd(P.polymul(p1,p2),np.array([0,0,-S*H]))
    r=P.polyroots(poly); return np.sort(np.angle(np.r_[r,r.conj()]))
# A1 set equality of 8 phases
mx=0
for t in range(500):
    k=rng.uniform(-6,6,3); n=rng.normal(size=3); n/=np.linalg.norm(n)
    a=roots_formula(k,n); b=phases(tick(k,coin(n,u=one)))
    d=np.abs(np.angle(np.exp(1j*(a-b)))); mx=max(mx,d.max())
out['A1 formula vs 8x8 phases, max |dphase| over 500 random (k,n)']=mx
# A2 small-k speeds, direction dependence
def band_speeds(n,d,eps=1e-4,u=one):
    k=eps*np.asarray(d,float)/np.linalg.norm(d); ph=phases(tick(k,coin(n,u=u)))
    dist=np.minimum(abs(ph),np.pi-abs(ph))/eps
    return np.sort(dist)
res=[]; worst_c=0; worst_slow=0
for t in range(200):
    n=rng.normal(size=3); n/=np.linalg.norm(n); d=rng.normal(size=3); d/=np.linalg.norm(d)
    sp=band_speeds(n,d); pred=np.sort(np.r_[[0.5]*4,[abs(n@d)/2]*4])
    worst=abs(sp-pred).max(); res.append(worst)
out['A2 small-k speeds: max |speed - (1/2 x4, |n.khat|/2 x4)| over 200 (n,khat), eps=1e-4']=max(res)
# along axes for n=x
for nm,n in [('x',(1,0,0)),('y',(0,1,0)),('z',(0,0,1)),('111',(1,1,1))]:
    n=np.array(n,float); n/=np.linalg.norm(n)
    out['speeds n=%s'%nm]={str(d):np.round(band_speeds(n,d,u=one),4).tolist() for d in [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,1,1),(1,2,3)]}
# curvature of c-bands (isotropy at next order): w/|k| for fixed |k|=0.3, over directions, n=x
n=np.array([1.,0,0]); vals=[]
for d in [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,1,1)]:
    d=np.array(d,float); d/=np.linalg.norm(d); k=0.5*d; ph=roots_formula(k,n); vals.append([d.round(3).tolist(),np.round(ph,5).tolist()])
out['A2b bands at |k|=0.5 along axes/diag, n=x']=vals
# A3 exact statements: S=0 planes; k parallel n
k=np.array([0.7,0.,0.]); n=np.array([1.,0,0]); out['k||n=x phases(8)']=np.round(phases(tick(k,coin(n,u=one))),6).tolist(); out['k/2']=0.35
k=np.array([0.,0.7,0.4]); out['k_n=0 plane (n=x), phases']=np.round(phases(tick(k,coin(n,u=one))),6).tolist()
C,S=CS(k); out['  acos(C)']=float(np.arccos(C))
# degeneracy search: min gap among the 4 complex roots over random k, and local minimisation
from scipy.optimize import minimize
def gap(k,n):
    r=roots_formula(k,n)[4:] if False else None
def cgaps(k,n):
    C,S=CS(k); g,h=gh(k); G=n@g; H=n@h
    p1=np.array([0.5,-C,0.5]); p2=np.array([-1/(2j),G,1/(2j)])
    r=np.angle(P.polyroots(P.polyadd(P.polymul(p1,p2),np.array([0,0,-S*H]))))
    d=[abs(np.angle(np.exp(1j*(r[i]-r[j])))) for i in range(4) for j in range(i+1,4)]
    return min(d)
n=np.array([0.3,-0.5,0.8]); n/=np.linalg.norm(n)
best=[]
for t in range(60):
    k0=rng.uniform(-3,3,3); r=minimize(lambda k:cgaps(k,n),k0,method='Nelder-Mead',options={'xatol':1e-10,'fatol':1e-12,'maxiter':2000})
    best.append((r.fun,r.x.tolist()))
best.sort(); out['A3 degeneracy search generic n: smallest complex-band gaps found (value,k)']=[(float(a),np.round(b,4).tolist()) for a,b in best[:6]]
out['A3 fraction of 60 starts reaching gap<1e-6']=float(np.mean([b[0]<1e-6 for b in best]))
# A4 quaternionic line: tick is diag(B,A)
S=coin(quat=True); k=rng.uniform(-3,3,3)
Vq=tick(k,S); D=np.block([[Astar(-k).T,np.zeros((4,4))],[np.zeros((4,4)),Astar(k)]])
out['A4 quaternionic line: V = diag(B,A) err']=float(abs(Vq-D).max())
C,Sx=CS(k); out['A4 phases']=np.round(phases(Vq),6).tolist(); out['A4 acos(C+S),acos(C-S)']=[float(np.arccos(C+Sx)),float(np.arccos(C-Sx))]
# the same with coin of rank 3 (real) and complex rank..: bands counts: speeds 
# A5 averaging: mean of the three ticks (frame-1, n=x,y,z): moduli of eigenvalues and speeds
def meanV(k,ns): return sum(tick(k,coin(n,u=one)) for n in ns)/len(ns)
ns=[np.array(v,float) for v in [(1,0,0),(0,1,0),(0,0,1)]]
k=0.01*np.array([1,2,3.])/np.sqrt(14); ev=np.linalg.eigvals(meanV(k,ns))
out['A5 mean-of-three tick: |eig| (k small)']=np.round(np.sort(abs(ev)),5).tolist()
k=rng.uniform(-2,2,3); ev=np.linalg.eigvals(meanV(k,ns)); out['A5 mean-of-three tick at generic k: |eig|']=np.round(np.sort(abs(ev)),5).tolist()
# mean coin 2*Pavg-1: contraction on the triplet
Sa=sum(coin(n,u=one) for n in ns)/3; out['A5 coin average eigenvalues']=np.round(np.sort(np.linalg.eigvalsh(Sa)),4).tolist()
# A5b: three-step product cyclic
def prod3(k): return tick(k,coin(ns[2],u=one))@tick(k,coin(ns[1],u=one))@tick(k,coin(ns[0],u=one))
sp=[]
for d in [(1,0,0),(0,1,0),(0,0,1),(1,1,1),(1,2,3)]:
    d=np.array(d,float); d/=np.linalg.norm(d); k=1e-4*d; ph=np.angle(np.linalg.eigvals(prod3(k)))
    sp.append((d.round(3).tolist(),np.round(np.sort(abs(ph))/1e-4,3).tolist()))
out['A5b product of three ticks, |phase|/|k| small k']=sp
json.dump(out,open('t2_results.json','w'),indent=1,default=float)
for kk_,v in out.items(): print(kk_,':',v)
