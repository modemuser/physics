import numpy as np, json, itertools
np.set_printoptions(precision=6,suppress=True,linewidth=150)
res={}
# ---------------- geometry
s5=np.sqrt(5)
eps=np.array([(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)])/2
S=np.zeros((5,4)); S[:4,:3]=eps; S[:4,3]=-1/(2*s5); S[4,3]=2/s5
def Smat(q): return 2.0/q*np.ones((q,q))-np.eye(q)
def U10(k,nu,S=S):
    q=2*len(S); n=len(S)
    L=np.vstack([S,-S]); sg=np.array([1]*n+[-1]*n)
    rev=(np.arange(q)+n)%q
    D=np.zeros((q,q),complex)
    for l in range(q):
        D[l,rev[l]]=np.exp(1j*(k@L[l]-nu*sg[l]))   # arrival on link l comes from outgoing on rev l
    return D@Smat(q)
def bands(k,nu,S=S):
    ev=np.linalg.eigvals(U10(k,nu,S)); return np.sort(np.angle(ev))
# test formula cos w = mean cos(k.s_i - nu)
rng=np.random.default_rng(1)
maxerr=0; moving=0
for t in range(200):
    k=rng.normal(size=4)*0.7; nu=rng.normal()*0.5
    ev=np.linalg.eigvals(U10(k,nu))
    ph=np.angle(ev)
    C=np.mean(np.cos(S@k-nu))
    w=np.arccos(C)
    # moving eigenphases should be +-w ; check closeness to nearest
    d=min(np.min(np.abs(ph-w)),np.min(np.abs(ph+w)))
    maxerr=max(maxerr,d)
print('max |eigenphase - (+-w)| over 200 random (k,nu):',maxerr)
res['moving_phase_err']=maxerr
# number of flat bands at fixed k,nu=0: eigenphases independent of k?
k1=rng.normal(size=4); k2=rng.normal(size=4)
for nu in (0.0,0.3):
    b1=bands(k1,nu); b2=bands(k2,nu); w1=np.arccos(np.mean(np.cos(S@k1-nu)))
    flat=[p for p in b1 if min(abs(abs(p)-w1),999)>1e-8]
    print('nu',nu,' eigenphases k1',b1,' w=',w1)
    print('        eigenphases k2',b2)
# count of phases equal +-w
k=rng.normal(size=4); ph=bands(k,0.0); w=np.arccos(np.mean(np.cos(S@k)))
print('count at +-w:',np.sum(np.abs(np.abs(ph)-w)<1e-9),' others:',ph[np.abs(np.abs(ph)-w)>1e-9])
# ---------------- dispersion: omega^2 = nu^2 + (k3^2+ky^2)/5 at small k,nu
def om(k,nu): return np.arccos(np.mean(np.cos(S@k-nu)))
for scale in (1e-2,1e-3):
    k=np.array([0.3,-0.2,0.5,0.4])*scale; nu=0.7*scale
    print('scale',scale,' w^2=',om(k,nu)**2,' nu^2+|k|^2/5=',nu**2+k@k/5,' ratio',om(k,nu)**2/(nu**2+k@k/5))
# 3D observer slicing: kappa=(sqrt5/2) k_y, nu' = nu + ky/(2 sqrt5)
k3=rng.normal(size=3)*0.6; ky=0.37; nu=0.21
lhs=np.mean(np.cos(S@np.r_[k3,ky]-nu))
nup=nu+ky/(2*s5); kap=s5/2*ky
rhs=(sum(np.cos(eps[i]@k3-nup) for i in range(4))+np.cos(nup-kap))/5
print('3D slicing identity: ',lhs,rhs)
res['slice_identity_err']=abs(lhs-rhs)
# group velocity bound: max |v| in 4D and the 3D part, over zone, nu=0 and nu varied
def vg(k,nu):
    p=S@k-nu; C=np.mean(np.cos(p)); w=np.arccos(C); sw=np.sin(w)
    return (np.sin(p)@S)/(5*sw), -np.sum(np.sin(p))/(5*sw)
mx4=0;mx3=0;mxy=0;mxu=0
for t in range(300000):
    k=rng.uniform(-np.pi,np.pi,size=4)*rng.uniform(0.01,1.0); nu=rng.uniform(-1,1)*rng.uniform(0.0,1.0)
    try:
        v,u=vg(k,nu)
    except: continue
    if not np.isfinite(v).all(): continue
    mx4=max(mx4,np.linalg.norm(v)); mx3=max(mx3,np.linalg.norm(v[:3])); mxy=max(mxy,abs(v[3])); mxu=max(mxu,abs(u))
print('max |v| 4D',mx4,' 3D part',mx3,' |v_y|',mxy,' u',mxu,' 1/sqrt5=',1/s5)
res.update(max_v4=mx4,max_v3=mx3,max_vy=mxy,max_u=mxu)
# axis speeds
def speed_dir(d):
    d=np.array(d,float); d/=np.linalg.norm(d); k=d*1e-3
    v,u=vg(k,0.0); return np.linalg.norm(v)
print('speed along y',speed_dir([0,0,0,1]),' along x3 axis',speed_dir([1,0,0,0]),' along (111)',speed_dir([1,1,1,0]),' along link5(=y)',' generic 4D', speed_dir([1,2,3,4]))
res['c_numeric']=speed_dir([1,2,3,4])
# E12 walk for comparison: speeds
S4=eps  # 4 links in 3D
def om4(k,nu): return np.arccos(np.mean(np.cos(S4@k-nu)))
k=np.array([1,2,3.])*1e-3/np.sqrt(14)
print('E12 c^2:',om4(k,0)**2/(k@k),' E13 3D slice (ky=0,nu=0) c^2:',om(np.r_[k,0],0)**2/(k@k))
# lazy walk: k_y=0, nu=0
res['c2_E12']=om4(k,0)**2/(k@k); res['c2_E13_slice']=om(np.r_[k,0],0)**2/(k@k)
# at k3=0 : omega vs (nu, ky)
for ky in (0.1,0.2):
    for nu in (0.0,0.1):
        print('k3=0 ky=%.2f nu=%.2f w=%.6f  sqrt(nu^2+ky^2/5)=%.6f'%(ky,nu,om(np.array([0,0,0,ky]),nu),np.sqrt(nu**2+ky**2/5)))
json.dump(res,open('<local-path>','w'),indent=1,default=float)
