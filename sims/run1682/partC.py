# run 1682 part C: what can deform the place's scattering (unitary), and what does that do to the metric the walkers see
import sys, json
sys.path.insert(0,'<local-path>')
from lib56 import *
import numpy as np, scipy.linalg as sla
def Vgen(k,S):
    k=np.asarray(k,float)
    return Rev@blk(prod_order(k,(0,1,2)),prod_order(k,(2,1,0)))@S
S0=S8.copy()
assert abs(Vgen([0.3,0.2,0.1],S0)-Vst(np.array([0.3,0.2,0.1]))).max()<1e-13
def refl(u): u=np.asarray(u,float); return 2*np.outer(u,u)/(u@u)-np.eye(8)
assert abs(refl(np.ones(8))-S0).max()<1e-14
DIRS=[(1,0,0),(0,1,0),(0,0,1),(1,1,0),(0,1,1),(1,0,1)]
k0=0.02
def metric(S,which='qp'):
    """effective inverse metric g^{ab} from the band closest to +-(pi-theta0) ('qp') or +-omega0 ('wp'); even part in k; odd part measured"""
    g=[]; odd=0
    for n in DIRS:
        n=np.array(n,float); n/=np.linalg.norm(n); vals=[]
        for sg in (1,-1):
            k=sg*k0*n; ph=np.angle(np.linalg.eigvals(Vgen(k,S)))
            t0=theta(k) if which=='qp' else oms_(k)
            tgt=(np.pi-t0) if which=='qp' else t0
            i=np.argmin(abs(abs(ph)-tgt)); a=abs(ph[i])
            th_=np.pi-a if which=='qp' else a
            vals.append(th_)
        g.append((vals[0]**2+vals[1]**2)/(2*k0**2)); odd=max(odd,abs(vals[0]-vals[1])/k0)
    gxx,gyy,gzz,g110,g011,g101=g
    gxy=g110-(gxx+gyy)/2; gyz=g011-(gyy+gzz)/2; gzx=g101-(gzz+gxx)/2
    return np.array([gxx,gyy,gzz,gxy,gyz,gzx]),odd
def oms_(k): return float(np.arccos(np.prod(np.cos(np.asarray(k)/2))))
def split(gv):
    """g^{ab} 6-vector (xx,yy,zz,xy,yz,zx) -> weights (A1,E,T2) of the norm^2, in orthonormal basis"""
    xx,yy,zz,xy,yz,zx=gv
    A1=(xx+yy+zz)/np.sqrt(3); E1=(xx-yy)/np.sqrt(2); E2=(xx+yy-2*zz)/np.sqrt(6)
    T=np.sqrt(2)*np.array([xy,yz,zx])
    return np.array([A1**2,E1**2+E2**2,np.sum(T**2)])
res={}
g0,odd0=metric(S0); res['g0_qp']=list(map(float,g0)); res['odd0']=float(odd0)
g0w,_=metric(S0,'wp'); res['g0_wp']=list(map(float,g0w))
eps=1e-3
def jac(Sfun,m,which):
    J=[]
    for i in range(m):
        e=np.zeros(m); e[i]=eps
        gp,_=metric(Sfun(e),which); gm,_=metric(Sfun(-e),which); J.append((gp-gm)/(2*eps))
    return np.array(J).T     # 6 x m
out={}
for which in ['qp','wp']:
    # (a) reflections S = 2uu^T/|u|^2 - 1, u = 1 + delta
    Jr=jac(lambda d: refl(np.ones(8)+d),8,which)
    U,s,Vt=np.linalg.svd(Jr)
    rk=int((s>1e-6*s.max()).sum())
    img=[split(U[:,i]).round(6).tolist() for i in range(6)]
    # image subspace content: project canonical A1,E,T2 basis onto image
    Q=U[:,:rk]
    def reach(vecs):
        return float(np.mean([np.linalg.norm(Q.T@v)**2/np.linalg.norm(v)**2 for v in vecs]))
    vA=[np.array([1,1,1,0,0,0.])]; vE=[np.array([1,-1,0,0,0,0.]),np.array([1,1,-2,0,0,0.])]; vT=[np.array([0,0,0,1,0,0.]),np.array([0,0,0,0,1,0.]),np.array([0,0,0,0,0,1.])]
    out['reflection_'+which]=dict(svals=list(map(float,s)),rank=rk,reach_A1=reach(vA),reach_E=reach(vE),reach_T2=reach(vT),singular_dir_weights=img[:rk])
    # (b) general orthogonal: S = S0 exp(eps A), A antisymmetric
    idx=[(i,j) for i in range(8) for j in range(i+1,8)]
    def Sg(c):
        A=np.zeros((8,8))
        for (i,j),x in zip(idx,c): A[i,j]=x; A[j,i]=-x
        return S0@sla.expm(A)
    Jo=jac(Sg,28,which)
    U,s,Vt=np.linalg.svd(Jo); rk=int((s>1e-6*s.max()).sum()); Q=U[:,:rk]
    out['orthogonal_'+which]=dict(svals=list(map(float,s[:8])),rank=rk,reach_A1=reach(vA),reach_E=reach(vE),reach_T2=reach(vT))
res['metric_response']=out
# (c) Hessian of the summed folded phases (a crude vacuum energy) under reflection deformations
N=12
g1=2*np.pi*(np.arange(N)+0.5)/N; ks=[np.array([a,b,c]) for a in g1 for b in g1 for c in g1]
def E0(S):
    tot=0.0
    for k in ks:
        ph=np.abs(np.angle(np.linalg.eigvals(Vgen(k,S)))); tot+=np.sum(np.minimum(ph,np.pi-ph))
    return tot/len(ks)
e00=E0(S0); res['E0_flat']=float(e00)
h=2e-2; H=np.zeros((8,8));
Ed={}
for i in range(8):
    e=np.zeros(8); e[i]=h
    Ep=E0(refl(np.ones(8)+e)); Em=E0(refl(np.ones(8)-e)); H[i,i]=(Ep+Em-2*e00)/h**2; Ed[i]=(Ep-Em)/(2*h)
for i in range(8):
    for j in range(i+1,8):
        ei=np.zeros(8); ei[i]=h; ej=np.zeros(8); ej[j]=h
        H[i,j]=H[j,i]=(E0(refl(np.ones(8)+ei+ej))-E0(refl(np.ones(8)+ei-ej))-E0(refl(np.ones(8)-ei+ej))+E0(refl(np.ones(8)-ei-ej)))/(4*h**2)
w,v=np.linalg.eigh(H)
res['zero_point_hessian_eigs']=list(map(float,w)); res['zero_point_grad']=[float(Ed[i]) for i in range(8)]
res['zero_point_hessian_evecs']=[list(map(float,v[:,i])) for i in range(8)]
json.dump(res,open('<local-path>','w'),indent=1)
print(json.dumps(res,indent=1))
