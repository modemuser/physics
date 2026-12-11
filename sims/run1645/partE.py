import os
os.environ["OMP_NUM_THREADS"]="2"
import sys, json, itertools, numpy as np
sys.path.insert(0,"<local-path>")
from lib import links,S8,Sth
OUT={}
D=4;q,v,rev=links(D)
rng=np.random.default_rng(21)
# ---- E1: Hodge d^dagger d on Z^4 edge 1-forms: eigenvalues vs 4 sum sin^2(p/2); gradient null
def hodge(p):
    z=np.exp(1j*np.array(p))     # shift e^{i p_i}: (a_j)(y+n_i)
    # (da)_{ij}(y)= a_j(y+n_i)-a_j(y) - a_i(y+n_j)+a_i(y), i<j ; in Fourier: a_j (z_i-1) - a_i (z_j-1)
    rows=[]
    for i in range(D):
        for j in range(i+1,D):
            r=np.zeros(D,complex); r[j]=z[i]-1; r[i]=-(z[j]-1); rows.append(r)
    d=np.array(rows)
    return d.conj().T@d
E1=[]
for _ in range(4):
    p=rng.uniform(-3,3,4); ev=np.sort(np.linalg.eigvalsh(hodge(p)))
    E1.append(dict(p=p.tolist(),eig=ev.tolist(),K=float(4*np.sum(np.sin(p/2)**2))))
OUT['E1_hodge_Z4']=E1
# BCC reduction: p_i=k.s_i (sum p=0)
s=np.array([[1,1,1],[-1,1,-1],[1,-1,-1],[-1,-1,1]])/2.0
E2=[]
for _ in range(3):
    k=rng.normal(size=3)*0.3; p=s@k; ev=np.sort(np.linalg.eigvalsh(hodge(p)))
    E2.append(dict(k=k.tolist(),eig=ev.tolist(),K=float(4*np.sum(np.sin(p/2)**2)),absk2=float(k@k)))
OUT['E2_hodge_BCC']=E2
# ---- E3: identity cos w=(1/4)sum cos p  <=> sin^2(w/2)=(1/4) sum sin^2(p/2) ; and walk band vs leapfrog with c^2=1/4
errs=[]
for _ in range(1000):
    p=rng.uniform(-np.pi,np.pi,4); c=np.mean(np.cos(p)); w=np.arccos(c)
    errs.append(abs(np.sin(w/2)**2-0.25*np.sum(np.sin(p/2)**2)))
OUT['E3_identity_maxerr']=float(max(errs))
# ---- E4: flat bands in a background U(1) gauge field (antisymmetric link phases, place dependent): torus L=3 real space
L=3;N=L**D
def build(Aph, Sfun=lambda: S8(q)):
    idx=np.array(list(np.ndindex(*(L,)*D))); pos={tuple(t):i for i,t in enumerate(idx)}
    Dm=N*q; U=np.zeros((Dm,Dm),complex); S=Sfun()
    for i,t in enumerate(idx):
        for l in range(q):
            t2=tuple((np.array(t)+v[l])%L); j=pos[t2]
            ph=np.exp(1j*Aph[i,l])
            for m in range(q):
                U[j*q+rev[l],i*q+m]+=ph*S[l,m]
    return U,idx,pos
# antisymmetric: phase on link l at y = A_i(y) for forward, and the reverse link at y+n_i gets -A_i(y)
def randomA(scale):
    Aph=np.zeros((N,q)); idx=np.array(list(np.ndindex(*(L,)*D))); pos={tuple(t):i for i,t in enumerate(idx)}
    for i,t in enumerate(idx):
        for k in range(D):
            a=rng.uniform(-scale,scale)
            Aph[i,k]=a                       # leaving y along +n_k
            t2=tuple((np.array(t)+np.eye(D,dtype=int)[k])%L); Aph[pos[t2],D+k]=-a  # leaving y2 along -n_k : reverse
    return Aph
res={}
for name,Aph in [("A=0",np.zeros((N,q))),("random antisymmetric link phases (a gauge potential, random flux)",randomA(0.8)),("random NON antisymmetric phases",rng.uniform(-0.8,0.8,(N,q)))]:
    U,idx,pos=build(Aph)
    ev=np.linalg.eigvals(U)
    res[name]=dict(n_plus1=int(np.sum(np.abs(ev-1)<1e-8)),n_minus1=int(np.sum(np.abs(ev+1)<1e-8)),n_total=len(ev),unitary_err=float(np.abs(U.conj().T@U-np.eye(len(ev))).max()))
    print(name,res[name])
OUT['E4_gauge_field_flatbands_L3']=res
json.dump(OUT,open("<local-path>","w"),indent=1)
print(json.dumps(OUT['E1_hodge_Z4'][:2],indent=0)[:600]); print(OUT['E2_hodge_BCC'][:2]); print(OUT['E3_identity_maxerr'])
