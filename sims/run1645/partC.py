import os
os.environ["OMP_NUM_THREADS"]="2"
import sys, json, numpy as np
sys.path.insert(0,"<local-path>")
from lib import links,S8,Sth,step
OUT={}
D=4;q,v,rev=links(D)
# ---- C1: leak after one step of a plaquette state in a theta field, compare with 2i e^{i th} grad th . Abar
L=8
rng=np.random.default_rng(5)
def plaq_state(i=0,j=1,x0=(2,2,2,2)):
    psi=np.zeros((L,)*D+(q,),complex)
    def put(y,l,val): psi[tuple(y)+(l,)]+=val
    # edges: y->y+n_i (+1/2), y+n_i->y+n_i+n_j (+1/2), y+n_j->y+n_j+n_i (-1/2), y->y+n_j (-1/2), circulation y->y+ni->y+ni+nj->y+nj->y
    y=np.array(x0)
    def edge(y0,k,a):  # edge from y0 along +n_k amplitude a (lam=+1: head = -a)
        y1=y0.copy(); y1[k]+=1
        put(y0,k,a); put(y1,D+k,-a)
    ey=lambda k: np.eye(D,dtype=int)[k]
    edge(y,i,0.5); edge(y+ey(i),j,0.5); edge(y+ey(j),i,-0.5); edge(y,j,-0.5)
    return psi
psi=plaq_state()
res={}
for g in (0.01,0.03,0.1):
    th=np.zeros((L,)*D)
    for idx in np.ndindex(*th.shape): th[idx]=0.4+g*idx[0]+0.5*g*idx[1]   # gradient in n_0 and n_1 directions (no wrap needed away from edges)
    # build S per site
    Sx=np.zeros((L,)*D+(q,q),complex)
    for idx in np.ndindex(*th.shape): Sx[idx]=Sth(q,th[idx])
    new=step(psi,D,S=Sx)
    P=new.sum(axis=-1)    # place amount after step
    leak=np.sum(np.abs(P)**2)
    # formula: P'(y)=2i e^{i th} grad th . Abar(y)  with Abar_i=(a_i(y)+a_i(y-n_i))/2 (tails)
    a=np.zeros((L,)*D+(D,),complex)
    for k in range(D): a[...,k]=psi[...,k]
    Pf=np.zeros((L,)*D,complex)
    gradth=np.array([g,0.5*g,0,0])
    for idx in np.ndindex(*th.shape):
        Ab=np.zeros(D,complex)
        for k in range(D):
            ym=list(idx); ym[k]-=1
            Ab[k]=(a[idx][k]+a[tuple(ym)][k])/2
        Pf[idx]=2j*np.exp(1j*th[idx])*np.dot(gradth,Ab)
    # leading order check: compare P and Pf (the exact one has also O(g^2) terms)
    err=np.sum(np.abs(P-Pf)**2)**0.5; nrm=np.sum(np.abs(P)**2)**0.5
    res[g]=dict(leak_norm2=float(leak),leak_over_g2=float(leak/g**2),formula_rel_err=float(err/nrm),total_weight_after=float(np.sum(np.abs(new)**2)))
OUT['C1_leak_formula']=res
print(res)
# ---- C2: supercell Bloch with modulation along n_0: states p0 + m*2pi/N
N=6
def Usc(p,theta_fun):
    # state psi[x0 in 0..N-1, l]; Bloch phase e^{i p0 x0}, transverse phases
    dim=N*q; M=np.zeros((dim,dim),complex)
    for x in range(N):
        S=Sth(q,theta_fun(x))
        for l in range(q):
            # out(x,l)=sum_m S[l,m] psi(x,m); goes to x+v_l[0] on link rev l with phase
            x2=x+v[l][0]; ph=np.exp(-1j*np.dot(p[1:],v[l][1:]))
            if x2>=N: x2-=N; ph*=np.exp(-1j*p[0]*N)
            if x2<0: x2+=N; ph*=np.exp(+1j*p[0]*N)
            for m in range(q):
                M[x2*q+rev[l],x*q+m]+=ph*S[l,m]
    return M
th0=0.0
OUT['C2']=[]
for p in ([0.31,0.17,-0.4,0.22],[0.9,-0.5,0.3,0.1],[1.7,0.4,0.2,-0.8]):
    row=dict(p=p)
    for eps in (0.0,0.02,0.04,0.08):
        tf=lambda x,eps=eps: th0+eps*np.cos(2*np.pi*x/N)
        M=Usc(np.array(p),tf); ev=np.linalg.eigvals(M)
        ph=np.angle(ev)
        # frozen clusters at 0 and pi (theta0=0): states with |phase|<0.5 eps-ish or |phase-pi|<..: use eps=0 count 3N each
        row[f"eps{eps}"]=dict(
          n_near0=int(np.sum(np.abs(ph)<3*max(eps,1e-3)+1e-6)),
          spread0=float(np.ptp(ph[np.abs(ph)<0.3])) if eps>0 else 0.0,
          )
    OUT['C2'].append(row)
    print(row)
# first-order test: cluster spread of eigenphases near 0 vs 2*eps*|<cos>| and flat cluster at eps=0 (mobile at 0 included: take only those far from the moving band by eigenvector test)
def frozen_phases(p,eps):
    tf=lambda x: th0+eps*np.cos(2*np.pi*x/N)
    M=Usc(np.array(p),tf); w,V=np.linalg.eig(M)
    # place amounts of eigenvectors
    out=[]
    for k in range(len(w)):
        x=V[:,k].reshape(N,q); pa=np.abs(x.sum(axis=1)); frac=np.sum(pa**2)/np.sum(np.abs(x)**2)
        out.append((np.angle(w[k]),frac))
    return out
OUT['C2_frozen_spread']=[]
for p in ([0.31,0.17,-0.4,0.22],[1.7,0.4,0.2,-0.8]):
    r=dict(p=p)
    for eps in (0.02,0.04,0.08):
        fp=[a for a,f in frozen_phases(p,eps) if f<1e-3]   # place-amount-free = frozen-like eigenvectors
        fp=np.array(fp); near0=fp[np.abs(fp)<0.5]; nearpi=np.angle(np.exp(1j*(fp[np.abs(np.abs(fp)-np.pi)<0.5]-np.pi)))
        r[f"eps{eps}"]=dict(n=len(fp),spread0=float(np.ptp(near0)) if len(near0) else None,spreadpi=float(np.ptp(nearpi)) if len(nearpi) else None,n0=len(near0),npi=len(nearpi))
    OUT['C2_frozen_spread'].append(r); print(r)
json.dump(OUT,open("<local-path>","w"),indent=1,default=str)
