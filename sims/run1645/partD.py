import os
os.environ["OMP_NUM_THREADS"]="2"
import sys, json, itertools, numpy as np
from fractions import Fraction as Fr
OUT={}
R=[]
for i in range(8):
    for j in range(i+1,8):
        for a in (1,-1):
            for b in (1,-1):
                x=[0]*8; x[i]=a; x[j]=b; R.append(x)
for sg in itertools.product((1,-1),repeat=8):
    if sg.count(-1)%2==0: R.append([x/2 for x in sg])
E=np.array(R,float); assert len(E)==240
G=E@E.T
# D1: partners of a root by inner product
e0=E[0]; cnt={}
for x in np.round(E@e0).astype(int): cnt[int(x)]=cnt.get(int(x),0)+1
OUT['D1_partner_counts_by_e.e0']=cnt
# fusion check on E12 data: n_i.n_j = -1 (i!=j), n_i^2=0, n_i.e=0 ; (n_i+e1+n_j+e2)^2 = -2+... 
def norm_two_link(e1,e2): return -2+ (e1+e2)@(e1+e2)
vals={}
for a in range(240):
    n=round(norm_two_link(E[0],E[a]),6); vals.setdefault(n,0); vals[n]+=1
OUT['D1_two_link_norm_(n_i+e0)+(n_j+e)_counts']={str(k):c for k,c in vals.items()}
# same-link: (2n_i + e1+e2)^2 = (e1+e2)^2
vals2={}
for a in range(240):
    n=round(float((E[0]+E[a])@(E[0]+E[a])),6); vals2[n]=vals2.get(n,0)+1
OUT['D1_same_link_norm_counts']={str(k):c for k,c in vals2.items()}
# D2: walk with 248 per link: 240 roots + 8 Cartan (xi.e=0 phases)
rng=np.random.default_rng(2)
labels=[E[a] for a in range(240)]+[np.zeros(8) for _ in range(8)]
M=len(labels)
steps=[(j,a,sg) for sg in (1,-1) for j in range(4) for a in range(M)]
q=len(steps); idx={s:i for i,s in enumerate(steps)}
rev=np.array([idx[(j,a,-sg)] for (j,a,sg) in steps])
def Ubloch(p,xi):
    ph=np.array([sg*(p[j]+labels[a]@xi) for (j,a,sg) in steps])
    S=2.0/q*np.ones((q,q))-np.eye(q)
    Mx=np.exp(1j*ph)[:,None]*S
    U=np.zeros((q,q),complex); U[rev,:]=Mx
    return U,ph
rows=[]
for t in range(2):
    p=rng.normal(size=4)*0.7; xi=rng.normal(size=8)*0.4
    U,ph=Ubloch(p,xi); ev=np.linalg.eigvals(U)
    flat=int(np.sum((np.abs(ev-1)<1e-7)|(np.abs(ev+1)<1e-7)))
    nf=ev[(np.abs(ev-1)>1e-6)&(np.abs(ev+1)>1e-6)]
    Th=np.mean(np.cos(E@xi)); Th2=(240*Th+8)/248
    rows.append(dict(q=q,unitary_err=float(np.abs(U.conj().T@U-np.eye(q)).max()),n_flat=flat,n_moving=len(nf),
        cos_moving=[float(np.cos(np.angle(x))) for x in nf],cos_mean_steps=float(np.mean(np.cos(ph))),
        formula=float(Th2*np.mean(np.cos(p))),Theta240=float(Th),Theta248=float(Th2)))
    print(rows[-1])
OUT['D2_walk_248_per_link']=rows
json.dump(OUT,open("<local-path>","w"),indent=1)
print(OUT['D1_partner_counts_by_e.e0'],OUT['D1_two_link_norm_(n_i+e0)+(n_j+e)_counts'],OUT['D1_same_link_norm_counts'])
