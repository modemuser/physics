# run 1682 part C2: scaling of the metric response and of the summed phases with the size of a unitary deformation of the scattering
import sys, json
sys.path.insert(0,'<local-path>')
exec(open('<local-path>').read().split("res={}")[0])   # reuse Vgen, metric, split, refl (no run)
import numpy as np, scipy.linalg as sla
k0=0.05
rng=np.random.default_rng(7)
idx=[(i,j) for i in range(8) for j in range(i+1,8)]
A0=np.zeros((8,8)); c=rng.normal(size=28)
for (i,j),x in zip(idx,c): A0[i,j]=x; A0[j,i]=-x
A0/=np.linalg.norm(A0)
res={}
for which in ['qp','wp']:
    g0,_=metric(S0,which); rows=[]
    for t in [1e-3,3e-3,1e-2,3e-2,1e-1]:
        S=S0@sla.expm(t*A0); g,odd=metric(S,which); d=g-g0; w=split(d)
        rows.append(dict(t=t,dA1=float(np.sqrt(w[0])),dE=float(np.sqrt(w[1])),dT2=float(np.sqrt(w[2])),odd=float(odd)))
    res['orth_'+which]=rows
# reflections of random size
for which in ['qp','wp']:
    g0,_=metric(S0,which); rows=[]
    d0=rng.normal(size=8); d0/=np.linalg.norm(d0)
    for t in [1e-3,3e-3,1e-2,3e-2,1e-1]:
        g,odd=metric(refl(np.ones(8)+t*d0),which); w=split(g-g0)
        rows.append(dict(t=t,dA1=float(np.sqrt(w[0])),dE=float(np.sqrt(w[1])),dT2=float(np.sqrt(w[2])),odd=float(odd)))
    res['refl_'+which]=rows
# summed folded phases: moving bands vs near-flat bands, against size t
N=10; g1=2*np.pi*(np.arange(N)+0.5)/N; ks=[np.array([a,b,c]) for a in g1 for b in g1 for c in g1]
def E0split(S):
    mv=0.0; fl=0.0
    for k in ks:
        ph=np.abs(np.angle(np.linalg.eigvals(Vgen(k,S)))); e=np.minimum(ph,np.pi-ph)
        e=np.sort(e); mv+=np.sum(e[2:]) ; fl+=np.sum(e[:2])      # 2 lowest ~ the two flat bands (0, pi) at k generic? check count below
    return mv/len(ks),fl/len(ks)
# count flat bands in the undeformed spectrum
k=ks[17]; ph=np.abs(np.angle(np.linalg.eigvals(Vgen(k,S0)))); e=np.minimum(ph,np.pi-ph); res['folded_energies_flat_at_k']=sorted(map(float,e))
def Efull(S):
    tot=[];
    for k in ks:
        ph=np.abs(np.angle(np.linalg.eigvals(Vgen(k,S)))); e=np.sort(np.minimum(ph,np.pi-ph)); tot.append(e)
    return np.mean(tot,axis=0)
E00=Efull(S0); rows=[]
for t in [1e-3,3e-3,1e-2,3e-2,1e-1]:
    d=Efull(S0@sla.expm(t*A0))-E00
    rows.append(dict(t=t,dE_sorted=list(map(float,d))))
res['orth_sorted_band_means']=rows
json.dump(res,open('<local-path>','w'),indent=1)
for k_,v in res.items():
    print('==',k_)
    if isinstance(v,list): [print(x) for x in v]
    else: print(v)
