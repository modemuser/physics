import sys; sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>')
import numpy as np, json, time
from lib70 import *
import lib2
from lib2 import VL,VR,T1
P='<local-path>'
out={}
Bm=np.load(P+'B.npy').astype(float)
# gauge graph on M+ (hops by D5 and A3 roots)
Gm=np.zeros((64,64))
for i,e in enumerate(Mp):
    for r in Gauge:
        if ip(e,r)==-1:
            t=add(e,r); assert t in Midx; Gm[i,Midx[t]]+=1
out['gauge_graph_symmetric']=bool(np.allclose(Gm,Gm.T)); out['gauge_degree']=sorted(set(Gm.sum(1).tolist()))
# M- gauge graph = negation image => same matrix in the index j (f_j=-e_j)
Adj=np.block([[Gm,Bm],[Bm,Gm]])
out['full_degree']=sorted(set(Adj.sum(1).tolist()))
out['G_and_B_commute']=bool(np.allclose(Gm@Bm,Bm@Gm))
# joint spectrum
Hh=Gm+np.pi*Bm; w,V=np.linalg.eigh(Hh)
irr=[]
for val in sorted(set(np.round(w,6))):
    idx=[i for i in range(64) if abs(w[i]-val)<1e-6]
    v=V[:,idx]; g=float(np.trace(v.T@Gm@v)/len(idx)); b=float(np.trace(v.T@Bm@v)/len(idx))
    from fractions import Fraction as Fr
    irr.append((len(idx),Fr(g).limit_denominator(1000),Fr(b).limit_denominator(1000)))
out['irreps_(dim, g=eigenvalue of 13-regular gauge graph, beta=eigenvalue of crossing biadjacency B)']=[(n,str(g),str(b)) for n,g,b in irr]
print('irreps',[(n,str(g),str(b)) for n,g,b in irr])
out['full_adjacency_eigs_(g+-beta)/28']={str(Fr(x).limit_denominator(1000)):int(c) for x,c in Counter([float((g+s*b)/28) for n,g,b in irr for s in (1,-1) for _ in range(n)]).items()} if False else None
spec28=Counter()
for n,g,b in irr:
    for s in (1,-1): spec28[(g+s*b)/28]+=n
out['full_adjacency_over_28_spectrum']={str(k):v for k,v in sorted(spec28.items(),reverse=True)}
print('A/28 spectrum',out['full_adjacency_over_28_spectrum'])
def arc_walk(Adjm,phi,sides,coin_d=None):
    n=len(Adjm); arcs=[(v,w) for v in range(n) for w in range(n) if Adjm[v,w]>0]
    idx={a:i for i,a in enumerate(arcs)}; N=len(arcs)
    W=np.zeros((N,N),complex)
    # build C (per origin) and Phi, F
    by_origin=defaultdict(list)
    for i,(v,w) in enumerate(arcs): by_origin[v].append(i)
    Cm=np.zeros((N,N),complex)
    for v,ids in by_origin.items():
        d=len(ids); Cm[np.ix_(ids,ids)]=2.0/d*np.ones((d,d))-np.eye(d)
    Ph=np.array([np.exp(1j*phi*sides[v]) for (v,w) in arcs])
    Fm=np.zeros((N,N)); 
    for i,(v,w) in enumerate(arcs): Fm[idx[(w,v)],i]=1
    return Fm@Cm@np.diag(Ph),arcs
def spectrum_cos(W,nd=6):
    ev=np.linalg.eigvals(W); c=np.cos(np.angle(ev))
    return Counter(np.round(c,nd).tolist()),np.abs(np.abs(ev)-1).max()
sides=np.array([1]*64+[-1]*64)
# ---- toy check of frame equivalence in the original frame (8-dim links, T1 on crossing)
rng=np.random.default_rng(11)
nb=6; deg=3
# random 3-regular bipartite multigraph-free via permutations
while True:
    perms=[rng.permutation(nb) for _ in range(deg)]
    Bt=np.zeros((nb,nb)); 
    for p in perms:
        for i in range(nb): Bt[i,p[i]]+=1
    if Bt.max()==1: break
Gt=np.zeros((nb,nb))  # add gauge hops: ring on each side (degree 2)
for i in range(nb): Gt[i,(i+1)%nb]=Gt[(i+1)%nb,i]=1
Adjt=np.block([[Gt,Bt],[Bt.T,Gt]]); nt=2*nb
k=np.array([.4,-.8,1.3]); VLk=VL(k); VRk=VR(k)
arcs=[(v,w) for v in range(nt) for w in range(nt) if Adjt[v,w]>0]; idx={a:i for i,a in enumerate(arcs)}; N=len(arcs)
sd=[1]*nb+[-1]*nb
def orig_frame():
    W=np.zeros((N*8,N*8),complex)
    for i,(v,w) in enumerate(arcs):
        pass
    Cb=np.zeros((N,N)); 
    byo=defaultdict(list)
    for i,(v,w) in enumerate(arcs): byo[v].append(i)
    for v,ids in byo.items():
        d=len(ids); Cb[np.ix_(ids,ids)]=2.0/d*np.ones((d,d))-np.eye(d)
    Vm=np.zeros((N*8,N*8),complex)
    for i,(v,w) in enumerate(arcs): Vm[i*8:(i+1)*8,i*8:(i+1)*8]=VLk if sd[v]==1 else VRk
    Fm=np.zeros((N*8,N*8),complex)
    for i,(v,w) in enumerate(arcs):
        j=idx[(w,v)]
        T=np.eye(8) if sd[v]==sd[w] else (T1 if sd[v]==1 else T1.T)
        Fm[j*8:(j+1)*8,i*8:(i+1)*8]=T
    return Fm@np.kron(Cb,np.eye(8))@Vm
def Lframe():
    Cb=np.zeros((N,N)); byo=defaultdict(list)
    for i,(v,w) in enumerate(arcs): byo[v].append(i)
    for v,ids in byo.items():
        d=len(ids); Cb[np.ix_(ids,ids)]=2.0/d*np.ones((d,d))-np.eye(d)
    Fm=np.zeros((N,N))
    for i,(v,w) in enumerate(arcs): Fm[idx[(w,v)],i]=1
    Vm=np.zeros((N*8,N*8),complex)
    for i,(v,w) in enumerate(arcs): Vm[i*8:(i+1)*8,i*8:(i+1)*8]=VLk if sd[v]==1 else np.linalg.inv(VLk)
    return np.kron(Fm,np.eye(8))@np.kron(Cb,np.eye(8))@Vm
a=np.linalg.eigvals(orig_frame()); b=np.linalg.eigvals(Lframe()); used=set(); mm=0
for x in a:
    d=np.abs(b-x)
    for u in used: d[u]=9
    i=int(np.argmin(d)); used.add(i); mm=max(mm,d[i])
out['toy_frame_equivalence_max_eigenvalue_dev(multiset)']=float(mm); out['toy_frame_equivalence_max_eigenphase_dev']=float(mm)
print('toy: original frame (T1 on crossing, V_R on the R side) vs L-frame (V_L^-1 on the R side), eigenphase dev',out['toy_frame_equivalence_max_eigenphase_dev'])
# ---- crossing only
Adjc=np.block([[np.zeros((64,64)),Bm],[Bm,np.zeros((64,64))]])
sg=Counter(np.round(np.linalg.svd(Bm/15,compute_uv=False),6).tolist())
res_c={}
for phi in (0.0,0.4,1.1):
    W,arcs_c=arc_walk(Adjc,phi,sides); c,dev=spectrum_cos(W)
    res_c[str(phi)]={'unitarity_dev':float(dev),'cos(omega) values with multiplicity':{str(k):v for k,v in sorted(c.items(),reverse=True)}}
    print('crossing-only phi',phi,{k:v for k,v in sorted(c.items(),reverse=True)})
out['crossing_only_scattering_walk']=res_c; out['crossing_singular_values_B/15']={str(k):v for k,v in sg.items()}
json.dump(out,open(P+'d1_results.json','w'),indent=1,default=str)
# ---- full 28-regular
if len(sys.argv)>1:
    res_f={}
    for phi in [float(x) for x in sys.argv[1:]]:
        t=time.time(); W,arcs_f=arc_walk(Adj,phi,sides); ev=np.linalg.eigvals(W); dev=np.abs(np.abs(ev)-1).max()
        c=Counter(np.round(np.cos(np.angle(ev)),5).tolist())
        res_f[str(phi)]={'unitarity_dev':float(dev),'time_s':time.time()-t,'cos(omega) values with multiplicity':{str(k):v for k,v in sorted(c.items(),reverse=True)}}
        np.save(P+'ev_full_phi%.3f.npy'%phi,ev)
        print('full phi',phi,'distinct cos',len(c),res_f[str(phi)]['time_s'],flush=True)
    json.dump(res_f,open(P+'d2_results_%s.json'%('_'.join(sys.argv[1:])),'w'),indent=1,default=str)
