import sys, importlib.util, json, numpy as np, itertools
sys.path.insert(0,'<local-path>')
spec=importlib.util.spec_from_file_location('lib78','<local-path>'); m78=importlib.util.module_from_spec(spec)
sys.path.insert(0,'<local-path>'); spec.loader.exec_module(m78)
g=vars(m78)
R={}
# matter roots in E12 coordinates
Mp=g['Mp']; emb=g['emb']; nv=g['nv']; G12=g['G12']; refl12=g['refl12']; decomp=g['decomp']; ip12=g['ip12']
theta=g['theta']; copy_of=g['copy_of']; d5w=g['d5w']
alpha_idx=7   # E12 node index of the affine node n1-theta
def root_vec(i,e): return nv[i]+emb(e)
# s_alpha on one-link matter roots n_1 + e (link 1 = nv[0]); also pure E8 roots
def act(v): return refl12(alpha_idx,v)
rows=[]
cnt={'c1c2 fixed':0,'c3->(n1,c4)':0,'pure c4->pure? (n1 removed)':0}
res={'link1':[],'pure':[]}
for e in Mp:
    c=copy_of[e]
    v=nv[0]+emb(e); w=act(v); lk,e8=decomp(w)
    res['link1'].append((c,lk,tuple(e8)==tuple(e),))
    # E8 part vs e - theta
    e8t=tuple(e8); 
    thv=np.array(theta)
    res.setdefault('e8diff',[]).append((c,tuple(np.array(e8t)-np.array(e)).__repr__()))
    vp=emb(e); wp=act(vp); lp,e8p=decomp(wp); res['pure'].append((c,lp,tuple(np.array(e8p)-np.array(e)).__repr__()))
from collections import Counter
R['s_alpha on n1+e (matter roots, link 1): (copy, link content after, E8 part unchanged)']={str(k):v for k,v in Counter(res['link1']).items()}
R['E8-part change under s_alpha on n1+e, by copy']={str(k):v for k,v in Counter(res['e8diff']).items()}
R['s_alpha on pure E8 roots of M+: (copy, link content after, E8 change)']={str(k):v for k,v in Counter(res['pure']).items()}
# D5 weights unchanged (theta orthogonal to D5 simples): check on all copy-3 roots
ok=True
for e in Mp:
    if copy_of[e]==2:
        v=nv[0]+emb(e); lk,e8=decomp(act(v)); e8=tuple(e8)
        ok&= d5w(e8)==d5w(e)
R['copy-3 roots: D5 weight (member, charges) of the image equals the original']=bool(ok)
R['theta orthogonal to the five D5 simple roots']=[int(g['ip'](theta,b)) for b in g['D5']]
# ---- the family operator on the seven-cycle orbit objects: 0,1,2 = pure c1,c2,c3 ; 3 = (n1,c4) (image of c3 under s_alpha)
sys.path.insert(0,'<local-path>')
from lib89 import Mfam, Qkoide
M=Mfam(2/9)
Mx=np.zeros((4,4),complex); Mx[:3,:3]=M
S=np.eye(4)[[0,1,3,2]]                   # s_alpha: swaps object c3 and (n1,c4)
Mp_=S@Mx@S
R['M on {c1,c2,c3} and its affine image on {c1,c2,(n1,c4)}: commutator norm']=float(np.abs(Mx@Mp_-Mp_@Mx).max())
R['[M, S M S] for M embedded; S M S == M ? (dev)']=float(np.abs(Mx-Mp_).max())
# the invariant (even) operator
Mi=(Mx+Mp_)  # sum of the two frames
w=np.linalg.eigvalsh(Mi)
R['M+SMS (two frames added) eigenvalues']=np.round(w,5).tolist()
# project onto even sector: basis c1,c2,(c3+c4)/sqrt2
V=np.zeros((4,3)); V[0,0]=1; V[1,1]=1; V[2,2]=V[3,2]=1/np.sqrt(2)
Ec=V.T@Mx@V
R['M compressed to the S-even sector (c1,c2,(c3+c4)/sqrt2): eigenvalues vs lambda_n']=[np.round(np.linalg.eigvalsh((Ec+Ec.conj().T)/2),5).tolist(),np.round(np.linalg.eigvalsh(M),5).tolist()]
# quotient identification: copy 4 with link n1 IS copy 3, one tick later: gauge phase e^{-i nu}
nu=0.17
Dg=np.diag([1,1,np.exp(-1j*nu)])
R['quotient with the T-phase of the displaced state: spectrum of Dg M Dg^dag vs M (max dev)']=float(np.abs(np.linalg.eigvalsh(Dg@M@Dg.conj().T)-np.linalg.eigvalsh(M)).max())
# flux invariant under the rephasing
a=(Dg@M@Dg.conj().T); 
R['loop product M10 M21 M02 (1->2->3->1) before and after the rephasing (gauge invariant)']=[float(np.angle(M[1,0]*M[2,1]*M[0,2])),float(np.angle(a[1,0]*a[2,1]*a[0,2]))]
# overlap: the sum of events on the four-copy square (c1 c2 c3 c4') vs triangle
json.dump(R,open('<local-path>','w'),indent=1,default=str)
for k_,v in R.items(): print(k_,':',json.dumps(v,default=str)[:700])
