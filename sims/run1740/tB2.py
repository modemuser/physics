from common import *
import json, itertools
res={}
# basis of symmetric 8x8
sym=[]
for i in range(8):
    for j in range(i,8):
        E=np.zeros((8,8)); E[i,j]=E[j,i]=1; sym.append(E)
def inv_forms(Vf,ks,sign=1,tol=1e-9, pair=False):
    rows=[]
    for k in ks:
        V=Vf(k); W=Vf(-k) if pair else V
        cols=[(V.T@E@W-sign*E).ravel() for E in sym]
        rows.append(np.array(cols).T)
    M=np.vstack(rows); u,s,vh=np.linalg.svd(M); r=(s>tol*max(1,s[0])).sum()
    N=vh[r:]; return [sum(c*E for c,E in zip(v,sym)) for v in N]
rng=np.random.default_rng(11); ks=[rng.uniform(-3,3,3) for _ in range(8)]
ticks={'V* (rank3)':Vstar,'V\'_x (rank2)':lambda k: tick(k,coin((1,0,0))),
       'quaternionic S\'=Rev (diag(B,A))':lambda k: tick(k,coin(None,quat=True)),
       'S\'=-1 (-Rev D)':lambda k:-Rv@blockD(np.asarray(k,float)),
       "w' coin (rank4)":lambda k: tickM(np.asarray(k,float),Pminus+np.outer(wp,wp))}
for nm,Vf in ticks.items():
    r={}
    for sign in (1,-1):
        F=inv_forms(Vf,ks,sign)
        r['V^T eta V = %+d eta : dim'%sign]=len(F)
        sig=[]
        for E in F:
            ev=np.linalg.eigvalsh(E); sig.append((int((ev>1e-9).sum()),int((ev<-1e-9).sum())))
        r['signatures of basis elements %+d'%sign]=sig
    # general element of the space: possible signatures
    F=inv_forms(Vf,ks,1)
    if len(F)>1:
        sigs=set()
        for _ in range(300):
            c=rng.normal(size=len(F)); E=sum(ci*f for ci,f in zip(c,F)); ev=np.linalg.eigvalsh(E); sigs.add((int((ev>1e-9).sum()),int((ev<-1e-9).sum())))
        r['signatures of random invariant forms']=sorted(sigs)
    # twisted: V(k)^T eta V(-k) = +-eta
    for sign in (1,-1):
        r['V(k)^T eta V(-k) = %+d eta : dim'%sign]=len(inv_forms(Vf,ks,sign,pair=True))
    res[nm]=r
# single k: indefinite invariant forms always exist (spectral), dimension
V=Vstar(ks[0]); 
F=inv_forms(lambda k:V,[ks[0]],1); res['V* at ONE k: dim invariant symmetric forms']=len(F)
json.dump(res,open('tB2_results.json','w'),indent=1)
for k,v in res.items():
    print('==',k)
    if isinstance(v,dict):
        for a,b in v.items(): print('   ',a,b)
    else: print('  ',v)
