import numpy as np, json, time, sys
OUT={}
def cartan(N):
    A=np.zeros((N,N),dtype=np.int64)
    for i in range(N): A[i,i]=2
    def e(a,b): A[a-1,b-1]=-1; A[b-1,a-1]=-1
    e(1,3); e(2,4)
    for i in range(3,N): e(i,i+1)
    return A
def affine9():
    return cartan(9)
def pos_roots(A,H):
    """positive real roots by height <=H via height-raising reflections; returns list lev[h-1]"""
    N=len(A); buckets=[set() for _ in range(H+1)]
    for i in range(N):
        v=[0]*N; v[i]=1; buckets[1].add(tuple(v))
    for h in range(1,H+1):
        for b in list(buckets[h]):
            bv=np.array(b,dtype=np.int64); c=A@bv
            for i in range(N):
                if c[i]<0:
                    nh=h-int(c[i])
                    if nh<=H:
                        w=bv.copy(); w[i]-=c[i]; buckets[nh].add(tuple(w))
    return [np.array(sorted(buckets[h]),dtype=np.int64).reshape(-1,N) for h in range(1,H+1)]
def fusion(A,lev,steps,both=False):
    """depth d(beta): min over beta=g+g' (g.g'=-1) of 1+max(d g,d g'); simples depth 0. returns counts per depth."""
    N=len(A)
    R=np.concatenate(lev); hts=np.concatenate([np.full(len(l),h+1) for h,l in enumerate(lev)])
    n=len(R); idx={tuple(r):i for i,r in enumerate(R)}
    depth=np.full(n,10**6); depth[hts==1]=0
    # fixed-point style: compute by increasing d; candidate pairs (i,j) with i<=j, heights sum<=H, (g,g')=-1
    GA=R@A
    pairs_i=[];pairs_j=[];tgt=[]
    t0=time.time()
    for i in range(n):
        rem=hts<=lev.__len__()-hts[i]
        js=np.nonzero(rem)[0]
        js=js[js>=i]
        if len(js)==0: continue
        ok=(GA[i]@R[js].T if False else (R[js]@GA[i]))==-1
        for j in js[ok]:
            k=idx.get(tuple(R[i]+R[j]))
            if k is None: continue
            pairs_i.append(i); pairs_j.append(j); tgt.append(k)
    pi=np.array(pairs_i); pj=np.array(pairs_j); tg=np.array(tgt)
    print('pairs',len(pi),'time',time.time()-t0,flush=True)
    for d in range(1,steps+1):
        cand=1+np.maximum(depth[pi],depth[pj])
        newd=np.full(n,10**6); np.minimum.at(newd,tg,cand)
        upd=np.minimum(depth,newd)
        if (upd==depth).all(): break
        depth=upd
    return R,hts,depth
def report(name,A,H,steps=8):
    lev=pos_roots(A,H)
    counts=[len(l) for l in lev]
    R,hts,depth=fusion(A,lev,steps)
    mx=depth[depth<10**6].max()
    res={'height_counts':counts,'total':len(R),'depth_hist':{},'cum_by_depth':{}}
    cum=0
    for d in range(0,int(mx)+1):
        sel=depth==d
        cum+=int(sel.sum())
        res['depth_hist'][d]=int(sel.sum()); res['cum_by_depth'][d]={'N':cum,'maxheight':int(hts[depth<=d].max()),'N_in_cap_heights<=2^d':int(((hts<=2**d)).sum())}
    print(name,'per-height counts',counts[:H]); print(' depth: new / cumulative N / max height present / all roots of height<=2^d:')
    for d in res['cum_by_depth']: print('   d=%s new=%d cum=%d maxht=%d all(ht<=2^d)=%d'%(d,res['depth_hist'][d],res['cum_by_depth'][d]['N'],res['cum_by_depth'][d]['maxheight'],res['cum_by_depth'][d]['N_in_cap_heights<=2^d']))
    return res
OUT['E8']=report('E8 (positive roots from simple roots)',cartan(8),30)
OUT['E9']=report('E9 affine',cartan(9),64)
OUT['E10']=report('E10',cartan(10),12)
OUT['E11']=report('E11',cartan(11),9)
OUT['E12']=report('E12',cartan(12),8)
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
