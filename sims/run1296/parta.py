import numpy as np, json, sys, time
from lib import Net, U
rng=np.random.default_rng(1296)

def recurrent(net,cap=20000):
    L=net.L; n=3*L; N=1<<n
    k=np.arange(N,dtype=U)
    p,q,r=net.unkey(k); sizes=[N]
    while True:
        p,q,r=net.F(p,q,r)
        keys=np.unique(net.key(p,q,r)); sizes.append(len(keys))
        if sizes[-1]==sizes[-2] or len(sizes)>cap: break
        p,q,r=net.unkey(keys)
    return keys,sizes   # keys sorted unique = S_last

def cycles(net,R):
    p,q,r=net.unkey(R); p,q,r=net.F(p,q,r)
    img=np.searchsorted(R,net.key(p,q,r))
    assert (R[img]==net.key(p,q,r)).all() and len(np.unique(img))==len(R)
    cid=-np.ones(len(R),dtype=np.int64); lens=[]; c=0
    for i in range(len(R)):
        if cid[i]<0:
            j=i; m=0
            while cid[j]<0: cid[j]=c; j=img[j]; m+=1
            lens.append(m); c+=1
    return cid,lens,img

def flips(net,R,cid,Tset,cap,rng):
    L=net.L; n=3*L; P=net.P
    tot=len(R)*P*n
    if tot<=cap:
        xs,ks,bs=np.meshgrid(np.arange(len(R)),np.arange(P),np.arange(n),indexing='ij')
        xs,ks,bs=xs.ravel(),ks.ravel(),bs.ravel(); exh=True
    else:
        xs=rng.integers(0,len(R),cap);ks=rng.integers(0,P,cap);bs=rng.integers(0,n,cap); exh=False
    cnt={'clean_exact':0,'same_cycle_shifted':0,'other_cycle':0}; tclean=[]; tapediff=[]; nd=0
    seen_eq=0
    # group by offset k (ticks done before flip)
    tapeshow=0; tapeshow_clean=0; ncl=0; rebuilt_ok=0; rebuilt_n=0
    for k in range(P):
        sel=np.where(ks==k)[0]
        if len(sel)==0: continue
        x=R[xs[sel]]; p,q,r=net.unkey(x); b=bs[sel]
        a=[p,q,r]
        for j in range(k): (a[0],a[1],a[2]),_=net.step(a[0],a[1],a[2],j==0)
        # flip bit b in the concatenated state (slot = b//L, place = b%L)
        f=[a[0].copy(),a[1].copy(),a[2].copy()]
        for sl in range(3):
            m=(b//L)==sl
            f[sl][m]^=(U(1)<<(b[m]%L).astype(U))
        A=a;B=f
        tpA=[];tpB=[]
        for j in range(k,P):
            A,ta=net.step(*A,j==0); B,tb=net.step(*B,j==0)
            if ta is not None: tpA.append(ta); tpB.append(tb)
        # tape of this lap's wall happened only if k==0
        diffcount=np.zeros(len(sel),dtype=np.int64)
        for ta,tb in zip(tpA,tpB): diffcount+= (ta!=tb)
        eq_t=-np.ones(len(sel),dtype=np.int64)
        e0=(A[0]==B[0])&(A[1]==B[1])&(A[2]==B[2]); eq_t[e0]=0
        for lap in range(1,Tset+1):
            ta=[];tb=[]
            A=net.F(*A,ta); B=net.F(*B,tb)
            diffcount+=(ta[0]!=tb[0])
            e=(A[0]==B[0])&(A[1]==B[1])&(A[2]==B[2])
            new=e&(eq_t<0); eq_t[new]=lap
        ka=net.key(*A); kb=net.key(*B)
        eq=ka==kb
        ia=np.searchsorted(R,ka); ib=np.searchsorted(R,kb)
        ia=np.minimum(ia,len(R)-1); ib=np.minimum(ib,len(R)-1)
        inA=(R[ia]==ka); inB=(R[ib]==kb)
        assert inA.all() and inB.all(), "not settled: raise Tset"
        same=cid[ia]==cid[ib]
        cnt['clean_exact']+=int(eq.sum()); cnt['same_cycle_shifted']+=int((same&~eq).sum()); cnt['other_cycle']+=int((~same).sum())
        tclean+=list(eq_t[eq]); 
        tapeshow+=int((diffcount>0).sum()); tapeshow_clean+=int(((diffcount>0)&eq).sum()); ncl+=int(eq.sum())
    N=sum(cnt.values())
    out={'flips':N,'exhaustive':exh,**{k:v/N for k,v in cnt.items()},
         'mean_laps_to_clean_when_clean':float(np.mean(tclean)) if tclean else None,
         'frac_flips_with_any_tape_difference':tapeshow/N,
         'frac_of_clean_flips_with_tape_difference':(tapeshow_clean/ncl) if ncl else None}
    return out

def run(L,SH,P,cap=300000,tag=''):
    net=Net(L,SH,P); n=3*L; t0=time.time()
    R,sizes=recurrent(net)
    forget=len(sizes)-2
    if len(sizes)>20000:
        return {'L':L,'SH':SH,'P':P,'converged':False,'size_after_cap':int(sizes[-1])}
    cid,lens,img=cycles(net,R)
    d={'L':L,'SH':SH,'P':P,'n':n,'R':int(len(R)),'log2_R':float(np.log2(len(R))),'laps_to_forget':forget,
       'sizes_first':[int(x) for x in sizes[:6]],'bits_lost_first_laps':[float(np.log2(sizes[i]/sizes[i+1])) for i in range(min(6,len(sizes)-1))],
       'n_cycles':len(lens),'cycle_lengths_hist':{str(k):int(v) for k,v in zip(*np.unique(lens,return_counts=True))},
       'R_times_(n+1)_over_2^n':float(len(R)*(n+1)/2**n)}
    d.update(flips(net,R,cid,forget+3,cap,rng)); d['secs']=round(time.time()-t0,1); return d

if __name__=='__main__':
    res=[]
    SHA=[-1,1,-1]; SHB=[0,1,-1]
    cfgs=[]
    for L in [4,5,6,7,8]:
        Ps=sorted({max(1,L//2),L,2*L,4*L,1,L+1})
        for P in Ps: cfgs.append((L,SHA,P))
    for L in [4,6,8]:
        for P in sorted({max(1,L//2),L,2*L,4*L}): cfgs.append((L,SHB,P))
    only=int(sys.argv[1]) if len(sys.argv)>1 else None
    lmax=int(sys.argv[2]) if len(sys.argv)>2 else 8
    for i,(L,SH,P) in enumerate(cfgs):
        if L>lmax: continue
        if (L==8) and only is not None and only!=8: continue
        d=run(L,SH,P); res.append(d); print(json.dumps(d),flush=True); json.dump(res,open(f'parta_L{lmax}.json','w'),indent=1)
    json.dump(res,open(f'parta_L{lmax}.json','w'),indent=1)
