import numpy as np, json, sys, time
from lib import Net, U
rng=np.random.default_rng(12960)
def popcount64(x):
    x=x.astype(U); c=np.zeros(x.shape,dtype=np.int64)
    for i in range(64): c+=((x>>U(i))&U(1)).astype(np.int64)
    return c
def find_cycles(net,B,cap):
    L=net.L
    p=rng.integers(0,2**63,B,dtype=np.uint64)&net.mask; q=rng.integers(0,2**63,B,dtype=np.uint64)&net.mask; r=rng.integers(0,2**63,B,dtype=np.uint64)&net.mask
    seen=[dict() for _ in range(B)]; done=[None]*B; ndone=0
    traj=[[] for _ in range(B)]
    for lap in range(cap):
        for i in range(B):
            if done[i] is None:
                s=(int(p[i]),int(q[i]),int(r[i]))
                if s in seen[i]:
                    st=seen[i][s]; done[i]=(st,lap-st,traj[i][st:]); ndone+=1
                else: seen[i][s]=lap; traj[i].append(s)
        if ndone==B: break
        p,q,r=net.F(p,q,r)
    cycles={}; info=[]
    for i in range(B):
        if done[i] is None: info.append(None); continue
        st,cl,cs=done[i]
        canon=min(cs); cycles.setdefault(canon,cs)
        info.append((st,cl,canon))
    return cycles,info
def classify(net,cycles,cyc_of,A,Bq,Tset):
    A=list(A);Bq=list(Bq)
    for _ in range(Tset): A=list(net.F(*A)); Bq=list(net.F(*Bq))
    res=[]
    for i in range(len(A[0])):
        sa=(int(A[0][i]),int(A[1][i]),int(A[2][i])); sb=(int(Bq[0][i]),int(Bq[1][i]),int(Bq[2][i]))
        if sa==sb: res.append('clean_exact')
        elif sb in cyc_of and sa in cyc_of: res.append('same_cycle_shifted' if cyc_of[sb]==cyc_of[sa] else 'other_cycle')
        else: res.append('unsettled')
    return res
def partb(L,SH,P,B=60,cap=3000,nflip=400):
    net=Net(L,SH,P); n=3*L; t0=time.time()
    cycles,info=find_cycles(net,B,cap)
    cyc_of={}
    big=0
    for cid,(canon,cs) in enumerate(cycles.items()):
        if len(cs)>20000: big+=1
        for s in cs: cyc_of[s]=cid
    ok=[x for x in info if x is not None]
    out={'L':L,'SH':SH,'P':P,'n':n,'starts':B,'cap_laps':cap,'starts_reaching_a_cycle':len(ok),
         'distinct_cycles_found':len(cycles),'cycle_lengths':sorted(len(c) for c in cycles.values())[:30],
         'states_on_cycles_found':int(sum(len(c) for c in cycles.values())),
         'transient_laps_mean':float(np.mean([x[0] for x in ok])) if ok else None,'transient_laps_max':int(max(x[0] for x in ok)) if ok else None}
    # flips on cycle states
    if cycles and len(ok)>0:
        css=[s for c in cycles.values() for s in c]
        idx=rng.integers(0,len(css),nflip); ks=rng.integers(0,P,nflip); bs=rng.integers(0,n,nflip)
        a0=[np.array([css[i][j] for i in idx],dtype=U) for j in range(3)]
        A=[x.copy() for x in a0]
        for k in range(P):
            m=ks==k
        # per-element offset: advance each by its own k ticks: do grouped
        Af=[np.zeros(nflip,dtype=U) for _ in range(3)]; Bf=[np.zeros(nflip,dtype=U) for _ in range(3)]
        for k in range(P):
            sel=np.where(ks==k)[0]
            if len(sel)==0: continue
            a=[x[sel].copy() for x in a0]
            for j in range(k): a,_=net.step(*a,j==0)
            f=[x.copy() for x in a]; b=bs[sel]
            for sl in range(3):
                m=(b//L)==sl; f[sl][m]^=(U(1)<<(b[m]%L).astype(U))
            for j in range(k,P): a,_=net.step(*a,j==0); f,_=net.step(*f,j==0)
            for sl in range(3): Af[sl][sel]=a[sl]; Bf[sl][sel]=f[sl]
        Tset=2*out['transient_laps_max']+10
        res=classify(net,cycles,cyc_of,Af,Bf,Tset)
        from collections import Counter
        c=Counter(res); out['flip_sample']=nflip; out['flip_Tset']=Tset
        for k in ['clean_exact','same_cycle_shifted','other_cycle','unsettled']: out['frac_'+k]=c[k]/nflip
    out['secs']=round(time.time()-t0,1)
    return out,net,cycles,cyc_of,info
def partd(net,cycles,cyc_of,info,kflip,laps=100,nstart=30,settle=None):
    L=net.L;n=3*L;P=net.P
    css=[s for c in cycles.values() for s in c]
    ticks=((laps*L+P-1)//P)*P
    idx=rng.integers(0,len(css),nstart)
    a=[np.array([css[i][j] for i in idx],dtype=U) for j in range(3)]; f=[x.copy() for x in a]
    jf=0; eqlap=0; nb=0; ham=[]
    for t in range(ticks):
        if t>0 and t%kflip==0:
            f=list(f); b=(jf*37+11)%n; jf+=1; sl=b//L
            f[sl]=f[sl]^(U(1)<<U(b%L))
        a,_=net.step(*a,t%P==0); f,_=net.step(*f,t%P==0)
        if (t+1)%P==0:
            e=(a[0]==f[0])&(a[1]==f[1])&(a[2]==f[2]); eqlap+=int(e.sum()); nb+=nstart
            ham.append(float(sum(popcount64(a[s]^f[s]) for s in range(3)).mean()))
    Tset=settle
    res=classify(net,cycles,cyc_of,a,f,Tset)
    from collections import Counter
    c=Counter(res)
    return {'k_ticks':kflip,'flips_total':jf,'flips_per_lap':L/kflip,'frac_boundaries_equal_to_clean':eqlap/nb,'mean_hamming_over_run':float(np.mean(ham)),'hamming_at_end_mean':ham[-1],
            **{'end_'+k:c[k]/nstart for k in ['clean_exact','same_cycle_shifted','other_cycle','unsettled']}}
if __name__=='__main__':
    which=sys.argv[1]; out=[]
    SHA=[-1,1,-1]
    if which=='b':
        for L,SH,P,cap in [(16,SHA,8,20000),(16,SHA,16,20000),(16,SHA,32,20000),(16,SHA,64,20000),(16,SHA,17,20000),
                           (32,SHA,16,8000),(32,SHA,32,8000),(32,SHA,64,8000),(32,SHA,128,8000),(32,SHA,33,8000),
                           (64,SHA,32,3000),(64,SHA,64,3000),(64,SHA,128,3000),(64,SHA,256,3000),(64,SHA,65,3000),
                           (7,SHA,7,20000),(9,SHA,9,20000),(15,SHA,15,20000),(16,[0,1,-1],16,20000),(32,[0,1,-1],32,8000)]:
            d,*_=partb(L,SH,P,cap=cap); out.append(d); print(json.dumps(d),flush=True)
        json.dump(out,open('partb.json','w'),indent=1)
    if which=='d':
        for L,SH,P,cap in [(8,SHA,8,20000),(8,SHA,4,20000),(8,SHA,16,20000),(16,SHA,16,20000),(16,SHA,8,20000),(16,SHA,32,20000),(32,SHA,32,8000)]:
            d0,net,cycles,cyc_of,info=partb(L,SH if False else SHA,P,cap=cap,B=40,nflip=50)
            if not cycles: continue
            settle=2*d0['transient_laps_max']+10
            rows=[]
            for k in [8,16,32,64,128]:
                rows.append(partd(net,cycles,cyc_of,info,k,settle=settle)); print(L,P,rows[-1],flush=True)
            out.append({'L':L,'P':P,'transient_laps_max':d0['transient_laps_max'],'cycles_found':d0['distinct_cycles_found'],'settle_laps':settle,'rows':rows})
        json.dump(out,open('partd.json','w'),indent=1)
