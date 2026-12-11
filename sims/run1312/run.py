import json, sys
from fractions import Fraction as F
sys.path.insert(0, '<local-path>')

def ring(L, n, ph):
    return [1 if (i - ph) % n == 0 else 0 for i in range(L)]
def stepR(s): L=len(s); return [s[(i-1)%L] for i in range(L)]
def stepL(s): L=len(s); return [s[(i+1)%L] for i in range(L)]

def events(L, n, p, q, phR, phL, x0=0, periods=1):
    """per tick: (kind, k, siteboth) kind 'L' = right step met k left-movers; 'R' = left step met k right-movers.
    siteboth = both streams hold a one at the observer's site before the step."""
    r=(q+p)//2; l=(q-p)//2
    sR=ring(L,n,phR); sL=ring(L,n,phL); x=x0; T=q*L*n*periods; ev=[]
    for t in range(T):
        right=((t+1)*r)//q>(t*r)//q
        both = sR[x%L] & sL[x%L]
        if right: ev.append(('L', sL[x%L]+sL[(x+1)%L], both)); x+=1
        else:     ev.append(('R', sR[x%L]+sR[(x-1)%L], both)); x-=1
        sR=stepR(sR); sL=stepL(sL)
    return ev, T

PQ=((0,2),(1,3),(1,5),(3,5),(2,6),(5,7),(3,9),(7,9))
res={"a":[], "b":[], "c":[], "d":[], "e":[]}

# (a) coincidence at the observer
for (L,n) in ((60,3),(60,4),(60,5),(120,6)):
  for (p,q) in PQ:
    v=F(p,q); cs=[]
    for (phR,phL) in ((0,0),(0,1),(1,0),(1,1),(2%n,0),(0,3%n)):
        ev,T=events(L,n,p,q,phR,phL)
        link_same_tick = sum(1 for e in ev if False)  # one kind a tick: a same-tick link coincidence is impossible
        site = sum(e[2] for e in ev)
        cs.append(F(site,T))
    avg=sum(cs)/len(cs)
    res["a"].append(dict(L=L,n=n,v=str(v),site_coincidence_rates=[str(c) for c in cs],avg_over_6_phases=str(avg),rho2=str(F(1,n*n)),link_same_tick=0))
    print("a",L,n,v,sorted(set(str(c) for c in cs)),"avg",avg,"rho^2",F(1,n*n))

# (b) window coincidence: window of w ticks contains a right-mover meeting and a left-mover meeting
def window_rates(ev,w):
    T=len(ev); has=lambda t,k: ev[t%T][0]==k and ev[t%T][1]>0
    sl=0; dj=0
    for t in range(T):
        ok = any(has(t-i,'R') for i in range(w)) and any(has(t-i,'L') for i in range(w))
        sl+=ok
    for s in range(0,T-T%w,w):
        ok = any(has(s+i,'R') for i in range(w)) and any(has(s+i,'L') for i in range(w))
        dj+=ok
    return F(sl,T), F(dj,(T//w)*w)
L,n=60,3
for (p,q) in PQ:
  v=F(p,q); row={"v":str(v)}
  ev,T=events(L,n,p,q,0,0)
  for w in (2,3,4,6):
      sl,dj=window_rates(ev,w); row[f"w{w}_sliding"]=str(sl); row[f"w{w}_disjoint_per_tick"]=str(dj)
  res["b"].append(row); print("b",row)

# (c) alternation clock: a latch: set by a right-mover, set by a left-mover; ticks when both set, then clears
def alternation(ev, periods_try=40):
    state=(False,False); cyc=0; T=len(ev); seen={}; hist=[]
    for k in range(periods_try):
        if state in seen: break
        seen[state]=k; hist.append(cyc)
        for e in ev:
            if e[1]>0:
                if e[0]=='R': state=(True,state[1])
                else: state=(state[0],True)
                if state==(True,True): cyc+=1; state=(False,False)
    k0=seen[state] if state in seen else None
    if k0 is None: return None
    per=k-k0   # periods in the cycle
    return F(cyc-hist[k0], per*T)
for (L,n) in ((60,3),(60,4),(60,5)):
  for (p,q) in PQ:
    v=F(p,q); rho=F(1,n); a=rho*(1-v); b=rho*(1+v)
    ev,T=events(L,n,p,q,0,0)
    r_=alternation(ev)
    ev2,_=events(L,n,p,q,1%n,2%n,5)
    r2=alternation(ev2)
    res["c"].append(dict(L=L,n=n,v=str(v),rate=str(r_),rate_phase2=str(r2),a=str(a),b=str(b),min_ab=str(min(a,b)),
      harm=str(2*a*b/(a+b)) if a+b else None,half_harm=str(a*b/(a+b)), geo2=str(a*b)))
    print("c",L,n,v,"rate",r_,r2,"a",a,"b",b,"min",min(a,b),"ab/(a+b)",a*b/(a+b))

# (d) windows closing when the pair count N_R * N_L (every right-mover met with every left-mover met) reaches K
def pair_windows(ev,K,periods=None):
    T=len(ev); NR=NL=0; n_win=0; t=0
    # run over enough periods
    reps=max(1, 4000//T+3)
    for rep in range(reps):
        for e in ev:
            t+=1
            if e[0]=='R': NR+=e[1]
            else: NL+=e[1]
            if NR*NL>=K: n_win+=1; NR=NL=0
    return F(n_win,t)
for (L,n) in ((60,2),(60,3)):
  for K in (4,16,64,256,1024):
    base=None; row={"L":L,"n":n,"K":K,"rel":{}}
    for (p,q) in ((0,2),(1,3),(3,5),(8,10),(7,9)):
        ev,T=events(L,n,p,q,0,0)
        # many periods of the same sequence: use ev repeated
        rate=pair_windows(ev*max(1,(30*K)//max(1,T//n))  ,K)
        v=F(p,q); rho=F(1,n)
        pred_cont=float(rho*(1-v*v)**0.5)/(K**0.5)
        if base is None: base=rate
        row["rel"][str(v)]=dict(rate=float(rate), ratio_to_rest=float(rate/base), sqrt_1mv2=float((1-v*v)**0.5), one_minus_v2=float(1-v*v), cont=pred_cont)
    res["d"].append(row); print("d",L,n,K,{k:(round(x['ratio_to_rest'],4),round(x['sqrt_1mv2'],4)) for k,x in row["rel"].items()})

# (e) pair of zigzag walkers in an empty net. A meeting = the separation changes sign (same site or swap over a link)
def zig(NR,NL,T,shift,x0=0):
    per=NR+NL; xs=[x0]
    for t in range(T):
        xs.append(xs[-1]+(1 if (t+shift)%per<NR else -1))
    return xs
def pair(NR,NL,shift,d,T):
    a=zig(NR,NL,T,0,0); b=zig(NR,NL,T,shift,d)
    s=[a[t]-b[t] for t in range(T+1)]
    m=0; last=0
    for t in range(T+1):
        sg=(s[t]>0)-(s[t]<0)
        if sg!=0:
            if last!=0 and sg!=last: m+=1
            last=sg
    return m, (max(s)-min(s))/2, s
print("e")
res["e_amp"]=[]
for (p,q) in ((0,1),(1,3),(3,5),(4,5),(5,13),(12,13),(8,17)):
    v=F(p,q)
    for A in (1,2,3):
        NR=A*(q+p); NL=A*(q-p); per=NR+NL
        bestm=None
        for shift in (NR,NL,per//2):
          for d in range(-2*per,2*per+1):
            m,amp,s=pair(NR,NL,shift,d,per*40)
            if bestm is None or (m,-abs(d))>(bestm[0],-abs(bestm[3])): bestm=(m,amp,shift,d)
        m,amp,shift,d=bestm
        res["e_amp"].append(dict(v=str(v),A=A,NR=NR,NL=NL,period=per,meet_rate=str(F(m,per*40)),two_over_period=str(F(2,per)),amplitude_of_separation=amp,shift=shift,d=d,
                 sum=NR+NL,product=NR*NL))
        print("e",v,"A",A,"legs",NR,NL,"per",per,"meet rate",F(m,per*40),"2/per",F(2,per),"amp",amp,"shift",shift,"d",d,"N_R(1-v)",NR*(1-v),"sqrt(NRNL)",(NR*NL)**.5)
# meet-turn only: ring, reversal at every meeting; line
def meet_turn(L,T,x1,x2,ring=True):
    d1,d2=1,-1; m=0; pos=[]; mt=[]
    for t in range(T):
        # check meeting between positions and next
        n1=x1+d1; n2=x2+d2
        if ring: n1%=L; n2%=L
        # meeting: same site after step, or swap
        swap=(n1==x2 and n2==x1)
        same=(n1==n2)
        if same or swap:
            m+=1; mt.append(t); d1,d2=-d1,-d2
        x1,x2=n1,n2
    return m,mt
for L in (12,30,60):
    m,mt=meet_turn(L,6*L,0,L//2 - 0,True) if False else meet_turn(L,6*L,0,L//2,True)
    res["e"].append(dict(meet_turn_ring=L,T=6*L,meetings=m,times=mt[:8]))
    print("e ring",L,m,mt[:8])
m,mt=meet_turn(10**6,1000,0,10,False)
res["e"].append(dict(meet_turn_line=True,meetings=m,times=mt))
print("e line",m,mt)
json.dump(res,open('<local-path>','w'),indent=1)
