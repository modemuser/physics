import json, sys, itertools
import numpy as np, sympy as sp
OUT='<local-path>'
R={}
u=sp.symbols('u')
a=(1-u)/2; w=(1+u)/2
drv={'tick':1-u,'bit':1+u,'TT':(1-u)**2,'TB':1-u**2,'BB':(1+u)**2,'all':sp.Integer(1)}
Lr=(1+u)**2
def ppn(N):
    s=sp.series(N,u,0,3).removeO()
    n1=s.coeff(u,1); n2=s.coeff(u,2)
    if n1==0: return n1,n2,None,None,None
    beta=sp.nsimplify((n1**2+2*n2)/(2*n1**2))
    gam=sp.nsimplify(2/(-n1))
    return n1,n2,beta,gam,sp.nsimplify((2+2*gam-beta)/3)
def sym():
    rows=[]; hits=[]
    for D,dv in itertools.product(drv,drv):
        N=sp.simplify(drv[D]/drv[dv])
        n1,n2,b,g,p=ppn(N)
        ex_clock=sp.simplify(N-a/w)==0
        C=sp.simplify(N/Lr)
        ex_light=sp.simplify(C-a/(4*w**3))==0
        rows.append(dict(driver=D,divisor=dv,N=str(sp.factor(N)),n1=str(n1),n2=str(n2),beta=str(b),gamma=str(g),perihelion=str(p),
              N_is_a_over_w=bool(ex_clock),C_is_a_over_4w3=bool(ex_light)))
        if ex_clock: hits.append((D,dv))
    return rows,hits
rows,hits=sym()
R['table_rows']=rows; R['exact_quotient_pairs']=hits
print('pairs giving a/w exactly:',hits)
for r in rows:
    if r['divisor'] in ('all','BB') or r['N_is_a_over_w']:
        print(r['driver'],'/',r['divisor'],'N=',r['N'],'n1',r['n1'],'beta',r['beta'],'gamma',r['gamma'],'perih',r['perihelion'],r['N_is_a_over_w'],r['C_is_a_over_4w3'])
# dissociated: body N_b, hop N_h/L ; gamma from g_rr=N_b^2/C^2
diss=[]
for (Db,db),(Dh,dh) in itertools.product(itertools.product(drv,drv),itertools.product(drv,drv)):
    Nb=drv[Db]/drv[db]; Nh=drv[Dh]/drv[dh]
    if sp.simplify(Nb-a/w)==0 and sp.simplify(Nh/Lr-a/(4*w**3))==0:
        diss.append((Db,db,Dh,dh))
R['pairs_body_and_light_exact']=[list(x) for x in diss]
print('body+light exact assignments:',len(diss), [x for x in diss if x[0]==x[2] and x[1]==x[3]])
# unshared run 1675 R2: body advance B, hop B, ruler L: C = B/L = N
Nn=drv['TB']/Lr; print('unshared TB: C=',sp.simplify(Nn),'gamma:',ppn(drv['TB'])[:2],'series C',sp.series(Nn,u,0,3))
R['unshared_TB_C']=str(sp.simplify(Nn))
# series check PPN
for nm,N in [('rule a 2a',1-u),('quotient',(1-u)/(1+u)),('ladder (2a)^2',(1-u)**2),('TB',1-u**2)]:
    print(nm,[str(x) for x in ppn(N)])
# ---- MC
rng=np.random.default_rng(1683)
def arrivals(n,wbit,lam=0.0):
    if lam==0: return (rng.random(n)<wbit).astype(np.int8)  # 1 = bit
    x=np.empty(n,np.int8); x[0]=rng.random()<wbit
    r=rng.random(n)
    # two-state chain with stationary wbit and correlation lam: stay-same prob
    p_b_b=wbit+(1-wbit)*lam; p_t_b=wbit*(1-lam)
    for i in range(1,n):
        x[i]=r[i]<(p_b_b if x[i-1] else p_t_b)
    return x
mc=[]
for U in [0.1,0.3,0.6,1.0]:
    uu=U/2; wb=(1+uu)/2; al=1-wb
    x=arrivals(2_000_000,wb)
    # disjoint pairs
    pr=x[:len(x)//2*2].reshape(-1,2); s=pr.sum(1)
    TT=(s==0).mean()*4; TB=(s==1).mean()*2; BB=(s==2).mean()*4  # relative to vacuum probs 1/4,1/2,1/4
    tick=(x==0).mean()*2; bit=(x==1).mean()*2
    mc.append(dict(U=U,tick_rate=tick,pred_tick=1-uu,bit_rate=bit,TT=TT,predTT=(1-uu)**2,TB=TB,predTB=1-uu**2,BB=BB,predBB=(1+uu)**2,
      per_place=TB/BB,pred_N=al/wb,rule_b_rate=(x==0).mean()-(x==1).mean(),pred_b=al-wb,
      per_bit=(x==0).sum()/(x==1).sum()))
    print(mc[-1])
R['mc_iid']=mc
# correlated arrivals
cor=[]
for lam in [0.0,0.3,-0.3]:
    U=0.6; uu=U/2; wb=(1+uu)/2; al=1-wb
    x=arrivals(1_000_000,wb,lam)
    adj=x[1:]!=x[:-1]; TBadj=adj.mean(); BBadj=((x[1:]==1)&(x[:-1]==1)).mean()
    ratio=TBadj/BBadj  # vacuum value: TBadj=1/2, BBadj=1/4 -> 2
    # exact: P(TB adj)=2 a w (1-lam), P(BB)=w(w+a lam)
    ex=2*al*wb*(1-lam)/(wb*(wb+al*lam))/2
    # unordered pairs in a window of 64 arrivals
    nw=x[:len(x)//64*64].reshape(-1,64).sum(1); n=64-nw
    win=(n*nw).mean()/((nw*(nw-1)/2).mean())/2
    cor.append(dict(lam=lam,adjacent_TB_over_BB_over2=ratio/2,exact_adjacent=ex,window_pairs_ratio_over2=win,N=al/wb,per_bit=(x==0).sum()/(x==1).sum()))
    print(cor[-1])
R['mc_correlated']=cor
# ---- ruin / queue / record processes
def sim_queue(wb,n):
    r=rng.random(n)<wb; d=0; served=0; empty=0; bits=0
    for b in r:
        if b: d+=1; bits+=1
        else:
            if d>0: d-=1; served+=1
            else: empty+=1
    return served/bits, empty/n, served/n
def ruin_one(wb,trials,cap=400):
    ok=0
    for _ in range(trials):
        s=1
        while 0<s<cap:
            s+= 1 if rng.random()<wb else -1   # debt up on bit
        ok+= (s==0)
    return ok/trials
def records(wb,steps,paths):
    tot=0; 
    for _ in range(paths):
        st=np.where(rng.random(steps)<wb,-1,1).cumsum(); tot+=max(0,st.max())  # records of unreflected walk (S=ticks-bits)
    return tot/paths
def reset_rate(wb,n):
    r=rng.random(n)<wb; s=0; adv=0
    for b in r:
        if b: s=0
        else:
            if s==0: adv+=1
            s+=1
    return adv/n
def reflect_records(wb,n):
    r=rng.random(n)<wb; s=0; mx=0; rec=0
    for b in r:
        s=max(0,s+(-1 if b else 1))
        if s>mx: mx=s; rec+=1
    return rec/n
def restart_rate(wb,n,m):
    # attempts: S from 0, +1 tick, -1 bit; success at +1 (advance, restart); abandon at -m (restart); rate = advances per arrival
    r=rng.random(n)<wb; s=0; adv=0; att=0
    for b in r:
        s+= -1 if b else 1
        if s==1: adv+=1; s=0
        elif s==-m: s=0
    return adv/n
def restart_exact(al,wb,m):
    # gambler's ruin on [-m,1] from 0, mean duration, renewal reward
    rr=wb/al
    if abs(rr-1)<1e-12: ps=m/(m+1); 
    else: ps=(1-rr**m)/(1-rr**(m+1))
    # expected duration D from 0 on [-m,1]: use linear solve
    N=m+2; # states -m..1, absorb at ends
    A=np.zeros((m+1,m+1)); bvec=np.ones(m+1)
    # interior states s=-m+1..0 ; unknown E[s]; index i=s+m-1 (0..m-1)... simple solve
    ints=list(range(-m+1,1)); idx={s:i for i,s in enumerate(ints)}
    A=np.eye(len(ints)); 
    for s in ints:
        for ds,p in ((1,al),(-1,wb)):
            t=s+ds
            if t in idx: A[idx[s],idx[t]]-=p
    E=np.linalg.solve(A,np.ones(len(ints)))
    return ps/E[idx[0]], ps, E[idx[0]]
rq=[]
for U in [0.2,0.6,1.0]:
    uu=U/2; wb=(1+uu)/2; al=1-wb
    sv,emp,srate=sim_queue(wb,1_000_000)
    d=dict(U=U,N=al/wb,queue_cleared_per_bit=sv,queue_empty_tick_frac=emp,cleared_per_arrival=srate,ruin_one_bit=ruin_one(wb,20000),
      records_total=records(wb,3000,4000),records_pred=al/(wb-al),reset_adv_rate=reset_rate(wb,1_000_000),pred_alpha_omega=al*wb,
      reflect_record_rate=reflect_records(wb,1_000_000))
    rs=[]
    for m in (1,2,4,8):
        ex=restart_exact(al,wb,m); rs.append(dict(m=m,sim=restart_rate(wb,500_000,m),exact_rate=ex[0],p_success=ex[1],mean_dur=ex[2]))
    d['restart']=rs; rq.append(d); print(d)
# opposite sign (u<0): stable queue
for U in [-0.4]:
    uu=U/2; wb=(1+uu)/2; al=1-wb
    sv,emp,srate=sim_queue(wb,1_000_000)
    d=dict(U=U,N=al/wb,queue_cleared_per_bit=sv,empty_tick_frac=emp,pred_empty=1-wb/al,min1N=min(1,al/wb)); rq.append(d); print(d)
R['ruin_records']=rq
json.dump(R,open(OUT,'w'),indent=1,default=str)
