"""Run 1675: can the ruler (2w)^2 and the clock on the hop w/a be derived from events of two?
Usage: run.py PART  with PART in {ana, mc, orbit, misc}.  Writes <local-path>
"""
import sys, json, numpy as np, sympy as sp
OUTDIR='<local-path>'
part=sys.argv[1]
U=sp.symbols('U')
al=(1-U/2)/2; om=(1+U/2)/2
def ser(e,n=4): return sp.series(sp.simplify(e),U,0,n).removeO()

# ---------------------------------------------------------------- ana: exact crossing times relative to empty space, K, second order
if part=='ana':
    d=sp.symbols('d')
    need=4*om**3/al                      # relative crossing time of Schwarzschild rule: psi^2 places x w/a ticks
    cands={
     'ruler alone: psi^2 places, one tick-independent step each':4*om**2,
     'BB places + advance on a tick ARRIVAL (1/(2a))':4*om**2/(2*al),
     'BB places + advance on TB event (1/(4aw))':4*om**2/(4*al*om),
     'BB places + advance on TT event (1/(4a^2))':4*om**2/(4*al**2),
     'no ruler + TT event':1/(4*al**2),
     'no ruler + TB event':1/(4*al*om),
     'no ruler + tick arrival':1/(2*al),
     'BB places + clock N per place (RULE 2, put in)':4*om**2*om/al,
     'one-count variant (places 1/N, ticks/place 1/N)':(om/al)**2,
     'race, places made ahead (BB), advance TB: psi^2/(4w(2a-w))':4*om**2/(4*om*(2*al-om)),
     'race, no ruler: 1/(4w(2a-w))':1/(4*om*(2*al-om)),
    }
    out={'needed_series':str(ser(need)), 'needed_K':float(ser(need).coeff(U,1))}
    rows=[]
    for k,v in cands.items():
        s=ser(v)
        rows.append(dict(rule=k,series=str(s),K=float(s.coeff(U,1)),c2=float(s.coeff(U,2)),c2_needed=float(ser(need).coeff(U,2))))
        print(k,'|',s,flush=True)
    out['crossing_time_rows']=rows
    # PPN for local laws E = A sqrt(m^2 + k^2/L^2): g_tt=A^2, g_rr=L^2, beta from A^2 = 1-2U+2 beta U^2, gamma from L^2 = 1 + 2 gamma U
    def ppn(A,L):
        gtt=ser(A**2); grr=ser(L**2)
        beta=sp.nsimplify(gtt.coeff(U,2)/2); gam=sp.nsimplify(grr.coeff(U,1)/2); delta=sp.nsimplify(grr.coeff(U,2)/sp.Rational(3,2))
        chk1=sp.simplify(gtt.coeff(U,1)+2)
        return dict(A=str(sp.simplify(A)),L=str(sp.simplify(L)),speed_series=str(ser(A/L)),beta=str(beta),gamma=str(gam),delta=str(delta),
                    perihelion_factor=str((2+2*gam-beta)/3), first_order_A=str(ser(A).coeff(U,1)),gtt_U1_check=str(chk1))
    N=al/om; psi2=(2*om)**2
    out['ppn']={
      'Schwarzschild rules (A=N, L=psi^2)':ppn(N,psi2),
      'events of two: TT time, BB space (A=(2a)^2, L=(2w)^2)':ppn((2*al)**2,psi2),
      'BB space, TB time (A=4aw, L=(2w)^2)':ppn(4*al*om,psi2),
      'BB space, tick arrival time (A=2a, L=(2w)^2)':ppn(2*al,psi2),
      'A = N^2 (TT/BB ratio again), L=psi^2':ppn(N**2,psi2),
    }
    for k,v in out['ppn'].items(): print(k,v,flush=True)
    # the event-type counts as a geometric ladder: TT:TB:BB = a^2 : a w : w^2
    out['ladder']=dict(TT_over_TB=str(sp.simplify(al**2/(al*om))),TB_over_BB=str(sp.simplify(al*om/om**2)),
        note='ratio of consecutive event types is N = a/w each: clock = TB/BB = TT/TB (EIN-023 dictionary in one table)')
    # speed of a node link with places K and advance rate A: A/L ; ratio TB/BB^2 etc
    out['speed_TB_over_BB2']=str(ser((4*al*om)/(4*om**2)**2*(4*om**2)/(4*om**2)))
    # race with uniform insertion: remaining fraction f' = -a/L, L = L0 + b t : t = (L0/b)(exp(b/a)-1), relative to vacuum
    a_=2*al*om; b_=om**2; L0=4*om**2   # per pair-event rates (vacuum a=1/2? a_=2aw=1/2, b=1/4); L0 in vacuum units 1 place
    t_unif=(L0/(4*b_))*(sp.exp(b_/a_)-1)  # b in relative units 4b_ so that vacuum is 1 ... (see notes)
    # careful: use rates per pair directly: b_=w^2 (places made per pair), a_=2aw (advances per pair); L0=psi^2 places
    t_raw=(L0/b_)*(sp.exp(b_/a_)-1)
    t_vac=t_raw.subs(U,0)
    s=ser(t_raw/t_vac,3)
    out['race_uniform_insertion_series']=str(s); out['race_uniform_insertion_K']=float(s.coeff(U,1)); print('uniform-insertion race',s,flush=True)
    json.dump(out,open(OUTDIR+'res_ana.json','w'),indent=1)

# ---------------------------------------------------------------- mc: arrival streams, micro-rules, first passage, ruin
if part=='mc':
    rng=np.random.default_rng(1675)
    Us=[0.0,0.1,0.3,0.6,1.0,1.5]
    NARR=1_000_000
    out={'NARR':NARR,'rows':[]}
    def stats(mask_pos, npair_units, K):
        """mean crossing time (in arrival units) of a link of K (real) places when each place needs one event of mask:
        events at positions pos (arrival index); link j ends at event number floor((j+1)K)."""
        pos=mask_pos; E=len(pos)
        nl=int(E//K)
        if nl<20: return np.nan,np.nan
        ends=np.floor((np.arange(1,nl+1))*K).astype(int)-1
        t=np.diff(np.concatenate([[0],pos[ends]]))
        # block error
        b=np.array_split(t,20); m=np.array([x.mean() for x in b])
        return float(t.mean()), float(m.std()/np.sqrt(20))
    vac={}
    for Uv in Us:
        w=(1+Uv/2)/2; a=1-w
        X=(rng.random(NARR)<w)            # True = bit
        P0=X[0::2]; P1=X[1::2]
        BBd=np.flatnonzero(P0&P1)*2+1; TTd=np.flatnonzero((~P0)&(~P1))*2+1; TBd=np.flatnonzero(P0^P1)*2+1
        # sliding pairs (overlapping): consecutive arrivals i,i+1
        S0=X[:-1]; S1=X[1:]
        TBs=np.flatnonzero(S0^S1)+1; BBs=np.flatnonzero(S0&S1)+1
        TA=np.flatnonzero(~X)+1; BA=np.flatnonzero(X)+1
        psi2=(2*w)**2
        row=dict(U=Uv,w=w,a=a)
        # per-place time (K=1 place): mean arrivals between events, relative to vacuum value (analytic vacuum: tick arrival 2, TB disjoint 4 (pairs 2 each /(1/2)), TT 8, TB sliding 2)
        row['tau_tick_arrival']=float(np.diff(np.concatenate([[0],TA])).mean()/2)
        row['tau_TB_disjoint']=float(np.diff(np.concatenate([[0],TBd])).mean()/4)
        row['tau_TB_sliding']=float(np.diff(np.concatenate([[0],TBs])).mean()/2)
        row['tau_TT_disjoint']=float(np.diff(np.concatenate([[0],TTd])).mean()/8)
        # places made: bit-bit events per arrival relative to vacuum (disjoint: 1/4 per pair=1/8 per arrival; sliding 1/4 per arrival)
        row['places_BB_disjoint']=float(len(BBd)/NARR/ (1/8))
        row['places_BB_sliding']=float(len(BBs)/NARR/(1/4))
        row['places_bits_single']=float(len(BA)/NARR/0.5)
        # analytic predictions
        row['pred']=dict(tick_arrival=1/(2*a),TB=1/(4*a*w),TT=1/(4*a*a),BB=psi2,bits=2*w,needed_tau=w/a,psi2=psi2)
        # crossing time of a link of psi2 places, relative to vacuum link of 1 place (per rule); vacuum crossing for each rule from the U=0 stream
        row['_cross']={}
        for name,pos,unit in [('BB+tick',TA,2),('BB+TBd',TBd,4),('BB+TBs',TBs,2),('BB+TT',TTd,8)]:
            m,e=stats(pos,unit,psi2)
            row['_cross'][name]=(m,e)
        vac[Uv]=row
        out['rows'].append(row)
    # normalise crossings by the U=0 value of the same rule with K=1
    base={}
    for name in ['BB+tick','BB+TBd','BB+TBs','BB+TT']:
        base[name]=vac[0.0]['_cross'][name][0]
    for row in out['rows']:
        w=row['w']; a=row['a']; psi2=(2*w)**2
        row['cross_rel']={k:(v[0]/base[k],v[1]/base[k]) for k,v in row['_cross'].items()}
        del row['_cross']
        row['cross_pred']={'BB+tick':psi2/(2*a),'BB+TBd':psi2/(4*a*w),'BB+TBs':psi2/(4*a*w),'BB+TT':psi2/(4*a*a),'needed':4*w**3/a}
        print(json.dumps({k:(round(v,4) if isinstance(v,float) else v) for k,v in row.items() if k in('U','tau_tick_arrival','tau_TB_disjoint','tau_TB_sliding','tau_TT_disjoint','places_BB_disjoint','places_BB_sliding')}),flush=True)
        print('   cross_rel',{k:(round(v[0],4),round(v[1],4)) for k,v in row['cross_rel'].items()},'pred',{k:round(v,4) for k,v in row['cross_pred'].items()},flush=True)
    # ---- unordered pairs in windows of T arrivals: absolute count and ratio to vacuum, T fixed (P1) vs T varying
    pairs=[]
    for T in [2,3,8,64]:
        r={}
        for Uv in [0.3,1.0,1.9]:
            w=(1+Uv/2)/2
            n=rng.binomial(T,w,size=400000); n0=rng.binomial(T,0.5,size=400000)
            r[Uv]=dict(pairs=float((n*(n-1)/2).mean()),pairs_vac=float((n0*(n0-1)/2).mean()),ratio=float((n*(n-1)).mean()/(n0*(n0-1)).mean()),exact=(2*w)**2)
        pairs.append(dict(T=T,res=r)); print('pairs T',T,{k:(round(v['ratio'],4),round(v['exact'],4)) for k,v in r.items()},flush=True)
    out['bit_pairs_fixed_T']=pairs
    # same T not same: occupation T/N (run 1672): pair count ratio on occupations
    occ={}
    for Uv in [0.3,1.0,1.9]:
        w=(1+Uv/2)/2; a=1-w; N=a/w
        occ[Uv]=dict(ratio_if_T_scaled_by_1_over_N=((2*w)**2)/N**2, psi2=(2*w)**2)
    out['occupation_reading']=occ
    # ---- parallel walkers: race (places made ahead), uniform insertion race, ticks>=bits first passage / ruin
    def race(Uv,L0,mode,nw=20000,tmax=4000):
        w=(1+Uv/2)/2; a=1-w
        D=np.full(nw,float(L0)); Ltot=np.full(nw,float(L0)); done=np.zeros(nw,bool); T=np.zeros(nw)
        for t in range(1,tmax+1):
            u=rng.random(nw); u2=rng.random(nw)
            x1=(u<w); x2=(u2<w)           # pair of arrivals: True bit
            bb=x1&x2; tb=x1^x2
            act=~done
            # places made on BB event
            if mode=='ahead':
                D=np.where(act&bb,D+1,D)
            else:  # uniform insertion: ahead with chance D/Ltot
                ins=act&bb
                ahead=ins&(rng.random(nw)<D/Ltot)
                D=np.where(ahead,D+1,D)
            Ltot=np.where(act&bb,Ltot+1,Ltot)
            D=np.where(act&tb,D-1,D)
            fin=act&(D<=0); T[fin]=t; done|=fin
            if done.all(): break
        return float(done.mean()), (float(T[done].mean()) if done.any() else np.nan)
    Lsc=16
    raceres=[]
    for Uv in [0.0,0.1,0.3,0.6,0.9]:
        w=(1+Uv/2)/2; a=1-w; psi2=(2*w)**2
        f0,t0=race(0.0,Lsc,'ahead') if Uv==0.0 else (None,None)
        raceres.append(dict(U=Uv,w=w))
    # vacuum reference
    f0,t0=race(0.0,Lsc,'ahead'); g0,s0=race(0.0,Lsc,'uniform')
    racerows=[]
    for Uv in [0.0,0.1,0.3,0.6,0.9]:
        w=(1+Uv/2)/2; a=1-w; psi2=(2*w)**2
        L0=Lsc*psi2
        # integer L0 by randomised rounding handled by using round (error <=3%) -> use exact analytic comparison with the same integer
        Li=int(round(L0))
        fa,ta=race(Uv,Li,'ahead'); fu,tu=race(Uv,Li,'uniform')
        Ra=Li/(2*a*w-w*w) if 2*a*w>w*w else np.inf
        racerows.append(dict(U=Uv,w=w,L=Li,frac_done_ahead=fa,t_ahead=ta,t_ahead_wald=Ra,rel_ahead=(ta/t0 if ta==ta else None),
                             rel_ahead_pred=(Li/Lsc)*(1/4)/(2*a*w-w*w) if 2*a*w>w*w else np.inf,rel_needed=4*w**3/a,
                             frac_done_unif=fu,t_unif=tu,rel_unif=(tu/s0 if tu==tu else None)))
        print('race',{k:(round(v,4) if isinstance(v,float) else v) for k,v in racerows[-1].items()},flush=True)
    out['race']=racerows; out['race_vac']=dict(t_ahead=t0,t_unif=s0,L=Lsc)
    # ---- ticks >= bits first passage (queue): mean diverges for a<w; probability of ever clearing = a/w (gambler's ruin)
    fp=[]
    for Uv in [0.0,0.1,0.3,0.6,1.0,1.5]:
        w=(1+Uv/2)/2; a=1-w
        nw=20000; S=np.zeros(nw,int); done=np.zeros(nw,bool); Tt=np.zeros(nw); caps={}
        for t in range(1,20001):
            x=rng.random(nw)<w
            S=np.where(~done,S+np.where(x,-1,1),S)
            fin=(~done)&(S>=1); Tt[fin]=t; done|=fin
            if t in (100,1000,20000): caps[t]=float(done.mean())
        fp.append(dict(U=Uv,w=w,a=a,N=a/w,frac_cleared_by_t=caps,mean_time_of_cleared=float(Tt[done].mean()) if done.any() else None,
                       mean_theory=(1/(a-w) if a>w else np.inf)))
        print('queue',fp[-1],flush=True)
    out['queue_first_passage']=fp
    json.dump(out,open(OUTDIR+'res_mc.json','w'),indent=1)

# ---------------------------------------------------------------- orbit: perihelion of the TT/BB local law and of the Schwarzschild one
if part=='orbit':
    from scipy.integrate import solve_ivp
    from scipy.optimize import brentq
    r,pr,Lz,m,Mp=sp.symbols('r pr L m M',positive=True)
    def make(kind):
        Uu=Mp/r
        if kind=='Schw': A=(2-Uu)/(2+Uu); Lr=(1+Uu/2)**2
        elif kind=='TTBB': A=(1-Uu/2)**2; Lr=(1+Uu/2)**2
        elif kind=='TB': A=(1-Uu/2)*(1+Uu/2); Lr=(1+Uu/2)**2   # 4aw
        H=A*sp.sqrt(m**2+(pr**2+Lz**2/r**2)/Lr**2)
        return sp.lambdify((r,pr,Lz,m,Mp),[H,sp.diff(H,pr),sp.diff(H,Lz),sp.diff(H,r)],'numpy')
    def advance(f,M,p,e,mm=1.0,norb=3):
        rp=p/(1+e); ra=p/(1-e)
        g=lambda L: f(rp,0.0,L,mm,M)[0]-f(ra,0.0,L,mm,M)[0]
        L0=mm*np.sqrt(M*p); Ls=brentq(g,0.5*L0,2*L0,xtol=1e-14,rtol=1e-14)
        def rhs(t,y):
            H,dp,dL,dr=f(y[0],y[2],Ls,mm,M); return [dp,dL,-dr]
        ev=lambda t,y:y[2]; ev.direction=1
        T=2*np.pi*np.sqrt(((rp+ra)/2)**3/M)*(norb+0.5)*1.02
        sol=solve_ivp(rhs,[0,T],[ra,0.0,0.0],events=ev,rtol=1e-13,atol=1e-13*ra,method='DOP853')
        ph=np.array([y[1] for y in sol.y_events[0]]); ph=ph[ph>1.0]
        return np.diff(ph)-2*np.pi, rp, ra
    kind=sys.argv[2]
    f=make(kind); rows=[]
    for p in [4000.,2000.,1000.,500.]:
        d,rp,ra=advance(f,1.0,p,0.3)
        pp=2*rp*ra/(rp+ra); ratio=float(d.mean()/(6*np.pi/pp))
        rows.append(dict(p=p,ratio=ratio,scatter=float(d.std()))); print(kind,rows[-1],flush=True)
    x=np.array([1/q['p'] for q in rows]); y=np.array([q['ratio'] for q in rows]); c=np.polyfit(x,y,1)
    json.dump(dict(kind=kind,rows=rows,extrap=float(c[1]),slope=float(c[0])),open(OUTDIR+f'res_orbit_{kind}.json','w'),indent=1)
    print(kind,'extrapolated',c[1])

# ---------------------------------------------------------------- misc: S at q=2, q=8; undo; sym checks
if part=='misc':
    out={}
    for q in [2,3,4,8]:
        J=np.ones((q,q)); S=(2/q)*J-np.eye(q)
        out[f'q={q}']=dict(S=S.tolist(),unitary=bool(np.allclose(S@S.T,np.eye(q))),square_is_one=bool(np.allclose(S@S,np.eye(q))),
                          back_probability=float(S[0,0]**2),forward_each=float(S[0,1]**2))
    print(json.dumps(out)); 
    # a stretched link of P places each with S(q=2): arrival on the left end leaves right end with probability 1, amplitude 1 (unitary delay line)
    P=7; amp=np.zeros(2*P); 
    # chain of P transmitting places: states = (place, direction); S swap maps right-moving at place i to right-moving at place i+1
    # simulate: single walker, amplitude vector over places (positions 0..P) moving right only
    Smat=np.array([[0,1],[1,0]],float)
    # transmit = swap: incoming-from-left (index 0) goes out to the right (index 1)
    r=0; out['q2_chain_transmission']=dict(reflect_total=float((Smat[0,0])**2),transmit=float((Smat[0,1])**2))
    # why q=2: a place made on a link has two links (one each way along the line): its degree is 2, not 8
    json.dump(out,open(OUTDIR+'res_misc.json','w'),indent=1)

# ---------------------------------------------------------------- extra: time counted in bits; lazy hop with chance N; merge results.json
if part=='extra':
    rng=np.random.default_rng(16751)
    out=[]
    for Uv in [0.1,0.3,0.6,1.0,1.5]:
        w=(1+Uv/2)/2; a=1-w; N=a/w
        X=rng.random(1_000_000)<w
        tick_pos=np.flatnonzero(~X)
        gaps=np.diff(tick_pos)-1                   # bits between consecutive ticks
        arr_gaps=np.diff(tick_pos)                 # arrivals between consecutive ticks
        att=rng.geometric(N,size=400000)           # lazy walk: attempts per advance, success chance N per event
        out.append(dict(U=Uv,w=w,a=a,bits_between_ticks=float(gaps.mean()),pred_w_over_a=w/a,
                        arrivals_between_ticks_rel=float(arr_gaps.mean()/2),pred_1_over_2a=1/(2*a),
                        lazy_events_per_advance=float(att.mean()),pred_1_over_N=1/N))
        print(out[-1],flush=True)
    json.dump(out,open(OUTDIR+'res_extra.json','w'),indent=1)
if part=='merge':
    import glob
    R={}
    for f in sorted(glob.glob(OUTDIR+'res_*.json')): R[f.split('res_')[1][:-5]]=json.load(open(f))
    json.dump(R,open(OUTDIR+'results.json','w'),indent=1)
