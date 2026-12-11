import itertools, cmath, math, json
from fractions import Fraction as F
from collections import Counter
R={}
def cyc_of(step,s):
    seen={};orb=[]
    while s not in seen: seen[s]=len(orb);orb.append(s);s=step(s)
    return orb[seen[s]:]
# exact cos for periods dividing 12 (as Fractions or sqrt3/2 pieces): use floats for check, rational for P in {1,2,3,4,6}
def power(x,k):
    P=len(x)
    c=sum(x[t]*cmath.exp(-2j*math.pi*k*t/P) for t in range(P))/P
    return abs(c)**2
def exact_pow(x,k):
    # P in {1,2,3,4,6}: |c_k|^2 = (1/P^2) sum_d r(d) cos(2 pi k d/P), cos rational for these P
    P=len(x)
    cosv={(0,1):F(1),(1,2):F(-1),(1,3):F(-1,2),(1,4):F(0),(1,6):F(1,2)}
    def cs(num,den):
        from math import gcd
        g=gcd(num%den,den) if num%den else den
        n,dd=(num%den)//g,den//g
        t={(0,1):F(1),(1,2):F(-1),(1,3):F(-1,2),(2,3):F(-1,2),(1,4):F(0),(3,4):F(0),(1,6):F(1,2),(5,6):F(1,2),(2,6):F(-1,2),(1,3):F(-1,2)}
        # general by angle
        return {0:F(1)}.get(n, None) if n==0 else None
    tab={}
    for d in range(P):
        ang=F(k*d%P,P)  # fraction of turn
        vals={F(0):F(1),F(1,2):F(-1),F(1,3):F(-1,2),F(2,3):F(-1,2),F(1,4):F(0),F(3,4):F(0),F(1,6):F(1,2),F(5,6):F(1,2)}
        tab[d]=vals[ang]
    s=F(0)
    for d in range(P):
        r=sum(x[t]*x[(t+d)%P] for t in range(P))
        s+=r*tab[d]
    return s/(P*P)
# ---------- 1. BOT-164 ring of N NOTs, readout z
def ring_test(N):
    w=cmath.exp(2j*math.pi/N)
    step=lambda s: tuple(1-s[(i-1)%N] for i in range(N))
    z=lambda s: sum((2*b-1)*w**i for i,b in enumerate(s))
    lam=-w
    maxerr=0;vals=set()
    for s in itertools.product([0,1],repeat=N):
        maxerr=max(maxerr,abs(z(step(s))-lam*z(s)))
        vals.add((round(abs(z(s)),6)))
    return maxerr,sorted(vals),math.degrees(cmath.phase(lam))%360
out1={}
for N in (3,5,7,9):
    e,v,ph=ring_test(N); out1[N]={'max_err_z_step_equals_minus_w_z':e,'|z|_values':v[:6],'step_deg':ph}
    print('ring',N,'max |z(Ts)+w z(s)|',e,'step deg',round(ph,3),'|z| values',v[:6])
# N=3 orbits
N=3;step=lambda s: tuple(1-s[(i-1)%N] for i in range(N));w=cmath.exp(2j*math.pi/3)
z3=lambda s: sum((2*b-1)*w**i for i,b in enumerate(s))
orbs=Counter();ex=None
for s in itertools.product([0,1],repeat=3):
    c=tuple(cyc_of(step,s)); orbs[len(c)]+=1
    if len(c)==6: ex=c
print('3-ring: starts by cycle length',dict(orbs))
print('orbit of 6:',ex)
for t,s in enumerate(ex): print(t,s,'phase %.1f |z| %.3f'%(math.degrees(cmath.phase(z3(s)))%360,abs(z3(s))))
print('z(t+3)==-z(t):',all(abs(z3(ex[(t+3)%6])+z3(ex[t]))<1e-9 for t in range(6)),'; all-on/off z:',z3((1,1,1)),z3((0,0,0)))
# the six values of z are all six hexagon points? distinct phases
print('distinct phases on orbit:',len({round(math.degrees(cmath.phase(z3(s)))%360,3) for s in ex}))
# the cube: step is -P on signs: integer identity 2u'=u+3v, 2v'=v-u
ok=True
for s in itertools.product([0,1],repeat=3):
    sg=[2*b-1 for b in s]; u=2*sg[0]-sg[1]-sg[2]; v=sg[1]-sg[2]
    t=step(s); tg=[2*b-1 for b in t]; u2=2*tg[0]-tg[1]-tg[2]; v2=tg[1]-tg[2]
    ok&=(2*u2==u+3*v and 2*v2==v-u)
print('integer rotation identity 2u\'=u+3v, 2v\'=v-u on all 8 starts:',ok)
R['bot164']={'ring':out1,'identity_ok':ok,'orbit_lengths':dict(orbs)}
# ---------- 2. BOT-165 run651 wiring read
preds={2:1,3:3,5:7}
def mk(order):
    def step(x):
        s,t=x;k=order[t%len(order)]
        S=1-s[preds[k]]
        n=(S,1-s[0],1-s[0],1-s[2],1-s[0],1-s[4],1-s[5],1-s[6])
        return (n,(t+1)%len(order))
    return step
def analyse_sched(order):
    st=mk(order);L=len(order);bas=Counter();cyc={}
    for s0 in itertools.product([0,1],repeat=8):
        c=cyc_of(st,(s0,0));k=min(c);bas[k]+=1;cyc[k]=c
    rows=[]
    for k,c in cyc.items():
        P=len(c);on=[F(sum(x[0][i] for x in c),P) for i in (0,2,3)]
        rows.append((bas[k],P,[str(o) for o in on]))
    rows.sort(reverse=True);return len(rows),rows[:3]
R['bot165']={}
for order in [(2,3,5),(2,5,3),(3,5),(3,2),(5,3),(2,3),(3,),(5,)]:
    n,top=analyse_sched(order);R['bot165'][str(order)]={'n_attractors':n,'top':top};print('sched',order,n,top)
# no schedule: hub = NOR of all three loop ends at once
def simul(s):
    S=int(not(s[1] or s[3] or s[7]))
    return (S,1-s[0],1-s[0],1-s[2],1-s[0],1-s[4],1-s[5],1-s[6])
bas=Counter();cyc={}
for s0 in itertools.product([0,1],repeat=8):
    c=cyc_of(simul,s0);k=min(c);bas[k]+=1;cyc[k]=c
rows=sorted([(bas[k],len(c),[str(F(sum(x[i] for x in c),len(c))) for i in (0,2,3)]) for k,c in cyc.items()],reverse=True)
print('no schedule (hub = NOR of three loop ends):',len(rows),rows[:4]);R['bot165']['simultaneous']={'n_attractors':len(rows),'top':rows[:4]}
# schedule from gates: counter as a Johnson ring of 3 NOTs is 6 states: hub reads loop (phase//2) -> add 3 NOT gates as clock
def mkJ():
    def step(s):
        c=s[8:11];ph=None
        # six states of the 3-ring in orbit order: index by position in orbit
        k=ORB.index(tuple(c)) if tuple(c) in ORB else None
        if k is None: k=0   # all-on / all-off: stuck-blink, treat as phase 0
        loop=(2,3,5)[(k//2)]
        S=1-s[preds[loop]]
        n=(S,1-s[0],1-s[0],1-s[2],1-s[0],1-s[4],1-s[5],1-s[6])
        cn=tuple(1-c[(i-1)%3] for i in range(3))
        return n+cn
    return step
ORB=list(cyc_of(step,(1,0,0)))
stJ=mkJ();bas=Counter();cyc={}
for s0 in itertools.product([0,1],repeat=11):
    c=cyc_of(stJ,s0);k=min(c);bas[k]+=1;cyc[k]=c
rowsJ=sorted([(bas[k],len(c)) for k,c in cyc.items()],reverse=True)
print('schedule by a ring of 3 NOTs (gates only, 11 nodes): attractors',len(rowsJ),rowsJ[:6]);R['bot165']['gate_schedule']={'n_attractors':len(rowsJ),'top':rowsJ[:6]}
# ---------- 3. BOT-166 hexagon with chord both directions
def analyse_hex(chord):
    ins=[[] for _ in range(6)]
    for i in range(6): ins[(i+1)%6].append(i)
    ins[chord[1]].append(chord[0])
    st=lambda s: tuple(int(not any(s[j] for j in ins[i])) for i in range(6))
    out=Counter();cl=Counter()
    for s in itertools.product([0,1],repeat=6):
        c=cyc_of(st,s);P=len(c)
        sh=tuple(F(sum(x[i] for x in c),P) for i in range(6))
        out[(P,tuple(str(a) for a in sh))]+=1
    return out
R['bot166']={}
for chord in ((0,2),(2,0)):
    o=analyse_hex(chord);print('chord',chord)
    cls=Counter()
    for (P,sh),v in sorted(o.items(),key=lambda x:-x[1]):
        spread=sorted({str(F(a)*(1-F(a))) for a in sh}); print('  period',P,'starts',v,'shares',sh,'p(1-p)',spread)
        cls[(P,tuple(spread))]+=v
    R['bot166'][str(chord)]={str(k):v for k,v in cls.items()}
# ---------- 4. BOT-167 Parseval
def frac_fund(x):
    P=len(x);p=sum(x)/P;var=p*(1-p)
    if var==0:return None
    ks=range(1,P)
    tot=sum(power(x,k) for k in ks)
    f=power(x,1)+(power(x,P-1) if P>2 else 0)
    return var,tot,f/var
allfund=[];seen=set()
for P in range(2,13):
    for x in itertools.product([0,1],repeat=P):
        if sum(x) in (0,P):continue
        # least period only
        if any(P%d==0 and d<P and x==x[d:]+x[:d] for d in range(1,P)):continue
        r=frac_fund(x);assert abs(r[0]-r[1])<1e-12
        if abs(r[2]-1)<1e-9:
            key=frozenset(x[i:]+x[:i] for i in range(P))
            if key not in seen: seen.add(key);allfund.append((P,sum(x),''.join(map(str,x))))
print('least-period binary streams with ALL spread in the fundamental (P<=12), one per rotation class:',allfund)
R['bot167']={'all_in_fundamental_classes_P<=12':allfund}
# exact for P=3,6 nodes of E8 hexagon cycles
for chord in ((0,2),(2,0)):
    ins=[[] for _ in range(6)]
    for i in range(6): ins[(i+1)%6].append(i)
    ins[chord[1]].append(chord[0])
    st=lambda s: tuple(int(not any(s[j] for j in ins[i])) for i in range(6))
    seenc=set()
    for s in itertools.product([0,1],repeat=6):
        c=cyc_of(st,s);key=frozenset(c)
        if key in seenc or len(c)==1:continue
        seenc.add(key);P=len(c)
        for n in range(6):
            x=[q[n] for q in c];p=F(sum(x),P)
            if p in (0,1):continue
            tot=sum(exact_pow(x,k) for k in range(1,P))
            assert tot==p*(1-p)
            f=exact_pow(x,1)+(exact_pow(x,P-1) if P>2 else 0)
            print('chord',chord,'cycle P',P,'node',n,'p',p,'spread',p*(1-p),'in fundamental (exact)',f,'= fraction',f/(p*(1-p)))
            R['bot167'].setdefault(str(chord),[]).append((P,n,str(p),str(f/(p*(1-p)))))
# ---------- 5. BOT-168 chi for the floor
def floor_net(L=5):
    def step(s):
        a=s[:3];b=s[3:]
        nb=[int(not(b[-1] or a[2]))]+[1-b[i-1] for i in range(1,L)]
        return (1-a[2],1-a[0],1-a[1])+tuple(nb)
    return step
def chi_table(L):
    n=3+L;st=floor_net(L);bas=Counter();cyc={}
    for s in itertools.product([0,1],repeat=n):
        c=cyc_of(st,s);k=min(c);bas[k]+=1;cyc[k]=c
    out=[]
    for k,c in sorted(cyc.items(),key=lambda kv:-bas[kv[0]]):
        P=len(c)
        if P<2:continue
        rows=[]
        for i in range(n):
            x=[q[i] for q in c];al=F(sum(x),P)
            if al in (0,1):
                rows.append((i,str(al),None,None));continue
            p1=power(x,1)+(power(x,P-1) if P>2 else 0)  # = 2|z1|^2 = |c|^2  (c=sqrt2 |z1|)
            rows.append((i,str(al),round(p1,6),round(float(al*(1-al))-p1,6)))
        out.append((bas[k],P,rows))
    return out
R['bot168']={}
for L in (5,4,6,7):
    t=chi_table(L);R['bot168'][L]=[(b,P) for b,P,_ in t]
    print('floor with arm',L,'cycles (basin,period):',[(b,P) for b,P,_ in t])
    if L==5:
        for b,P,rows in t:
            if P==6 and b>=1:
                print(' period-6 cycle basin',b);
                for r in rows: print('   node',r)
                break
# |c|^2<=alpha*omega verified in frac_fund (assert var==tot, f<=var):
mx=0
for P in range(2,13):
    for x in itertools.product([0,1],repeat=P):
        if sum(x) in (0,P):continue
        r=frac_fund(x);mx=max(mx,r[2])
print('max fraction of spread in the fundamental over all streams P<=12:',mx,'(<=1: |c|^2<=alpha*omega)')
json.dump(R,open('results.json','w'),indent=1,default=str)
