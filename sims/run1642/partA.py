import sympy as sp, json, math
from math import comb, log
OUT={}
t=sp.symbols('t')
def ball(d,T): return sum(2**k*comb(d,k)*comb(T,k) for k in range(d+1))
def fwd(d,T): return comb(T+d,d)
poly={}
for d in (2,3,4):
    p=sp.expand(sum(2**k*sp.binomial(d,k)*sp.expand_func(sp.binomial(t,k)) for k in range(d+1)))
    poly['ball%d'%d]=str(sp.factor(p)); poly['ball%d_exp'%d]=str(p)
    poly['fwd%d'%d]=str(sp.expand(sp.expand_func(sp.binomial(t+d,d))))
OUT['poly']=poly; print(poly)
rows=[]
for T in [1,2,3,4,5,6,8,10,16,32,64,128,256,512,1024]:
    r={'t':T}
    for d in (2,3,4):
        N=ball(d,T); Nm=ball(d,T-1) if T>1 else 1
        # local exponent d ln N/d ln t by central ratio N(2t)/N(t)
        r['ball%d'%d]=N; r['new%d'%d]=N-Nm
        r['exp_ball%d'%d]=round(log(ball(d,2*T)/N)/log(2),3)
        r['fwd%d'%d]=fwd(d,T); r['exp_fwd%d'%d]=round(log(fwd(d,2*T)/fwd(d,T))/log(2),3)
        # doubling time: smallest s>0 with N(T+s)>=2N(T)
        s=1
        while ball(d,T+s)<2*N: s+=1
        r['dbl_ball%d'%d]=s
    rows.append(r)
OUT['R1']=rows
for r in rows: print(r)
# overlap time t*: branching with factor b per step vs lattice ball in Z^4 (L1 ball, +-n_i) and forward simplex
def tstar(b,cap=100000):
    res={}
    for name,f in (('ball4',lambda T:ball(4,T)),('fwd4',lambda T:fwd(4,T)),('ball3',lambda T:ball(3,T)),('ball2',lambda T:ball(2,T))):
        T=0
        while T<cap and b**T<=f(T) or T==0: T+=1
        res[name]=T
    return res
ts={}
for b in (1.176281,1.230391,1.261231,1.5,2,3,7,8,82):
    ts[str(b)]=tstar(b)
OUT['tstar']=ts; print('t* (first t with b^t > N_lattice(t)):',ts)
# number of doublings of the count before overlap
OUT['doublings_before_overlap']={k:{n:round(v[n]*log(float(k))/log(2),2) for n in v} for k,v in ts.items()}
print(OUT['doublings_before_overlap'])
# guide numbers
lam={'E10':1.176280818,'E11':1.230391,'E12':1.261231,'E13':1.280638}
OUT['guide']={k:{'doubling_turns':log(2)/log(v),'turns_for_87_doublings':87*log(2)/log(v),'turns_for_60_efolds':60/log(v)} for k,v in lam.items()}
OUT['guide']['reflection_82']={'depths_87_doublings':87*log(2)/log(82),'depths_60_efolds':60/log(82)}
OUT['guide']['doubling_a_layer']={'layers_87_doublings':87}
OUT['guide']['age_2^202']={'doublings_of_age':202,'efolds':202*log(2)}
print(json.dumps(OUT['guide'],indent=1))
json.dump(OUT,open('<local-path>','w'),indent=1)
