import numpy as np, itertools, json, random
# quaternion units as 4-vectors (1,i,j,k)
def qmul(a,b):
    a0,a1,a2,a3=a; b0,b1,b2,b3=b
    return (a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2,
            a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0)
def Lmat(q): return np.array([qmul(q,e) for e in np.eye(4,dtype=int).tolist()],dtype=int).T
def Rmat(q): return np.array([qmul(e,q) for e in np.eye(4,dtype=int).tolist()],dtype=int).T
ONE=(1,0,0,0); I=(0,1,0,0); J=(0,0,1,0); K=(0,0,0,1)
def neg(q): return tuple(-x for x in q)
UN={'i':I,'j':J,'k':K}
# links: (s1,s2,s3) bits, index 4*s1+2*s2+s3
links=list(itertools.product([0,1],repeat=3))
def sgn(a,b): return -1 if (a and b) else 1
def rnd(n):
    M=np.zeros((8,8),dtype=int)
    for a,s in enumerate(links):
        for b,t in enumerate(links):
            if all(s[m]==t[m] for m in range(3) if m!=n): M[a,b]=sgn(s[n],t[n])
    return M
R=[rnd(n) for n in range(3)]
I4=np.eye(4,dtype=int)
def third(n,Lq=None,Rq=None):  # per-wire lists allowed: Lq, Rq are lists of 8 or single
    turn=np.zeros((32,32),dtype=int)
    for w in range(8):
        l=Lq[w] if isinstance(Lq,list) else (Lq or ONE)
        r=Rq[w] if isinstance(Rq,list) else (Rq or ONE)
        turn[4*w:4*w+4,4*w:4*w+4]=Lmat(l)@Rmat(r)
    return turn@np.kron(R[n],I4)
def count(thirds):
    ticks=set()
    for order in itertools.permutations(range(3)):
        M=np.eye(32,dtype=int)
        for n in order: M=thirds[n]@M
        ticks.add(M.tobytes())
    return len(ticks)
res={}
res['S0_no_turns']=count([third(n) for n in range(3)])
us=[I,J,K]
res['S1_left_ijk']=count([third(n,Lq=us[n]) for n in range(3)])
res['S2_right_ijk']=count([third(n,Rq=us[n]) for n in range(3)])
res['S3_conj_ijk']=count([third(n,Lq=us[n],Rq=neg(us[n])) for n in range(3)])
# also the two classes explicitly
def tick(order,thirds):
    M=np.eye(32,dtype=int)
    for n in order: M=thirds[n]@M
    return M
th=[third(n,Lq=us[n]) for n in range(3)]
cyc=[tick(o,th) for o in [(0,1,2),(1,2,0),(2,0,1)]]
acyc=[tick(o,th) for o in [(2,1,0),(0,2,1),(1,0,2)]]
res['S1_cyclic_all_equal']=all((c==cyc[0]).all() for c in cyc)
res['S1_anticyclic_all_equal']=all((c==acyc[0]).all() for c in acyc)
res['S1_differ_by_minus_one']=bool((cyc[0]==-acyc[0]).all())
# S4 all mixed assignments: type in {L,R,C} per third, unit in {i,j,k} per third
from collections import Counter
cnt=Counter()
for types in itertools.product('LRC',repeat=3):
    for ks in itertools.product('ijk',repeat=3):
        t=[]
        for n in range(3):
            u=UN[ks[n]]
            t.append(third(n,Lq=u if types[n] in 'LC' else None,Rq=(neg(u) if types[n]=='C' else u) if types[n] in 'RC' else None))
        cnt[count(t)]+=1
res['S4_distribution_of_distinct_ticks_over_729_assignments']=dict(cnt)
# S4b: all-left, all unit assignments
cl=Counter()
for ks in itertools.product('ijk',repeat=3):
    cl[(ks,count([third(n,Lq=UN[ks[n]]) for n in range(3)]))]+=1
res['S4b_left_only_by_units']={''.join(k[0]):k[1] for k in cl}
# S5 per-wire left units from +-1,+-i,+-j,+-k
random.seed(1331)
pool=[ONE,neg(ONE),I,neg(I),J,neg(J),K,neg(K)]
c5=Counter()
for _ in range(300):
    t=[third(n,Lq=[random.choice(pool) for _ in range(8)]) for n in range(3)]
    c5[count(t)]+=1
res['S5_per_wire_left_300_draws']=dict(c5)
print(json.dumps(res,indent=1))
json.dump(res,open('results.json','w'),indent=1)
