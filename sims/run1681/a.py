import sys; sys.path.insert(0,'<local-path>')
from lib import *
import json
RES={}
A6=[5,6,7,8,9,10]
def cls_e8(ee):
    if ee in copy_of: return 'M+c%d'%(copy_of[ee]+1)
    if neg(ee) in copy_of: return 'M-c%d'%(copy_of[neg(ee)]+1)
    return 'oth'
def name(w):
    c,ee=decomp(w); return (c,cls_e8(tuple(ee)))
def T(w): return sum(decomp(w)[0])
def cox(v,order):
    for k in order: v=refl12(k,v)
    return v
e=[r for r in Mp if copy_of[r]==0 and mem_of[r]==0][0]
order=[5,6,7,8,9,10]
v=emb(e); seq=[(name(v),T(v))]
for _ in range(7):
    v=cox(v,order); seq.append((name(v),T(v)))
print('7-cycle (name,T):'); 
for s in seq: print(' ',s)
Ts=[s[1] for s in seq]; dT=[Ts[i+1]-Ts[i] for i in range(7)]
print('dT per hop',dT,'sum',sum(dT))
RES['coxeter_seq']=[str(s) for s in seq]; RES['dT_hops']=dT; RES['dT_sum']=sum(dT)
# single reflections: dT for each generator on a sample of the orbit of c1 under S7
def orbit(v,gens):
    v=tuple(int(t) for t in v); S={v}; fr=[v]
    while fr:
        nx=[]
        for x in fr:
            for k in gens:
                y=tuple(int(t) for t in refl12(k,x))
                if y not in S: S.add(y); nx.append(y)
        fr=nx
    return S
O=orbit(emb(e),A6)
print('orbit size',len(O),'T values',sorted(set(T(w) for w in O)))
# T of all matter roots n_i+e and pure roots; is T = a linear functional? check T(refl)=?
dTk={}
for k in A6:
    s=set(T(refl12(k,w))-T(w) for w in O); dTk[k]=sorted(s)
print('dT per single reflection (nodes t7,t8,alpha,b1,b2,b3):',dTk)
RES['orbit_T']=sorted(set(T(w) for w in O)); RES['dT_per_node']={str(k):v for k,v in dTk.items()}
# T of all 960 matter roots and the 240 pure: T = link coefficient sum
# closed walks: holonomy of exp(-i nu dT) is zero identically because T is a function. Check cycle through links for P detour:
# direct c3->c1 under P vs detour c3 -> (n1,c4)->...->c1 : endpoints same => same sum.
# check P on pure roots: T before/after
P=[5,6]
print('P=s7 s8 on pure copy 1,2,3 roots: T before/after')
for c in range(4):
    ee=[r for r in Mp if copy_of[r]==c and mem_of[r]==0][0]
    w=cox(emb(ee),P); print(' copy',c+1,'->',name(w),'T',T(emb(ee)),T(w))
json.dump(RES,open('<local-path>','w'),indent=1,default=str)
