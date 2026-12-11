from common import *
from lib8 import twisted_null, hyperoct
import itertools, json
def tvec(a,sign):
    v=Q(U0,np.eye(4)[a+1]); return np.r_[v,sign*v]/np.sqrt(2)
def count(P4,label):
    Uf=lambda k: tickM(np.asarray(k,float),P4)
    rng=np.random.default_rng(2); ks=[rng.uniform(-2,2,3) for _ in range(3)]
    # cube operations: signed permutation matrices; q in {0,pi}^3
    ops=hyperoct(3); n=0; found=[]
    for R in ops:
        for q in itertools.product([0,np.pi],repeat=3):
            for eps in (1,-1):
                for typ in ('V','T'):
                    N=twisted_null(Uf,R,np.array(q),eps,typ,ks,tol=1e-8)
                    if len(N)>0:
                        n+=1; found.append((typ,eps,q!=(0,0,0)))
    return n,found
res={}
for label,P4 in [('rank3 V*',Pminus),('rank4 w-prime (u(x)R2 coin)',Pminus+np.outer(wp,wp)),('rank4 w (S=-1)',Pminus+np.outer(w0,w0)),
                 ("rank4 T_anti_x",Pminus+np.outer(tvec(0,-1),tvec(0,-1)))]:
    n,f=count(P4,label); res[label]=n; print(label,n,flush=True)
json.dump(res,open('tA4_results.json','w'))
