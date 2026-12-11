import json, math, itertools, random
from sympy import Rational as R
A=json.load(open("partA.json"))["V"]
C=[float(R(x)) for x in A["C"]]; W=[float(R(x)) for x in A["W"]]
g1,g2,g3=206.768,16.817,3477.2   # mu/e, tau/mu, tau/e
def count(vals,tol,idx=False):
    n=0; found=[]
    for (i,a),(j,b),(k,c) in itertools.combinations(sorted(enumerate(vals),key=lambda t:t[1]),3):
        if a<=0: continue
        if abs(b/a/g1-1)<=tol and abs(c/b/g2-1)<=tol and abs(c/a/g3-1)<=tol:
            n+=1; found.append((i+1,j+1,k+1,b/a,c/b,c/a))
    return n,found
for name,vals in (("C",C),("W",W)):
    for tol in (0.02,0.01,0.005):
        n,f=count(vals,tol); print(name,"tol",tol,"triples (low,mid,high) with all 3 ratios at guides:",n,f)
# null: 30 independent log-uniform values over [1,518400]
random.seed(1716)
lo,hi=0,math.log(518400)
for tol in (0.02,0.01,0.005):
    tot=0; trials=4000
    for _ in range(trials):
        vals=[math.exp(random.uniform(lo,hi)) for _ in range(30)]
        tot+=count(vals,tol)[0]
    print("null (30 log-uniform values) tol",tol,"mean triples per sequence %.5f"%(tot/trials),"over",trials)
# null 2: same values reshuffled? values are the same set; instead jitter: multiply each C value by exp(U(-0.3,0.3))
for tol in (0.02,0.01,0.005):
    tot=0; trials=2000
    for _ in range(trials):
        vals=[v*math.exp(random.uniform(-0.3,0.3)) for v in C]
        tot+=count(vals,tol)[0]
    print("null jitter +-30% of C values tol",tol,"mean triples %.5f"%(tot/trials))
