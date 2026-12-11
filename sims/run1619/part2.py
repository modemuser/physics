import sys; sys.argv=['x']
exec(open('<local-path>').read().split("# Task 2")[0])
import itertools
from collections import defaultdict
K=9
res=defaultdict(lambda:[0,0])
maxk=0
for k in itertools.product(range(-K,K+1),repeat=4):
    s=sum(k)
    if s<0 or s>8: continue
    m=mm(k)
    if m>2: continue
    ee_=2-m
    if ee_>8: continue
    maxk=max(maxk,max(abs(x) for x in k))
    v0=sum(k[j]*n[j] for j in range(4))
    for rep in {0:[0],2:[2],4:[4],6:['6','6b'] if False else [6],8:['8a','8b']}[ee_]:
        r=is_root(v0+reps[rep])
        key=(s,m,ee_,rep)
        res[key][1]+=1; res[key][0]+= (r is True)
print("max|k|",maxk)
print("s=4t, m.m, e.e, orbit : (#m giving real root, #m total)")
for key in sorted(res): print(key,res[key])
json.dump({str(k):v for k,v in res.items()},open('<local-path>','w'))
