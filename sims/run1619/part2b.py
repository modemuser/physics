exec(open('<local-path>').read().split("# Task 2")[0])
import itertools, random
# sanity: orbit of simple roots under random reflection words are all real roots under is_root
random.seed(3); bad=0
for _ in range(300):
    v=e(random.randint(1,12))
    for _ in range(random.randint(1,25)):
        v=v-ip(v,e(random.randint(1,12)))*e(random.randint(1,12)) if False else v
    c=[random.randint(1,12) for _ in range(30)]
    for ci in c: v=v-ip(v,e(ci))*e(ci)
    if ip(v,v)!=2 or is_root(v) is not True: bad+=1
print("sanity random W-images not recognised:",bad)
# which m pass
for (s,mmv,rep) in [(4,-6,0),(4,-4,0),(3,-2,0),(4,-2,0),(5,0,0)]:
    ee_=2-mmv
    ev={2:2,4:4,6:6,8:'8b'}[ee_]
    ok=[];no=[]
    for k in itertools.product(range(-9,10),repeat=4):
        if sum(k)!=s or mm(k)!=mmv: continue
        v=sum(k[j]*n[j] for j in range(4))+reps[ev]
        (ok if is_root(v) is True else no).append(k)
    print("s",s,"m.m",mmv,"pass",sorted(ok)[:14],"fail sample",sorted(no)[:8])
# hypothesis: m with k>=0 and ... test all k>=0 with s<=7 using rep of e.e=2-m.m<=8 (8b)
for k in itertools.product(range(0,8),repeat=4):
    s=sum(k)
    if s==0 or s>6 or tuple(sorted(k,reverse=True))!=k: continue
    mv=mm(k); ee_=2-mv
    if ee_>8: continue
    ev={2:2,4:4,6:6,8:'8b'}[ee_]
    v=sum(k[j]*n[j] for j in range(4))+reps[ev]
    print("k",k,"m.m",mv,"e.e",ee_,"root",is_root(v))
