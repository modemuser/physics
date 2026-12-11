# mechanism check for universality + nulls
from common import *
C,T,th,orb,W,S=e8_setup()
d=json.load(open("partD.json"))["E8"]
# universality check: all 8-subset dets of 10-link windows equal up to sign between orbits
roots=[tuple(int(x) for x in r) for r in lib.RO]
seen=set(); orbs=[]
for r in roots:
    if r in seen: continue
    o=orbit(T,vec(r),30)
    for v in o: seen.add(tuple(int(x) for x in v))
    orbs.append(o)
def subdets(o,k):
    out=[]
    for S_ in itertools.combinations(range(k),8):
        out.append(abs(int(sp.Matrix.hstack(*[o[j] for j in S_]).det())))
    return out
base=subdets(orbs[4],10)
for i,o in enumerate(orbs):
    print("orbit",i,"abs 8x8 minors of the first 10 links equal to hub's, subset by subset:",subdets(o,10)==base)
print("distinct |minors| of the hub window of 10:",sorted(set(base)))
