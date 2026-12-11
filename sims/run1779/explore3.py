from common import *
def a3lab(v): return (pair8(unit(8,6),v),pair8(unit(8,7),v),pair8(neg(theta),v))
Mall=[v for v in roots if matter(v)]
cls=defaultdict(list)
for v in Mall: cls[a3lab(v)].append(v)
for k,g in cls.items():
    ps={tuple(i for i,x in enumerate(room(v)) if x*5==4) for v in g}
    ps={p for p in ps if len(p)==1}
    # trip of members
    print(k,ps,Counter((v[5],v[6],v[7]) for v in g), Counter(Fr(Y6(v),6) for v in g if T2(v)!=0))
