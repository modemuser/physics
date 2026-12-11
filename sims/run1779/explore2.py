from common import *
def a3lab(v): return (pair8(unit(8,6),v),pair8(unit(8,7),v),pair8(neg(theta),v))
plus=[v for v in roots if matter(v) and v[5] in (1,)]  # guess
Mp=[v for v in roots if matter(v)]
cl=defaultdict(list)
for v in Mp: cl[a3lab(v)].append(v)
for k,g in sorted(cl.items()):
    print(k,len(g),Counter((Fr(Q3(v),3),Fr(Y6(v),6),Fr(T2(v),2)) for v in g).most_common(3), 'node6coef',Counter(v[5] for v in g))
    print('  room',Counter(tuple(r*5 for r in room(v)) for v in g).most_common(4))
