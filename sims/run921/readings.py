"""Run 921 pre-check: which wiring readings reproduce the brief's facts? (exhaustive, 2^10 starts)
Nodes: c0,c1,c2 (triangle c0<-c2, c1<-c0, c2<-c1), p0..p4 (pentagon pk<-p(k-1)), l0, l1 (l1 = NOR(l0)).
Readings: up = which triangle node also feeds p0 (None = no upward wire); vp = pentagon node read by the valve;
tri = triangle node that reads l1 in the full loop."""
import itertools
def run(up, vp, tri, valve, full):
    def step(s):
        c0,c1,c2,p0,p1,p2,p3,p4,l0,l1 = s
        c = [c0,c1,c2]; p=[p0,p1,p2,p3,p4]
        nor = lambda *a: int(not any(a))
        nc = [nor(c[2]), nor(c[0]), nor(c[1])]
        if full: nc[tri] = nor(c[(tri-1)%3], l1)
        np_ = [nor(p[4]) if up is None else nor(p[4], c[up])] + [nor(p[k-1]) for k in range(1,5)]
        nl0 = nor(l1, p[vp]) if valve=="NOR" else int(not (l1 and p[vp]))
        return tuple(nc+np_+[nl0, nor(l0)])
    res = {"c6":0,"pinned":0,"c6_and_pinned":0}
    for s in itertools.product((0,1), repeat=10):
        seen = {}; t=0
        while s not in seen:
            seen[s]=t; s=step(s); t+=1
        P = t - seen[s]
        cyc=[s]
        for _ in range(P-1): cyc.append(step(cyc[-1]))
        cols = [x[:3] for x in cyc]
        # colour period
        cp = next(q for q in range(1,P+1) if P%q==0 and all(cols[i]==cols[(i+q)%P] for i in range(P)))
        pinned = all(x[8]==1 and x[9]==0 for x in cyc)
        res["c6"] += cp==6; res["pinned"] += pinned; res["c6_and_pinned"] += (cp==6 and pinned)
    return res
print("free triangle alone: colour period 6 share = 6/8 of triangle states (000,111 give period 2)")
for up in (None, 0):
    for vp in range(5):
        for tri in (0,):
            r = {(v,f): run(up,vp,tri,v,f) for v in ("NAND","NOR") for f in (False,True)}
            print(f"up={up} vp=p{vp} tri=c{tri}: " + "  ".join(f"{v}/{'full' if f else 'one'}: c6 {x['c6']/1024:.3f} pinned {x['pinned']/1024:.3f}" for (v,f),x in r.items()))
