# Run 1199: a box around several meeting places of the lattice (8 links each), seen through
# its outer links only. Rule at one place: out on a link = (2/8) sum of in - in on that link.
import numpy as np, itertools
rng=np.random.default_rng(1199)
D=[tuple(s) for s in itertools.product((1,-1),repeat=3)]
add=lambda x,d: tuple(np.add(x,d)); neg=lambda d: tuple(-np.array(d))
def box(cells):
    cells=[tuple(c) for c in cells]
    outer=[(x,d) for x in cells for d in D if add(x,neg(d)) not in cells]   # amount into x travelling along d, from x-d outside
    return cells,outer
def run(cells,ext,T,inner0=None):
    """ext(t) -> dict (x,d)->in-amount on outer links; returns list of dicts of out on outer links (keyed by the link it came in on)"""
    cells,outer=box(cells); inc={(x,d):0.0 for x in cells for d in D}
    if inner0: inc.update(inner0)
    outs=[]
    for t in range(T):
        e=ext(t)
        for k in outer: inc[k]=e.get(k,0.0)
        V={x:sum(inc[(x,d)] for d in D)/4 for x in cells}
        new={k:0.0 for k in inc}; o={}
        for (x,d),v in inc.items():
            y=add(x,neg(d))                       # sent back to where it came from
            if y in cells: new[(y,neg(d))]=V[x]-v
            else: o[(x,d)]=V[x]-v
        outs.append(o); inc=new
    return outs,outer,inc
shapes={"one":[(0,0,0)],"two":[(0,0,0),(1,1,1)],"three in a row":[(0,0,0),(1,1,1),(2,2,2)],
        "three bent":[(0,0,0),(1,1,1),(2,0,2)],"four in a loop":[(0,0,0),(1,1,1),(2,0,2),(1,-1,1)],
        "six":[(0,0,0),(1,1,1),(2,0,2),(1,-1,1),(2,2,2),(0,2,2)]}
print("B1  steady amounts in; after many ticks, out against (2/Q) sum in - in; B5 ticking and direction kept")
for name,cells in shapes.items():
    c,outer=box(cells); Q=len(outer); a={k:rng.uniform(0,1) for k in outer}
    outs,_,_=run(cells,lambda t:a,400); o=outs[-1]; S=sum(a.values())
    err=max(abs(o[k]-(2/Q*S-a[k])) for k in outer)
    din=sum(a[k]*np.array(k[1]) for k in outer); dout=sum(o[k]*(-np.array(k[1])) for k in outer)
    print("   %-15s Q = %2d outer links: off by %.1e ; ticking in - out %.1e ; direction in - out %.1e"%(name,Q,err,S-sum(o.values()),np.abs(din-dout).max()))
print("B2  box of two, one pulse in on one outer link at tick 0: what comes out on another outer link of the same place, tick by tick, and ratios")
c,outer=box(shapes["two"]); k0=outer[0]; k1=outer[1]; kfar=[k for k in outer if k[0]!=k0[0]][0]
outs,_,_=run(shapes["two"],lambda t:{k0:1.0} if t==0 else {},14)
s=[o[k1] for o in outs]; print("    same place:",np.round(s,5)); print("    ratios two ticks apart:",np.round([s[i+2]/s[i] for i in range(2,10,2)],4))
print("    other place:",np.round([o[kfar] for o in outs],5))
print("B3  the pulse's whole response summed over ticks, against (2/Q) - 1 on its own link and 2/Q on the others")
for name,cells in shapes.items():
    c,outer=box(cells); Q=len(outer); k0=outer[0]
    outs,_,_=run(cells,lambda t:{k0:1.0} if t==0 else {},3000)
    tot={k:sum(o[k] for o in outs) for k in outer}
    print("   %-15s own link %.6f against %.6f ; others off by at most %.1e"%(name,tot[k0],2/Q-1,max(abs(tot[k]-2/Q) for k in outer if k!=k0)))
print("B4  four in a loop: amounts +1,-1 round the inner loop, nothing coming in")
cells=shapes["four in a loop"]; c,outer=box(cells); inner0={}
ring=[tuple(x) for x in cells]
for i,x in enumerate(ring):
    for y in (ring[i-1],ring[(i+1)%4]):
        d=tuple(np.subtract(x,y)); inner0[(x,d)]=0.5*(-1)**i      # into x from y; both of x's inner amounts of one sign
# make each place's sum nothing: one inner amount +, the other -
inner0={}
for i,x in enumerate(ring):
    yp,yn=ring[i-1],ring[(i+1)%4]
    inner0[(x,tuple(np.subtract(x,yp)))]=1.0; inner0[(x,tuple(np.subtract(x,yn)))]=-1.0
outs,_,inc=run(cells,lambda t:{},1000,inner0)
print("    largest amount ever seen on an outer link in 1000 ticks: %.1e ; sum of squares still inside: %.3f (began 8)"%(max(abs(v) for o in outs for v in o.values()),sum(v*v for v in inc.values())))
