# Run 1197a: scattering on the lattice's eight links, from the halves worked out by hand.
# inc[e][x] = amount coming into cell x along link e (from cell x - d_e... it travels along d_e).
# Rule: out along the link it came from = V - inc, V = (2/8) sum of inc. Field V kept the same?
import numpy as np, itertools
n=28; d=[np.array(s) for s in itertools.product((1,-1),repeat=3)]
X,Y,Z=np.meshgrid(*[np.arange(n,dtype=float)-n/2]*3,indexing='ij')
V=0.3+0.010*X-0.006*Y+0.004*Z+0.0007*X*Y-0.0005*Y*Z+0.0003*(X*X-Y*Y)     # same as the mean of its 8 neighbours
sh=lambda F,v: np.roll(F,shift=tuple(v),axis=(0,1,2))        # sh(F,v)[x] = F[x - v]
def formula(t): return [ (V+sh(V,dd))/4 + (t/2)*(sh(V,dd)-V) for dd in d ]   # travelling along dd, came from x - dd
inc=formula(0)
core=lambda F,k: F[k:-k,k:-k,k:-k]
print("mean of neighbours less V, inside: %.1e"%np.abs(core(sum(sh(V,dd) for dd in d)/8-V,2)).max())
for t in range(1,9):
    Vn=sum(inc)/4
    out=[Vn-inc[i] for i in range(8)]                 # sent back: travels along -d_i
    new=[None]*8
    for i,dd in enumerate(d):
        j=[k for k in range(8) if (d[k]==-dd).all()][0]   # what now travels along dd was sent back from inc along -dd
        new[i]=sh(out[j],dd)
    inc=new; k=t+2; F=formula(t)
    print("tick %d: field against V %.1e ; link amounts against the formula %.1e ; a line's ticking change per tick against half the difference across it %.1e"
          %(t,np.abs(core(sum(inc)/4-V,k)).max(),max(np.abs(core(inc[i]-F[i],k)).max() for i in range(8)),
            np.abs(core((inc[0]+inc[7])-(formula(t-1)[0]+formula(t-1)[7])-(sh(V,d[0])-sh(V,d[7]))/2,k)).max()))
