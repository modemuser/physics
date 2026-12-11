# Run 1198: the pull per line, from scattering under a field at rest.
# Two fields scatter by R1 on the lattice's eight links: bits om and ticks al = 1 - om.
# Per line k at a cell: f = amount going along +m_k, b = along -m_k; ticking f+b, direction f-b.
import numpy as np, itertools
n=30; d=[np.array(s) for s in itertools.product((1,-1),repeat=3)]
opp=[[k for k in range(8) if (d[k]==-dd).all()][0] for dd in d]
X,Y,Z=np.meshgrid(*[np.arange(n,dtype=float)-n/2]*3,indexing='ij')
om=0.62+0.004*X-0.003*Y+0.002*Z+0.0002*X*Y-0.0001*Y*Z+0.0001*(X*X-Y*Y); al=1-om
sh=lambda F,v: np.roll(F,shift=tuple(v),axis=(0,1,2))
def start(V): return [(V+sh(V,dd))/4 for dd in d]
def step(inc):
    Vn=sum(inc)/4; out=[Vn-inc[i] for i in range(8)]
    return [sh(out[opp[i]],d[i]) for i in range(8)]
c0=(n//2+1,n//2-2,n//2+3)                       # one cell well inside
lines=[i for i in range(8) if d[i][0]==1]       # four lines, forward = the link with +x
def read(inc):  # per line: ticking, direction
    return np.array([[inc[i][c0]+inc[opp[i]][c0], inc[i][c0]-inc[opp[i]][c0]] for i in lines])
N=al/om; lnN=np.log(N)
slope=lambda F,i: (sh(F,-d[i])[c0]-sh(F,d[i])[c0])/2      # ahead less behind, over two links
B=start(om); A=start(al); rb=[read(B)]; ra=[read(A)]
for t in range(8): B=step(B); A=step(A); rb.append(read(B)); ra.append(read(A))
rb=np.array(rb); ra=np.array(ra)
print("P5  direction of line 0 (bits) at ticks 0..3 over (behind - ahead)/4: ",np.round(rb[:4,0,1]/((sh(om,d[lines[0]])[c0]-sh(om,-d[lines[0]])[c0])/4),6))
print("P1  gain of direction per tick against (behind - ahead)/2, all lines, ticks: %.1e"%max(abs((rb[t+1,k,1]-rb[t,k,1])-(-slope(om,lines[k]))) for t in range(8) for k in range(4)))
print("    gain of speed (direction over ticking) per tick against minus the slope of ln om along the line:")
for k in range(4):
    g=(rb[1:,k,1]/rb[1:,k,0]-rb[:-1,k,1]/rb[:-1,k,0])
    print("      line %d: %.6e .. %.6e   minus slope of ln om: %.6e"%(k,g.min(),g.max(),-slope(np.log(om),lines[k])))
m=np.array([d[i] for i in lines],float)
D=lambda r: (r[:,:,1][:,:,None]*m[None]).sum(1)
g3=np.array([(sh(om,-e)[c0]-sh(om,e)[c0])/2 for e in np.eye(3,dtype=int)])
print("P2  cell's direction gain per tick:",np.round(D(rb)[1]-D(rb)[0],6)," minus (4/3)*3 slopes (links have length sqrt3):",np.round(-4*g3,6)," ticking gain: %.1e"%(rb[1,:,0].sum()-rb[0,:,0].sum()))
print("P3  ticks' gain of speed less bits', against minus the slope of ln N along the line (N = al/om):")
for k in range(4):
    ga=(ra[1:,k,1]/ra[1:,k,0]-ra[:-1,k,1]/ra[:-1,k,0]); gb=(rb[1:,k,1]/rb[1:,k,0]-rb[:-1,k,1]/rb[:-1,k,0])
    print("      line %d: tick 1 %.6e, tick 8 %.6e   minus slope of ln N: %.6e"%(k,(ga-gb)[0],(ga-gb)[-1],-slope(lnN,lines[k])))
print("P4  speed of the ticks against the bits on line 0 at ticks 0..8 (straight line, no bend):",np.round(ra[:,0,1]/ra[:,0,0]-rb[:,0,1]/rb[:,0,0],5))
