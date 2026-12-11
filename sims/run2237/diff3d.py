"""run2237 diff3d.py: the count law on file (classical walkers with the squares of S8, CRY-567 B / CRY-572):
place totals obey 2 n(t+1) = mean_8 n(t) + n(t-1) (+ 2 s(t) for a source). A Gaussian source (sigma = 2
doubled units) moving along z at beta (light = 1 doubled unit per tick, so V = beta). Periodic box; the mean is
removed (the total grows by the injection). Single places ahead, behind, beside at r = 8, 12, 16 (doubled).
Compared with the wave rule's ratio (1 ahead, 1 behind, gamma beside, for a point) and with the continuum
diffusive comoving field exp(-V r (1 + cos theta)/(2D)), D = 1/6 doubled^2/tick (= 1/24 cube^2/tick)."""
import numpy as np, json, time
NX=96; NZ=256; SIG=2.0
def mean8(f):
    g=np.roll(f,1,0); g+=np.roll(f,-1,0); g*=0.5
    h=np.roll(g,1,1); h+=np.roll(g,-1,1); h*=0.5
    g=np.roll(h,1,2); g+=np.roll(h,-1,2); g*=0.5
    return g
def run(beta,TEND):
    t0=time.time()
    n0=np.zeros((NX,NX,NZ)); n1=np.zeros_like(n0)
    W=12; loc=np.arange(-W,W+1); cx=NX//2; cz=NZ//2
    for t in range(TEND):
        zs=beta*(t-TEND); iz=int(np.round(zs))
        LX,LY,LZ=np.meshgrid(loc,loc,loc+iz,indexing='ij')
        s=np.exp(-((LX)**2+(LY)**2+(LZ-zs)**2)/(2*SIG*SIG))
        n2=0.5*(mean8(n1)+n0)
        n2[np.ix_(np.arange(cx-W,cx+W+1),np.arange(cx-W,cx+W+1),(np.arange(cz+iz-W,cz+iz+W+1))%NZ)]+=s
        n0,n1=n1,n2
    n=n1-n1.mean()
    rec={}
    for d in (8,12,16):
        rec[d]=dict(ahead=float(n[cx,cx,cz+d]),behind=float(n[cx,cx,cz-d]),beside=float(n[cx+d,cx,cz]))
    print(f'beta={beta} TEND={TEND} ({time.time()-t0:.0f}s)')
    return rec
res={}
for beta,TE in ((0.0,3000),(0.02,3000),(0.1,1500)):
    res[beta]=run(beta,TE)
D=1/6.
for beta in (0.02,0.1):
    for d in (8,12,16):
        r0=res[0.0][d]; rb=res[beta][d]
        line=(f"beta={beta} r={d}: ratio to rest  ahead {rb['ahead']/r0['ahead']:.4f}  behind {rb['behind']/r0['behind']:.4f}  beside {rb['beside']/r0['beside']:.4f}"
              f" | ahead/behind {rb['ahead']/rb['behind']:.4f}  diffusion (continuum, point) {np.exp(-beta*d/D):.4f}  wave rule (point) 1")
        print(line)
json.dump({str(k):v for k,v in res.items()},open('<local-path>','w'),indent=1)
