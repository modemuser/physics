import math, numpy as np
from scipy.optimize import brentq
s2=math.sqrt(2)
def m(d,j): return (1+s2*math.cos(d+2*math.pi*j/3))**2
def Qf(a,b,c): return (a+b+c)/(math.sqrt(a)+math.sqrt(b)+math.sqrt(c))**2
# masses for delta in (0,2pi/3?): label ordering: find delta in [0,2pi) where sorted triple has given ratios
def triple(d): 
    v=sorted(m(d,j) for j in range(3)); return v
def delta_for_ratio(r_big_small, lo=0.0, hi=2*math.pi/3):
    # scan for delta giving max/min ratio r
    ds=np.linspace(0,2*math.pi,200001); 
    best=[]
    f=[ (max(m(d,j) for j in range(3))/min(m(d,j) for j in range(3))) for d in ds[::50]]
    return ds[::50],np.array(f)
ds,f=delta_for_ratio(0)
def solve_delta(r,mid=None):
    sols=[]
    for i in range(len(ds)-1):
        if (f[i]-r)*(f[i+1]-r)<0:
            if abs(f[i]-f[i+1])<1e9:
                sols.append(brentq(lambda d:(max(m(d,j) for j in range(3))/min(m(d,j) for j in range(3)))-r,ds[i],ds[i+1],xtol=1e-14))
    return sols
# need exact solving: ratio smallest->largest for Koide parametrization near the lepton arrangement
r_end=278208/80
for d in solve_delta(r_end):
    v=triple(d); print(f"delta {d:.10f} (mod 2pi/3: {d%(2*math.pi/3):.10f}) sorted ratios mid {v[1]/v[0]:.5f} top {v[2]/v[0]:.4f}")
d22=2/9
for dd in (2/9,0.2222220471):
    v=sorted(m(dd+2*math.pi*0/3,j) for j in range(3))
    # the lepton assignment: use j with delta=2/9 and labelling e,mu,tau from smallest to largest
    print(f"delta={dd}: Koide (Q=2/3) masses sorted ratios mid {v[1]/v[0]:.6f}, top {v[2]/v[0]:.5f}, top/mid {v[2]/v[1]:.5f}")
# the delta with exact 2/9: which sorted-ordering? scan deltas near 2/9 + k 2pi/3 and mirrored
for base in (2/9,-2/9):
    for kk in range(3):
        d=base+kk*2*math.pi/3; v=triple(d)
        print(f"  d={d:.6f}: mid {v[1]/v[0]:.5f} top {v[2]/v[0]:.4f}")
# ends-only delta: the one among solutions closest to 2/9 mod 2pi/3 up to sign
c=[]
for d in solve_delta(r_end):
    for s in (1,-1):
        e=(s*d)%(2*math.pi/3); e2=min(e,2*math.pi/3-e); c.append((abs(e2-2/9),e2,d))
c.sort(); print("closest:",c[:3])
dends=c[0][1]; print("delta_ends (reduced) =",dends,"vs 2/9: rel",dends/(2/9)-1,"vs measured 0.2222220471 rel",dends/0.2222220471-1)
v=triple(c[0][2]); print("implied mid ratio (Q=2/3, ends 17388/5):",v[1]/v[0], "mid m=",80*v[1]/v[0])
# sensitivity of tau/e to delta near 2/9
def top(d): v=triple(d); return v[2]/v[0], v[1]/v[0]
for dd in (2/9,2/9+1e-4,0.2222220471):
    dn=min((abs(((s*d)%(2*math.pi/3))-dd),(s*d)%(2*math.pi/3),d) for d in [dd+k*2*math.pi/3 for k in range(3)]+[ -dd+k*2*math.pi/3 for k in range(3)] for s in (1,))
    print(dd,top(dd),top(-dd),top(dd+2*math.pi/3),top(dd-2*math.pi/3),top(-dd+2*math.pi/3))
# Q(x) and delta vs x
print("x, Q(80,x,278208), 2/3-Q")
for x in (16000,16400,16500,16541.46,16542.288,16600,16625,16700,17000,17200):
    print(x, f"{Qf(80,x,278208):.7f} {2/3-Qf(80,x,278208):+.3e}")
h=1.0; dQ=(Qf(80,16625+h,278208)-Qf(80,16625-h,278208))/(2*h); print("dQ/dx at 16625",dQ," so Q=2/3 needs dx=",(2/3-Qf(80,16625,278208))/dQ)
