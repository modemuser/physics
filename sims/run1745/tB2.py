import numpy as np, json
from math import *
w=2*pi/3
rng=np.random.default_rng(1745)
def Qm(m): m=np.array(m); return m.sum()/np.sqrt(m).sum()**2
def fit(m,order=(2,0,1)):
    r=np.array([sqrt(m[order[k]]) for k in range(3)]); s=r.sum()/3; sig=r/s
    c=sum(sig[j]*np.exp(-1j*w*j) for j in range(3))*2/3
    return abs(c),float(np.angle(c))
conv=(2,0,1)
data={"up":([2.16,1273,172570],[0.4,5,600]),"down":([4.70,93.5,4183],[0.07,0.8,7])}   # central, 1-sigma (from memory, rough)
print("MC (Gaussian errors, from memory; scale ambiguity NOT included)")
for typ,(m,e) in data.items():
    S=[]
    for _ in range(20000):
        mm=[max(1e-3,rng.normal(a,b)) for a,b in zip(m,e)]
        A,d=fit(mm,conv); S.append((A,d,Qm(mm)))
    S=np.array(S); 
    print(typ,"A^2 =%.3f +- %.3f"%((S[:,0]**2).mean(),(S[:,0]**2).std()),"delta=%.4f +- %.4f"%(S[:,1].mean(),S[:,1].std()),"Q=%.4f +- %.4f"%(S[:,2].mean(),S[:,2].std()))
def masses(A,d): return np.array([(1+A*cos(d+w*j))**2 for j in range(3)])
def best_delta(A,rd):
    best=None
    for d in np.linspace(0,2*pi/3,20001):
        s=1+A*np.cos(d+w*np.arange(3))
        if (s<=0).any(): continue            # all roots positive (the consistent positive-root branch)
        m=np.sort(s**2); r=(m[1]/m[0],m[2]/m[1])
        e=abs(log(r[0]/rd[0]))+abs(log(r[1]/rd[1]))
        if best is None or e<best[0]: best=(e,d,r)
    return best
def ratios(m): m=sorted(m); return m[1]/m[0],m[2]/m[1]
gaps={"E9":-1/5,"E13":4/21,"E18":-1/26,"E25":6/73,"E38":72/1711}
for typ,(m,e) in data.items():
    rd=ratios(m); print("\n",typ,"data ratios",rd,"Q",Qm(m))
    cl=[]
    for r,g in gaps.items():
        for sg in (1,-1): cl.append((f"A^2=2(1{sg:+d}gap {r})",sqrt(2*(1+sg*g))))
    cl+= [("A^2=2 (lepton)",sqrt(2)),("A^2=3",sqrt(3)),("A^2=6",sqrt(6)),("A^2=2/3",sqrt(2/3))]
    for nm,A in cl:
        b=best_delta(A,rd)
        if b is None: print(f"{nm:26s} A={A:.4f}: no delta with all roots positive"); continue
        print(f"{nm:26s} A={A:.4f} Qsigned={(1+A*A/2)/3:.4f} best delta={b[1]:.4f} (delta/(2/9)={b[1]/(2/9):.3f}) ratios=({b[2][0]:.1f},{b[2][1]:.1f}) dev=({b[2][0]/rd[0]-1:+.3f},{b[2][1]/rd[1]-1:+.3f})")
    # delta candidates at A from the fit's own Q
# set values: up A^2=3 with delta 2/27 and fit; down A^2=2(1+4/21) with delta 1/9, 4/27, 2/27
print("\nfixed pairs (A,delta), ratios vs data")
for typ,A,d in [("up",sqrt(3),2/27),("up",sqrt(3),1/9),("down",sqrt(2*(1+4/21)),1/9),("down",sqrt(2*(1+4/21)),4/27),("down",sqrt(2*(1+4/21)),2/27),("down",sqrt(2*1.2),1/9)]:
    rd=ratios(data[typ][0]); s=1+A*np.cos(d+w*np.arange(3)); m=np.sort(s**2); r=(m[1]/m[0],m[2]/m[1])
    print(typ,f"A^2={A*A:.4f} delta={d:.4f} sigma={np.round(s,4)} ratios=({r[0]:.1f},{r[1]:.1f}) data=({rd[0]:.1f},{rd[1]:.1f}) dev=({r[0]/rd[0]-1:+.3f},{r[1]/rd[1]-1:+.3f})")
