import numpy as np
from math import *
from scipy.optimize import brentq
w=2*pi/3
d21,d31=7.4e-5,2.5e-3   # eV^2 (guide, from memory)
R=d21/d31
def sig(d,A=sqrt(2)): return 1+A*np.cos(d+w*np.arange(3))
def m(d,A=sqrt(2)): return np.sort(sig(d,A)**2)
def Rn(d,A=sqrt(2)): a,b,c=m(d,A); return (b*b-a*a)/(c*c-a*a)           # normal: Dm21/Dm31
def Ri(d,A=sqrt(2)): a,b,c=m(d,A); return (c*c-b*b)/(c*c-a*a)           # inverted: lightest a, close pair b,c
print("target R =",R)
ds=np.linspace(1e-6,pi/3-1e-6,200001)
for nm,f in (("normal",Rn),("inverted",Ri)):
    v=np.array([f(d) for d in ds]-R) if False else np.array([f(d)-R for d in ds])
    roots=[brentq(lambda x:f(x)-R,ds[i],ds[i+1]) for i in range(len(ds)-1) if v[i]*v[i+1]<0]
    print(nm,"roots delta in (0,pi/3):",[round(r,5) for r in roots])
    for r in roots:
        s=sig(r); mm=m(r); a,b,c=mm
        M0=sqrt((d31)/(c*c-a*a)) if nm=="normal" else sqrt(d31/(c*c-a*a))
        print("  delta=%.5f (delta-2/9=%.5f; /pi=%.4f) sigma=%s M0=%.4g eV masses=%s sum=%.4f eV"%(r,r-2/9,r/pi,np.round(s,4),M0,np.round(M0*mm,6),M0*mm.sum()))
print("\nspecific deltas")
for nm,d in (("2/9",2/9),("2/9+pi/12",2/9+pi/12),("2/9+pi/12 mod symmetry",None)):
    if d is None: continue
    s=sig(d); mm=m(d); a,b,c=mm
    print(nm,"sigma",np.round(s,4),"min sigma sign",np.sign(s.min()),"Rn=%.5f Ri=%.5f"%(Rn(d),Ri(d)), "(target %.5f)"%R)
    M0=sqrt(d31/(c*c-a*a)); mmv=M0*mm
    print("   M0=%.4g eV masses=%s sum=%.4f eV; Dm21=%.3g Dm31=%.3g"%(M0,mmv,mmv.sum(),mmv[1]**2-mmv[0]**2,mmv[2]**2-mmv[0]**2))
    # Koide Q with signed roots and with |roots| for masses M0 sigma^2
    print("   Q signed=%.4f Q |sigma|=%.4f"%((s**2).sum()/s.sum()**2,(s**2).sum()/np.abs(s).sum()**2))
# alternative reading: m_nu = sigma (mass = eigenvalue, not square)  -> masses sigma, need m>0
print("\nreading mass = eigenvalue sigma (not squared), A=sqrt2:")
def mm1(d): return np.sort(np.abs(sig(d)))
def Rn1(d): a,b,c=mm1(d); return (b*b-a*a)/(c*c-a*a)
v=[Rn1(d)-R for d in ds]; roots=[brentq(lambda x:Rn1(x)-R,ds[i],ds[i+1]) for i in range(len(ds)-1) if v[i]*v[i+1]<0]
print(" normal roots",[round(r,5) for r in roots])
for r in roots:
    a,b,c=mm1(r); M0=sqrt(d31/(c*c-a*a)); print("  delta=%.5f masses=%s sum=%.4f"%(r,np.round(M0*np.array([a,b,c]),6),M0*(a+b+c)))
