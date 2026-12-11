# run 1699 task B2b: a time-dependent QUADRUPOLE source (two orbiting bodies, the 2*Omega_orbit component) in the unitary net's scalar rule.
# Frequency domain on an integer lattice (hops (+-1,+-1,+-1) per tick, M = Cx Cy Cz, cos Omega = F(k) = prod cos k_a on shells),
# retarded via Omega -> Omega + i eta. First order: psi; its Hessian (the tidal tensor) and its gradient; second order: Re(d_a psi d_b psi*).
import os,sys,json
os.environ['OMP_NUM_THREADS']='2'
import numpy as np
Nn=int(sys.argv[1]) if len(sys.argv)>1 else 96
Om=float(sys.argv[2]) if len(sys.argv)>2 else 0.4
eta=float(sys.argv[3]) if len(sys.argv)>3 else 0.02
d=4
kk=2*np.pi*np.fft.fftfreq(Nn)          # kappa per site
KX,KY,KZ=np.meshgrid(kk,kk,kk,indexing='ij')
F=np.cos(KX)*np.cos(KY)*np.cos(KZ)
s=np.zeros((Nn,Nn,Nn),complex)
def idx(a): return a%Nn
# quadrupole source (E-type): + at (+-d,0,0), - at (0,+-d,0)
for sgn,(x,y,z) in [(1,(d,0,0)),(1,(-d,0,0)),(-1,(0,d,0)),(-1,(0,-d,0))]: s[idx(x),idx(y),idx(z)]+=sgn
sk=np.fft.fftn(s)
zc=np.cos(Om+1j*eta)
mask=np.exp(-(KX**2+KY**2+KZ**2)/(2*0.45**2))*((np.abs(KX)<np.pi/2)&(np.abs(KY)<np.pi/2)&(np.abs(KZ)<np.pi/2))*np.exp(-(KX**2+KY**2+KZ**2)*1.5**2/2)   # the smooth sector near kappa=0 (the lattice also has copies near (pi,pi,0) etc.)
G=mask*sk/(2*(zc-F))
psi=np.fft.ifftn(G)
grad=[np.fft.ifftn(1j*[KX,KY,KZ][a]*G) for a in range(3)]
H=[[np.fft.ifftn(-[KX,KY,KZ][a]*[KX,KY,KZ][b]*G) for b in range(3)] for a in range(3)]
# amplitudes are multiplied by exp(eta r) (vg=1 site/tick) to remove the retardation damping
# shells of radius r around the origin: sample points on sphere (Fibonacci) with parity as lattice
def shell(r,npt=400):
    i=np.arange(npt)+0.5; ph=np.arccos(1-2*i/npt); th=np.pi*(1+5**0.5)*i
    n=np.stack([np.cos(th)*np.sin(ph),np.sin(th)*np.sin(ph),np.cos(ph)],1)
    pts=np.rint(r*n).astype(int); return n,pts
def decomp(T,n):
    # T: (3,3) complex/real tensor at a point; n radial direction. returns squared norms: longitudinal, trace-transverse, TT, mixed (vector-like)
    Pt=np.eye(3)-np.outer(n,n)
    L=np.outer(n,n)*(n@T@n)
    mix=np.outer(n,n@T@Pt)+np.outer(Pt@T@n,n)
    Tt=Pt@T@Pt; tr=np.trace(Tt)/2*Pt; tt=Tt-tr
    nr=lambda x:np.sum(np.abs(x)**2)
    return nr(L),nr(tr),nr(tt),nr(mix)
res=[]
for r in [6,8,10,14,18,22,26,30,34,38]:
    n,pts=shell(r)
    aL=aTr=aTT=aMix=0; amp=0; g2=0; sL=sTr=sTT=sMix=0; samp=0
    for i in range(len(n)):
        p=tuple(idx(pts[i]))
        Hm=np.array([[H[a][b][p] for b in range(3)] for a in range(3)])
        nn=n[i]  # use true direction of the sampled point
        pr=pts[i]/np.linalg.norm(pts[i]); nn=pr
        a1,a2,a3,a4=decomp(Hm,nn); aL+=a1;aTr+=a2;aTT+=a3;aMix+=a4
        gv=np.array([grad[a][p] for a in range(3)])
        T2=np.real(np.outer(gv,np.conj(gv)))      # second order stress-type bilinear
        b1,b2,b3,b4=decomp(T2.astype(complex),nn); sL+=b1;sTr+=b2;sTT+=b3;sMix+=b4
        amp+=abs(psi[p])**2
    tot=aL+aTr+aTT+aMix; stot=sL+sTr+sTT+sMix
    res.append(dict(r=r,psi_rms=float(np.sqrt(amp/len(n))),hess_rms=float(np.sqrt(tot/len(n))),hess_long=float(aL/tot),hess_trT=float(aTr/tot),hess_TT=float(aTT/tot),hess_mix=float(aMix/tot),
                    stress_rms=float(np.sqrt(stot/len(n))),stress_long=float(sL/stot),stress_TT=float(sTT/stot)))
    print(res[-1],flush=True)
rr=np.array([x['r'] for x in res],float)
def slope(key,lo,hi,pw=1):
    m=(rr>=lo)&(rr<=hi); y=np.array([x[key] for x in res])*np.exp(pw*eta*rr)
    return float(np.polyfit(np.log(rr[m]),np.log(y[m]),1)[0])
out=dict(N=Nn,Omega=Om,eta=eta,res=res,
  slope_psi_far=slope('psi_rms',18,38),slope_hess_far=slope('hess_rms',18,38),slope_stress_far=slope('stress_rms',22,38,2),
  slope_hess_near=slope('hess_rms',6,10))
print({k:v for k,v in out.items() if k.startswith('slope')})
json.dump(out,open('<local-path>'%(Nn,str(Om).replace('.','')),'w'),indent=1)
