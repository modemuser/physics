import sys, json; sys.path.insert(0,'<local-path>')
from lib60 import *
from t3 import r_dirac, run
def Ravg(m0,k0,s,N=4096):
    jj=np.fft.fftfreq(N,1.0/N); kk=4*np.pi*jj/N; w=np.exp(-2*s**2*(kk-k0)**2); w/=w.sum()
    ok=kk>0; om=np.arccos(np.cos(m0)*np.cos(kk/2)); good=(om>m0+1e-9)&ok
    R=np.where(good,r_dirac(np.maximum(om,m0+1e-12),m0)**2,1.0)
    return (w*R)[ok].sum()/w[ok].sum()
rng=np.random.default_rng(5)
m0=0.25
res=[]
for k0 in (0.35,0.8,1.8):
    for s in (40,):
        base=run(m0,k0,s=s)
        print('k0',k0,'R',round(base['R'],4),'Dirac at k0',round(base['R_dirac'],4),'Dirac averaged',round(Ravg(m0,k0,s),4),flush=True)
        # different initial vectors
        Rs=[]
        for j in range(3):
            v0=rng.normal(size=16)+1j*rng.normal(size=16)
            r=run(m0,k0,v0=v0,s=s); Rs.append(r['R'])
        print('   random v0 R:',np.round(Rs,4),flush=True)
        res.append(dict(k0=k0,R=base['R'],Rdirac=base['R_dirac'],Ravg=Ravg(m0,k0,s),Rrand=Rs))
json.dump(res,open('t4.json','w'),default=float)
