import sys, json; sys.path.insert(0,'<local-path>')
from lib60 import *
from t3 import r_dirac
def Rstep(m,k):
    ph=k/2; om=np.arccos(np.cos(m)*np.cos(ph)); v=np.cos(m)*np.sin(ph)/np.sin(om); return (1-v)/(1+v)
xs=None
def run_slab(m0,k0,d_cubes,N=4096,s=40,v0=None,snap=None):
    g0=N//4; a=N//2; b=a+int(2*d_cubes)
    mx=np.where((np.arange(N)>=a)&(np.arange(N)<b),0.0,m0)
    psi=make_packet(N,g0/2.0,k0,s,m0,v0=v0)
    om=np.arccos(np.cos(m0)*np.cos(k0/2)); v=np.cos(m0)*np.sin(k0/2)/(2*np.sin(om))
    T=int(((a-g0)/2.0)/0.45+ d_cubes/0.5+ 4*s/0.3+ 150)
    X=swapW(T1); xg=np.arange(N)/2.0; snaps={}
    for t in range(T):
        psi=tick16(psi,mx)
        if snap and t in snap:
            snaps[t]=psi.copy()
    left=(abs(psi[:,:a])**2).sum(); mid=(abs(psi[:,a:b])**2).sum(); right=(abs(psi[:,b:])**2).sum()
    return dict(R=left,inside=mid,T=right),snaps,mx
if __name__=='__main__':
    m0=0.25; out=[]
    # transmission through slab vs omega, d=20 cubes
    for k0 in (0.35,0.5,0.8,1.2,1.8):
        r,_,_=run_slab(m0,k0,20.0)
        om=np.arccos(np.cos(m0)*np.cos(k0/2))
        r.update(k0=k0,om=om,Rstep=Rstep(m0,k0)); out.append(r)
        print({a:round(float(b),4) for a,b in r.items()},flush=True)
    json.dump(out,open('t6.json','w'),default=float)
