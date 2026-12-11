import sys, json; sys.path.insert(0,'<local-path>')
from lib60 import *
def r_dirac(om,m0,m1=0.0):
    q0=np.sqrt(om**2-m0**2); q1=np.sqrt(om**2-m1**2); a0=om+m0; a1=om+m1
    return (q0*a1-q1*a0)/(q0*a1+q1*a0)
def kmean(psi,sl):
    # momentum expectation in a region via local fourier (region-windowed)
    p=np.zeros_like(psi); p[:,sl]=psi[:,sl]
    c=np.fft.fft(p,axis=1); w=(abs(c)**2).sum(0); jj=np.fft.fftfreq(psi.shape[1],1.0/psi.shape[1]); kk=4*np.pi*jj/psi.shape[1]
    return (w*kk).sum()/w.sum(), w.sum()
def run(m0,k0,v0=None,N=4096,s=40,T=None,m1=0.0):
    xs0=N//4; xstep=N//2
    mx=np.where(np.arange(N)<xstep,m0,m1)
    psi=make_packet(N,xs0/2.0,k0,s,m0,v0=v0)
    om=np.arccos(np.cos(m0)*np.cos(k0/2))
    v=np.cos(m0)*np.sin(k0/2)/(2*np.sin(om))
    T=int(((xstep-xs0)/2.0)/v+ 4*s/0.3+250) if T is None else T
    for t in range(T): psi=tick16(psi,mx)
    sl_l=slice(0,xstep); sl_r=slice(xstep,N)
    Rw=(abs(psi[:,sl_l])**2).sum(); Tw=(abs(psi[:,sl_r])**2).sum()
    kr,_=kmean(psi,sl_l); kt,_=kmean(psi,sl_r)
    LR_r=((abs(psi[:8,sl_l])**2).sum(),(abs(psi[8:,sl_l])**2).sum()); LR_t=((abs(psi[:8,sl_r])**2).sum(),(abs(psi[8:,sl_r])**2).sum())
    return dict(m0=m0,k0=k0,om=om,R=Rw,T=Tw,R_dirac=r_dirac(om,m0,m1)**2,kr=kr,kt=kt,kt_pred=2*om if m1==0 else None,LRr=LR_r,LRt=LR_t,norm=Rw+Tw)
if __name__=='__main__':
    out=[]
    m0=0.25
    for k0 in (0.35,0.5,0.8,1.2,1.8,2.6):
        r=run(m0,k0); out.append(r); print({a:(np.round(b,4) if not isinstance(b,tuple) else tuple(np.round(b,4))) for a,b in r.items()},flush=True)
    json.dump(out,open('t3.json','w'),default=float)
