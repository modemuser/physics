# run 1746 A(ii): P = psi^2 of one light packet (exact band theta) against P evolved by the scalar law omega_s(K)=2 theta(K/2).
# Local momentum grid around k0 (scale-free in k0*sigma); comoving frame; 3D (d=2 transverse) and 2D (d=1) variants.
import numpy as np, json, os, sys
HERE=os.path.dirname(os.path.abspath(__file__))
def th(kx,ky,kz): return 0.5*np.arccos(np.cos(kx)*np.cos(ky)*np.cos(kz))
def run(dirn,k0mag,ksig,ts_over_zR,N=48,span=8.0,dim=3):
    n=np.array(dirn,float); n/=np.linalg.norm(n); k0=k0mag*n
    sigma=ksig/k0mag
    dk=span/N/sigma*2/ (1)    # momentum spacing: total range N*dk = 2*span/sigma
    dk=2*span/sigma/N
    q1=(np.arange(N)-N//2)*dk
    # frame: orthonormal basis (par, perp1, perp2)
    a=np.array([1.,0,0]) if abs(n[0])<0.9 else np.array([0,1.,0])
    e1=np.cross(n,a); e1/=np.linalg.norm(e1); e2=np.cross(n,e1)
    Np=N; Nt=N if dim==3 else 1
    qp=q1[:,None,None]; q1p=q1[None,:,None]; q2p=(q1 if dim==3 else np.zeros(1))[None,None,:]
    qv=qp[...,None]*n+q1p[...,None]*e1+q2p[...,None]*e2     # shape (N,N,Nt,3)
    kv=k0+qv
    # gaussian momentum amplitude: psi(x)=exp(-x^2/2 sigma^2) -> psi_hat ~ exp(-q^2 sigma^2/2)
    q2=(qv**2).sum(-1)
    ah=np.exp(-q2*sigma**2/2)
    om=th(kv[...,0],kv[...,1],kv[...,2])
    th0=th(*k0); gv=np.array([0,0,0.])  # group velocity at k0 by finite diff
    h=1e-6
    for i in range(3):
        d=np.zeros(3); d[i]=h; gv[i]=(th(*(k0+d))-th(*(k0-d)))/(2*h)
    # comoving phase: om - gv.q - th0
    wc=om-th0-(qv@gv)
    # spatial field by inverse FFT over q-grid (q-axes order par,perp1,perp2)
    def to_x(F): return np.fft.fftshift(np.fft.ifftn(np.fft.ifftshift(F)))
    def to_q(F): return np.fft.fftshift(np.fft.fftn(np.fft.ifftshift(F)))
    zR=k0mag*sigma**2         # Rayleigh-like time scale: ticks (c=1/2: use units of t_R = 2 * kappa... we report t/(k0 sigma^2))
    out=[]
    psi0=to_x(ah)
    P0=psi0**2
    P0q=to_q(P0)
    # Pq grid: K = 2k0 + Q with Q on the same grid (since x-grid dual spacing identical): omega_s(K)=2 th(k0+Q/2)
    kvs=k0+qv/2
    oms=2*th(kvs[...,0],kvs[...,1],kvs[...,2])
    wcs=oms-2*th0-(qv@gv)       # comoving: subtract 2 th0 and gv.Q (Q=2q)... Q is full relative momentum: gv.Q
    for tt in ts_over_zR:
        t=tt*zR
        psit=to_x(ah*np.exp(-1j*wc*t)); Pe=psit**2
        Pi=to_x(P0q*np.exp(-1j*wcs*t))
        nrm=np.sqrt((np.abs(Pe)**2).sum())
        err=np.sqrt((np.abs(Pe-Pi)**2).sum())/nrm
        # peak and norm ratio
        out.append(dict(t_over_k0sig2=tt,err=float(err),peakE=float(np.abs(Pe).max()),peakI=float(np.abs(Pi).max()),L2E=float(nrm),L2I=float(np.sqrt((np.abs(Pi)**2).sum()))))
    return out
if __name__=='__main__':
    res={}
    for dirn,nm in (([0,0,1],'z'),([1,1,1],'111')):
        for ksig in (6.3,63.,628.):
            for dim in (2,3):
                N=48 if dim==3 else 128
                r=run(dirn,0.3,ksig,[0.0,0.01,0.1,0.5,1.0,2.0],N=N,dim=dim)
                res['%s_ks%g_d%d'%(nm,ksig,dim-1)]=r
                print(nm,'k0*sigma=%g (lambda/sigma=%.3g) d_perp=%d'%(ksig,2*np.pi/ksig,dim-1),' '.join('t/(k s^2)=%g: err=%.3e peakE/peakI=%.3f'%(x['t_over_k0sig2'],x['err'],x['peakE']/x['peakI']) for x in r))
    json.dump(res,open(os.path.join(HERE,'A2.json'),'w'))
