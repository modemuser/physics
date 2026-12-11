# run 1748 A1: far field of the six pair counts under C2 (componentwise lattice scalar law) and C3 (Einstein-form law), driven by run 1746's conserved binary source.
# P ~ w * integral dOmega_k kappa^2 |S(kappa n)|^2 / |dF/dkappa|  (exact Im of the lattice Green function 1/(2(cos w - F(k) - i0))).
import numpy as np, sys, json, os
from math import erf, sqrt, pi, exp
sys.path.insert(0,'<local-path>')
from B1 import sphere
from scipy.optimize import brentq
HERE=os.path.dirname(os.path.abspath(__file__))
def kappa_lat(n,w):
    f=lambda k: np.prod(np.cos(k*n/2))-np.cos(w)
    k0=2*w; return brentq(f,0.5*k0,1.5*k0)
def dFdk(n,kap,h=1e-6):
    F=lambda k: np.prod(np.cos(k*n/2)); return (F(kap+h)-F(kap-h))/(2*h)
def basis(n):
    a=np.array([1.,0,0]) if abs(n[0])<0.9 else np.array([0,1.,0])
    e1=np.cross(n,a); e1/=np.linalg.norm(e1); e2=np.cross(n,e1)
    ep=(e1+1j*e2)/np.sqrt(2); em=(e1-1j*e2)/np.sqrt(2)
    return ep,em
def helicity(S,n):
    ep,em=basis(n)
    # orthonormal sym-tensor basis, component = <B, S> with B conj
    B={+2:np.outer(ep,ep),-2:np.outer(em,em),
       +1:(np.outer(n,ep)+np.outer(ep,n))/np.sqrt(2),-1:(np.outer(n,em)+np.outer(em,n))/np.sqrt(2),
       '0nn':np.outer(n,n),'0tr':(np.outer(ep,em)+np.outer(em,ep))/np.sqrt(2)}
    return {k:abs((b.conj()*S).sum())**2 for k,b in B.items()}
def Lam(n):
    P=np.eye(3)-np.outer(n,n); return lambda S: P@S@P-0.5*P*np.trace(P@S)
def run(N,L,sb,vc,nth=8,nph=8,Nt=8):
    G=1.0; m=1.0; R=1.0; s=2*R
    F=G*m*m/s**2*(erf(s/(2*sb))-s/(sb*sqrt(pi))*exp(-s*s/(4*sb*sb)))
    Om=sqrt(F/(m*R)); c=R*Om/vc
    h=L/N; g=(np.arange(N)-N//2)*h
    X,Y,Z=np.meshgrid(g,g,g,indexing='ij')
    kk=2*np.pi*np.fft.fftfreq(N,d=h); KX,KY,KZ=np.meshgrid(kk,kk,kk,indexing='ij'); K2=KX**2+KY**2+KZ**2; K2[0,0,0]=1
    Kv=[KX,KY,KZ]
    def blob(p):
        d2=0
        for X_,p_ in zip((X,Y,Z),p):
            d=(X_-p_); d=(d+L/2)%L-L/2; d2=d2+d**2
        r=np.exp(-d2/(2*sb**2)); return m*r/np.sum(r)/h**3
    def grad_phi(rho):
        rh=np.fft.fftn(rho); rh[0,0,0]=0; ph=-4*pi*G*rh/K2
        return [np.fft.ifftn(1j*Kc*ph).real for Kc in Kv]
    ts=np.arange(Nt)*2*pi/Om/Nt
    dirs=list(sphere(nth,nph)); om2=2*Om
    # lattice wavenumber: w_lat = 2 Om in ticks with c_lat=1/2 cube/tick and R = 1 cube side
    w_lat=vc*0.5/R*2    # 2*Omega_ticks = 2 vc c_lat / R
    kapc=w_lat/0.5      # continuum kappa (cube^-1) = 2 w
    kaps=[kappa_lat(n,w_lat) for n,_ in dirs]
    S=np.zeros((len(dirs),3,3),complex); Sm=np.zeros_like(S); Sq=np.zeros((3,3),complex)
    for t in ts:
        ph=Om*t; p1=R*np.array([np.cos(ph),np.sin(ph),0.]); p2=-p1; u1=R*Om*np.array([-np.sin(ph),np.cos(ph),0.]); u2=-u1
        r1=blob(p1); r2=blob(p2); g1=grad_phi(r1); g2=grad_phi(r2)
        dd=sum(g1[a]*g2[a] for a in range(3))
        tau=np.zeros((3,3,N,N,N)); mat=np.zeros((3,3,N,N,N))
        for a in range(3):
            for b in range(3):
                tau[a,b]=(g1[a]*g2[b]+g2[a]*g1[b]-(dd if a==b else 0))/(4*pi*G)
                mat[a,b]=u1[a]*u1[b]*r1+u2[a]*u2[b]*r2
        ph_t=np.exp(1j*om2*t)
        for i,(n,w) in enumerate(dirs):
            k=kaps[i]/R*n    # wavevector in cube^-1 ; B2 units have R=1 cube side so k.x uses same numbers
            ker=np.exp(-1j*(k[0]*X+k[1]*Y+k[2]*Z))
            for a in range(3):
                for b in range(3):
                    sm=(mat[a,b]*ker).sum()*h**3; sf=(tau[a,b]*ker).sum()*h**3
                    Sm[i,a,b]+=sm*ph_t/Nt; S[i,a,b]+=(sm+sf)*ph_t/Nt
        for p in (p1,p2): Sq+=0.5*(-(om2)**2)*np.outer(p,p)*ph_t/Nt
    # weights
    fl=np.array([ (k**2/abs(dFdk(n,k))) / (kapc**2/(kapc/4)) for (n,_),k in zip(dirs,kaps)])
    wts=np.array([w for _,w in dirs])
    Pq=sum(w*(np.abs(Lam(n)(Sq))**2).sum() for n,w in dirs)       # continuum TT of (1/2)Qddot
    out=dict(N=N,L=L,sb=sb,vc=vc,w_lat=w_lat,fl_min=float(fl.min()),fl_max=float(fl.max()))
    for name,SS,cons in (('total',S,1),('matter',Sm,1)):
        H={k:0.0 for k in (2,-2,1,-1,'0nn','0tr')}; PTT=0; PTTlat=0; Psc=0; Psc_c=0; Pall=0; Pq_lat=0; Pnonvec=0
        for i,(n,w) in enumerate(dirs):
            hh=helicity(SS[i],n)
            for k in H: H[k]+=w*hh[k]
            PTT+=w*(np.abs(Lam(n)(SS[i]))**2).sum()
            PTTlat+=w*fl[i]*(np.abs(Lam(n)(SS[i]))**2).sum()
            Pall+=w*(np.abs(SS[i])**2).sum()
            trS=np.trace(SS[i]); nSn=n@SS[i]@n; D=nSn-trS      # DeWitt pairing G(v,S), v = delta + nn
            Psc+=w*1.5*abs(D)**2          # |h|^2 = a^2 |v|^2, a = G(v,S)/G(v,v), G(v,v) = -2, |v|^2 = 6
            X_=(trS-nSn)/2; Sp=SS[i]-np.eye(3)*X_      # corrected source
            Psc_c+=w*1.5*abs(n@Sp@n-np.trace(Sp))**2
        tot=sum(H.values())
        out[name]=dict(frac_m2=(H[2]+H[-2])/tot,frac_m1=(H[1]+H[-1])/tot,frac_m0=(H['0nn']+H['0tr'])/tot,
                       M_plus2=H[2]/tot,M_minus2=H[-2]/tot,TT_over_Pq=PTT/Pq,TTlat_over_Pq=PTTlat/Pq,
                       C2_all_over_Pq=Pall/Pq,C3_scalar_over_TT=Psc/PTT,C3_scalar_corrected_over_TT=Psc_c/PTT)
    out['Q_quad_frac']=None
    # same decomposition for the pure (1/2) Qddot source (k = 0)
    H={k:0.0 for k in (2,-2,1,-1,'0nn','0tr')}
    for n,w in dirs:
        hh=helicity(Sq,n)
        for k in H: H[k]+=w*hh[k]
    tot=sum(H.values()); out['quadrupole_only']=dict(frac_m2=(H[2]+H[-2])/tot,frac_m1=(H[1]+H[-1])/tot,frac_m0=(H['0nn']+H['0tr'])/tot,M2=H[2]/tot,Mm2=H[-2]/tot)
    return out
if __name__=='__main__':
    N=int(sys.argv[1]); L=float(sys.argv[2]); sb=float(sys.argv[3]); vc=float(sys.argv[4])
    o=run(N,L,sb,vc); print(json.dumps(o,indent=1))
    json.dump(o,open(os.path.join(HERE,'A1_N%d_sb%g_v%g.json'%(N,sb,vc)),'w'))
