# run 1746 B(ii): conserved source on a grid: matter u_a u_b of two smoothed bodies + the Newtonian field's cross stress tau_ij = (1/4 pi G)(d_i phi1 d_j phi2 + d_i phi2 d_j phi1 - delta_ij dphi1.dphi2).
# Sign/convention: d_t(rho u_i) + d_j(rho u_i u_j + tau_ij) = 0 with tau_ij = (1/4piG)(d_i phi d_j phi - 1/2 delta (dphi)^2) (self terms of each body dropped: constant in time).
import numpy as np, sys, json, os
from math import erf, sqrt, pi, exp
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from B1 import Lam, sphere
HERE=os.path.dirname(os.path.abspath(__file__))
def run(N,L,sb,vc,nth=8,nph=8,Nt=8):
    G=1.0; m=1.0; R=1.0; s=2*R
    # force between two Gaussian blobs of std sb each: F = G m^2/s^2 [erf(s/(2 sb)) - s/(sb sqrt(pi)) exp(-s^2/(4 sb^2))]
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
    dirs=list(sphere(nth,nph)); 
    Sm=np.zeros((len(dirs),3,3),complex); Sf=np.zeros_like(Sm); Sq=np.zeros((3,3),complex)
    S0m=np.zeros((3,3),complex); S0f=np.zeros((3,3),complex)
    om2=2*Om
    for t in ts:
        ph=Om*t; p1=R*np.array([np.cos(ph),np.sin(ph),0.]); p2=-p1; u1=R*Om*np.array([-np.sin(ph),np.cos(ph),0.]); u2=-u1
        r1=blob(p1); r2=blob(p2)
        g1=grad_phi(r1); g2=grad_phi(r2)
        dd=sum(g1[a]*g2[a] for a in range(3))
        tau=np.zeros((3,3,N,N,N))
        for a in range(3):
            for b in range(3):
                tau[a,b]=(g1[a]*g2[b]+g2[a]*g1[b]-(dd if a==b else 0))/(4*pi*G)
        mat=np.zeros((3,3,N,N,N))
        for a in range(3):
            for b in range(3):
                mat[a,b]=u1[a]*u1[b]*r1+u2[a]*u2[b]*r2
        ph_t=np.exp(1j*om2*t)
        S0m+=np.array([[mat[a,b].sum()*h**3 for b in range(3)] for a in range(3)])*ph_t/Nt
        S0f+=np.array([[tau[a,b].sum()*h**3 for b in range(3)] for a in range(3)])*ph_t/Nt
        for i,(n,w) in enumerate(dirs):
            k=om2/c*n; ker=np.exp(-1j*(k[0]*X+k[1]*Y+k[2]*Z))
            Sm[i]+=np.array([[ (mat[a,b]*ker).sum()*h**3 for b in range(3)] for a in range(3)])*ph_t/Nt
            Sf[i]+=np.array([[ (tau[a,b]*ker).sum()*h**3 for b in range(3)] for a in range(3)])*ph_t/Nt
        for p in (p1,p2): Sq+=0.5*(-(om2)**2)*np.outer(p,p)*ph_t/Nt
    def pw(S): return sum(w*(np.abs(Lam(n)(S[i]))**2).sum() for i,(n,w) in enumerate(dirs))
    Pq=sum(w*(np.abs(Lam(n)(Sq))**2).sum() for n,w in dirs)
    tot=Sm+Sf
    out=dict(N=N,L=L,sb=sb,vc=vc,Om=Om,F=F,matter=pw(Sm)/Pq,field=pw(Sf)/Pq,total=pw(tot)/Pq,
             k0_matter=float(np.linalg.norm(S0m)/np.linalg.norm(Sq)),k0_total=float(np.linalg.norm(S0m+S0f)/np.linalg.norm(Sq)),
             k0_ratio_total_over_quad=[complex(x) for x in (S0m+S0f).reshape(9)[[0,1,4]]/Sq.reshape(9)[[0,1,4]]],
             k0_ratio_matter_over_quad=[complex(x) for x in (S0m).reshape(9)[[0,1,4]]/Sq.reshape(9)[[0,1,4]]])
    # pattern at theta=0,30,60,90 (phi averaged) for total vs quadrupole pattern: ratio of |Lam S|^2 normalised at 90
    return out
if __name__=='__main__':
    N=int(sys.argv[1]); L=float(sys.argv[2]); sb=float(sys.argv[3]); vc=float(sys.argv[4])
    o=run(N,L,sb,vc); print(json.dumps(o,default=lambda z:[z.real,z.imag] if isinstance(z,complex) else str(z)))
    json.dump(o,open(os.path.join(HERE,'B2_N%d_L%g_sb%g_v%g.json'%(N,L,sb,vc)),'w'),default=lambda z:[z.real,z.imag])
