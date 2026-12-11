# run 1746 B(i): reproduce run 1725 D1: point sources S=sum m u_a u_b on a circular equal-mass binary: power at 2 Omega vs (1/2) Qddot. (own compact copy of the formulas)
import numpy as np
def Lam(n):
    P=np.eye(3)-np.outer(n,n)
    return lambda S: P@S@P-0.5*P*np.trace(P@S)
def sphere(nth,nph):
    x,w=np.polynomial.legendre.leggauss(nth); ph=np.arange(nph)*2*np.pi/nph
    for ct,wt in zip(x,w):
        for p in ph:
            st=np.sqrt(1-ct*ct); yield np.array([st*np.cos(p),st*np.sin(p),ct]),wt*2*np.pi/nph
def orbit(R,Om,sign):
    pf=lambda t: sign*R*np.array([np.cos(Om*t),np.sin(Om*t),0.0]); vf=lambda t: sign*R*Om*np.array([-np.sin(Om*t),np.cos(Om*t),0.0]); return pf,vf
def Smk(bodies,Om,m,n,c,Nt=64):
    ts=np.arange(Nt)*2*np.pi/Om/Nt; k=m*Om/c*n; S=np.zeros((3,3),complex)
    for t in ts:
        for ms,pf,vf in bodies:
            u=vf(t); S+=ms*np.outer(u,u)*np.exp(-1j*(k@pf(t)))*np.exp(1j*m*Om*t)
    return S/Nt
if __name__=='__main__':
    Om=1.0
    for vc in (0.05,0.1,0.2):
        R=vc; c=1.0   # R Om = v
        A=[(1.0,*orbit(R,Om,1)),(1.0,*orbit(R,Om,-1))]
        Pm=sum(w*(np.abs(Lam(n)(Smk(A,Om,2,n,c)))**2).sum() for n,w in sphere(16,16))
        ts=np.arange(64)*2*np.pi/Om/64; Sq=np.zeros((3,3),complex)
        for t in ts:
            for sg in (1,-1):
                x=orbit(R,Om,sg)[0](t); Sq+=0.5*(-(2*Om)**2)*np.outer(x,x)*np.exp(1j*2*Om*t)
        Sq/=64
        Pq=sum(w*(np.abs(Lam(n)(Sq))**2).sum() for n,w in sphere(16,16))
        print('v/c=%.2f  P(m u u)/P(1/2 Qddot)=%.4f'%(vc,Pm/Pq))
