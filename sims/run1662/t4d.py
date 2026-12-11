import sys; sys.path.insert(0,'<local-path>')
from t4 import *
import json
R_={}
def cont_R(om,phi0,m):
    E=om; Ep=om-phi0
    p=np.sqrt(E*E-m*m); 
    if Ep*Ep<m*m: return 1.0
    pp=np.sign(Ep)*np.sqrt(Ep*Ep-m*m)
    r=(pp/(Ep+m))*((E+m)/p)
    return float(((1-r)/(1+r))**2)
cmp=[]
for (m,phi0,om) in ((0.05,0.1,0.2),(0.05,0.1,0.3),(0.05,0.1,0.12),(0.2,0.5,0.75),(0.2,0.5,0.9),(0.2,0.5,0.25),(0.2,0.5,0.7223),(0.5,1.2,1.9),(0.1,0.6,0.8),(0.05,0.2,0.08),(0.05,0.2,0.1)):
    r=scatter(om,phi0,m); cmp.append((m,phi0,om,round(r['R'],6),round(cont_R(om,phi0,m),6)))
R_['lattice R vs continuum Dirac step (m,phi0,omega, lattice R, continuum R)']=cmp
print(cmp)
# packet run
def packet_run(m,phi0,om0,sig=120,N=7000,n0=None,T=None,ncut=None):
    Gp,Gm=Gmats(m)
    kap0=np.arccos(np.cos(om0)/np.cos(m))        # right mover, Dirac branch
    sk=1/(2*sig); dk=sk/5; kk=kap0+dk*np.arange(-int(5*sk/dk),int(5*sk/dk)+1)
    ncut=N//2 if ncut is None else ncut
    n=np.arange(N); x0=ncut-8*sig if n0 is None else n0
    psi=np.zeros((N,16),complex)
    rng=np.random.default_rng(1); r=rng.normal(size=16)+1j*rng.normal(size=16)
    for k_ in kk:
        U=Ufree(2*k_,m); T_,Z=sl.schur(U,output='complex'); lam=np.diag(T_)
        om=np.arccos(np.cos(m)*np.cos(k_)); sel=abs(lam-np.exp(-1j*om))<1e-6
        P=Z[:,sel]; v=P@(P.conj().T@r)                # projector of random vector on the 4-fold band
        w=np.exp(-(k_-kap0)**2/(4*sk**2))
        psi+=w*np.exp(1j*k_*(n[:,None]-x0))*v[None,:]
    psi/=np.sqrt(np.sum(abs(psi)**2))
    ph=np.where(n>=ncut,np.exp(-1j*phi0),1.0)[:,None]
    vg=np.sin(kap0)*np.cos(m)/np.sin(om0)
    T=int((ncut-x0)/vg*2.3) if T is None else T
    for t in range(T):
        psi=Gp@np.roll(psi,1,axis=0).T if False else (np.roll(psi,1,axis=0)@Gp.T+np.roll(psi,-1,axis=0)@Gm.T)
        psi*=ph
    dens=np.sum(abs(psi)**2,axis=1)
    Rp=dens[:ncut].sum(); Tp=dens[ncut:].sum()
    # mean omega spread
    return float(Rp),float(Tp),float(vg)
pk=[]
for (m,phi0,om0) in ((0.2,0.5,0.9),(0.2,0.5,0.7223),(0.2,0.5,0.45),(0.2,0.5,0.25),(0.1,0.6,0.8),(0.5,1.2,1.9)):
    Rp,Tp,vg=packet_run(m,phi0,om0)
    rl=scatter(om0,phi0,m)['R']
    pk.append((m,phi0,om0,round(Rp,4),round(Tp,4),round(rl,4)))
    print('packet',pk[-1],flush=True)
R_['packet run (m,phi0,omega0, R packet, T packet, R wave matching)']=pk
json.dump(R_,open('results_t4_packet.json','w'),indent=1)
