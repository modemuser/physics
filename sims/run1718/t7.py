from lib18 import *
import sympy as sp
# (C1) the walk's own family step: M = 1+(P+P^-1)/sqrt2 on the 8-dim space, axis k=(q,q,q)
print('C1: M=1+(P+P^-1)/sqrt2 with P the walk family step, xyz d1')
for q in (0.0,0.1,0.3,0.8):
    k=np.array([q]*3); P,_=Pstep(k,(0,1,2),1,1); T=TII(k,(0,1,2),1)
    M=np.eye(8)+(P+np.linalg.inv(P))/np.sqrt(2)
    ev=np.sort(np.linalg.eigvalsh((M+M.T)/2)) if abs(M-M.T).max()<1e-12 else np.sort(np.linalg.eigvals(M).real)
    w=abs(np.angle(np.linalg.eigvals(T))).max()
    distinct=sorted(set(np.round(ev,6)))
    print(' q',q,'w',round(w,5),'M eigenvalues (distinct)',distinct,' formula 1+sqrt2cos(w/3), 1+sqrt2cos((2pi+w)/3):',round(1+2**.5*np.cos(w/3),6),round(1+2**.5*np.cos((2*np.pi+w)/3),6),' 3rd branch 1+sqrt2cos((2pi-w)/3):',round(1+2**.5*np.cos((2*np.pi-w)/3),6))
    # orbit span
    rng=np.random.default_rng(1); 
    ewT,vT=np.linalg.eig(T)
    # state in band with T phase -w
    idx=[i for i in range(8) if abs(np.angle(ewT[i])+w)<1e-6]
    psi=vT[:,idx]@rng.normal(size=len(idx))
    orb=np.array([psi,P@psi,P@P@psi]).T
    print('   dim span{psi,P psi,P^2 psi} for psi in a band eigenspace of T:',np.linalg.matrix_rank(orb,tol=1e-8))
# (C2) abstract twisted 3-cycle: P e_j = e_{j+1}, P e_2 = e^{i nu} e_0 : M = 1+(P+P^-1)/sqrt2
def Mtw(nu):
    P=np.zeros((3,3),complex); P[1,0]=1;P[2,1]=1;P[0,2]=np.exp(1j*nu); return np.eye(3)+(P+P.conj().T)/np.sqrt(2)
def ratios(delta):
    lam=np.array([1+np.sqrt(2)*np.cos(delta+2*np.pi*j/3) for j in range(3)]); m=np.sort(lam**2)
    return m, m[2]/m[1], m[1]/m[0], m[2]/m[0]
nu=2/3
ev=np.sort(np.linalg.eigvalsh(Mtw(nu))); print('C2: twisted cycle nu=2/3: eigenvalues',ev,' vs formula',np.sort([1+np.sqrt(2)*np.cos(nu/3+2*np.pi*j/3) for j in range(3)]))
guide=dict(tau_mu=16.817,mu_e=206.768,tau_e=3477.2)
print('Koide-fit delta 0.222222047 (guide):',ratios(0.222222047)[1:])
for lab,dl in (('delta=2/9',2/9),('delta=nu/3 nu=2/3',2/9),('BOT-126 per tick 2/9 -> nu=2/9, delta=2/27',2/27),('octant pi/2 -> delta=pi/6',np.pi/6),('delta=0',0.0)):
    r=ratios(dl); print(lab,'masses ~',np.round(r[0],8),'tau/mu %.4f mu/e %.4f tau/e %.2f'%r[1:], ' Koide Q',(r[0].sum()/(np.sqrt(r[0]).sum())**2))
r=ratios(2/9); print('deviation of delta=2/9 from guide: tau/mu %.3e  mu/e %.3e tau/e %.3e (relative)'%(r[1]/guide['tau_mu']-1, r[2]/guide['mu_e']-1, r[3]/guide['tau_e']-1))
# sensitivity
print('sensitivity d ln ratio / d nu at nu=2/3 (delta=nu/3):')
h=1e-6
for nm,ix in (('tau/mu',1),('mu/e',2),('tau/e',3)):
    f=lambda n: np.log(ratios(n/3)[ix]); print('  ',nm,(f(2/3+h)-f(2/3-h))/(2*h))
print('table nu, tau/mu, mu/e:')
for nu_ in (0.6,0.65,0.66,2/3-1e-4,2/3,2/3+1e-4,0.67,0.68,0.7,0.75):
    r=ratios(nu_/3); print('  nu=%.6f  tau/mu %.4f  mu/e %.3f'%(nu_,r[1],r[2]))
# nu that reproduces guide mu/e and tau/mu exactly
from scipy.optimize import brentq
print('nu fixing mu/e=206.768:',brentq(lambda n: ratios(n/3)[2]-206.768,0.6,0.7),'  nu fixing tau/mu=16.817:',brentq(lambda n: ratios(n/3)[1]-16.817,0.6,0.7))
