from lib1659 import *
def e(k,b): return theta(k) if b=='t' else oms(k)
out={}
for name,d in (('axis',(0,0,1)),('110',(1,1,0)),('111',(1,1,1)),('123',(1,2,3))):
    d=np.array(d,float); d/=np.linalg.norm(d)
    for Kn in (0.4,1.6):
        K=Kn*d; row=[]
        for lam in (0.0,0.05,0.25,0.5,0.75,0.95):
            row.append((lam,)+tuple(round(float(e(lam*K,a)+e((1-lam)*K,b)),8) for a,b in (('t','t'),('t','w'),('w','w'))))
        print(name,Kn,'theta(K)=%.8f oms(K)=%.8f |K|/2=%.8f'%(theta(K),oms(K),Kn/2)); 
        for r in row: print('  lam=%.2f  tt=%.8f tw=%.8f ww=%.8f'%r)
# transverse
print('transverse p (K=0.8 along z):')
K=np.array([0,0,0.8])
for pp in (0,0.05,0.1,0.2,0.4):
    for ax in (0,):
        p=np.array([pp,0,0]); k1=K/2+p;k2=K/2-p
        print(' p=%.2f  E_tt=%.8f   |K|/2=0.4  excess=%.3e  predicted 2*sqrt(K^2/4+p^2)/2 -|K|/2=%.3e'%(pp,theta(k1)+theta(k2),theta(k1)+theta(k2)-0.4,np.sqrt(0.16+pp**2)-0.4))
# Hessian at equal share for K general: numerical
import scipy.optimize as so
rng=np.random.default_rng(2)
def Ept(K,p,ab='tt'): 
    k1=K/2+p;k2=K/2-p; return e(k1,ab[0])+e(k2,ab[1])
for name,d in (('axis',(0,0,1)),('110',(1,1,0)),('111',(1,1,1)),('123',(1,2,3))):
    d=np.array(d,float); d/=np.linalg.norm(d); K=0.8*d
    h=1e-3; H=np.zeros((3,3))
    for i in range(3):
        for j in range(3):
            ei=np.eye(3)[i]*h; ej=np.eye(3)[j]*h
            H[i,j]=(Ept(K,ei+ej)-Ept(K,ei-ej)-Ept(K,-ei+ej)+Ept(K,-ei-ej))/(4*h*h)
    w,v=np.linalg.eigh(H); par=d@H@d
    g=np.array([(Ept(K,np.eye(3)[i]*h)-Ept(K,-np.eye(3)[i]*h))/(2*h) for i in range(3)])
    print(name,'grad_p E_tt at equal share',np.abs(g).max(),'Hessian eigs',w,'along K-hat:',par)
# global check: E_pair >= theta(K) ? and >= |K|c? random
bad=0;mn=9;mnc=9
for _ in range(20000):
    k1=rng.uniform(-1.5,1.5,3);k2=rng.uniform(-1.5,1.5,3);K=k1+k2
    for a in 'tw':
        for b in 'tw':
            E=e(k1,a)+e(k2,b)
            mn=min(mn,E-theta(K)); 
print('min over random of E_pair - theta(K) (all four band combos):',mn)
mnc=min(min(e(k1,a)+e(k2,b)-theta(k1+k2) for a in 'tw' for b in 'tw') for k1,k2 in [(rng.uniform(-3,3,3),rng.uniform(-3,3,3)) for _ in range(20000)])
print('large-k:',mnc)
# omega_s(k)=2 theta(k/2)
k=rng.uniform(-2,2,3); print('oms(k)-2theta(k/2)=',oms(k)-2*theta(k/2))
