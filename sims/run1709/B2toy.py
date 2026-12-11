# B, band-projected two-body problem (the "standard" contact condition): two quanta in one band b(k), total momentum K, contact phase e^{-ig}
# condition  z Pi(z) = 1/(1-e^{ig}),  Pi(z) = mean over relative momentum of 1/(z - e^{iE}),  E = b(k1)+b(K-k1)   (k wrapped to the BZ)
# for z = e^{i phi} outside the continuum: mean cot((E-phi)/2) = cot(g/2)  (exact real equation)
import numpy as np, sys
from scipy.optimize import brentq
def wrap(k): return (k+np.pi)%(2*np.pi)-np.pi
def band(name,k):
    c=np.prod(np.cos(k/2),axis=-1) if name=='omega_s' else np.prod(np.cos(k),axis=-1)
    return np.arccos(np.clip(c,-1,1)) if name=='omega_s' else 0.5*np.arccos(np.clip(c,-1,1))
def Egrid(name,K,N):
    g=-np.pi+2*np.pi*np.arange(N)/N                 # relative momentum grid (contains q=0 exactly, so the edge k1=k2=K/2 is on the grid)
    q=np.array(np.meshgrid(g,g,g,indexing='ij')).reshape(3,-1).T
    k1=wrap(np.asarray(K)[None,:]/2+q); k2=wrap(np.asarray(K)[None,:]/2-q)
    return band(name,k1)+band(name,k2)
def solve(E,g):
    Emin,Emax=E.min(),E.max()
    f=lambda phi: np.mean(1/np.tan((E-phi)/2))-1/np.tan(g/2)
    # gap: phi in (Emax-2pi, Emin); f increasing from -inf to +inf
    lo=Emax-2*np.pi+1e-9; hi=Emin-1e-12
    # shrink to bracket
    a=lo+1e-6; b=hi-1e-12
    if f(a)>0 or f(b)<0:
        return None,Emin,Emax
    return brentq(f,a,b,xtol=1e-14),Emin,Emax
if __name__=='__main__':
    N=int(sys.argv[1]) if len(sys.argv)>1 else 64
    for name in ('theta','omega_s'):
        for dirn,d in (('z',np.array([0,0,1.])),('111',np.ones(3)/3**.5)):
            for Kmag in (0.1,0.2,0.4,0.8):
                K=Kmag*d
                E=Egrid(name,K,N)
                ws=np.arccos(np.prod(np.cos(K/2)))
                row=[]
                for g in (0.2,0.5,np.pi/2,np.pi):
                    phi,Emin,Emax=solve(E,g)
                    row.append('g=%.2f: phi_b=%s (below edge by %s)'%(g,'%.5f'%phi if phi is not None else 'none', '%.2e'%(Emin-phi) if phi is not None else '-'))
                print('%-8s N=%d dir %s |K|=%.2f  edge E_min=%.5f  omega_s(K)=%.5f  | '%(name,N,dirn,Kmag,Emin,ws)+' | '.join(row))
