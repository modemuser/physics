# Direct check of helix radius from the actual orbit; E: delta from measured masses
import sympy as sp, math, numpy as np
from sympy import Matrix, Rational as R
exec(open('t1.py').read().split("assert P**3")[0])
assert P**3==sp.eye(8)
Nth=th+P*th+P*P*th; a=Nth/3
x=[Matrix([0]*8)]
for n in range(4): x.append(P*x[-1]+th)
cross=[x[n]-n*a for n in range(4)]   # across parts (n a removed)
print('across points:',[tuple(v.T) for v in cross])
cen=(cross[0]+cross[1]+cross[2])/3
print('radii^2 of 0,1,2 about centroid:',[ip(v-cen,v-cen) for v in cross[:3]],' point 3 = point 0:',cross[3]==cross[0])
print('centre fixed by across map:', (P*cen+(th-a)-cen).T)
# E
from scipy.optimize import brentq
me,mmu,mta=0.51099895,105.6583755,1776.86; dmta=0.12
def sq(d,j): return (1+math.sqrt(2)*math.cos(d+2*math.pi*j/3))**2
def masses(d):
    m=np.array([sq(d,j) for j in range(3)]); return np.sort(m)
for d in (2/9,):
    m=masses(d); print('delta=2/9 sorted masses ratios',m[1]/m[0],m[2]/m[1],m[2]/m[0])
# scan delta in (0,2pi/3) for the ordering e<mu<tau
f1=lambda d:(lambda m:m[1]/m[0]-mmu/me)(masses(d))
f2=lambda d:(lambda m:m[2]/m[1]-mta/mmu)(masses(d))
f3=lambda d:(lambda m:m[2]/m[0]-mta/me)(masses(d))
ds=np.linspace(0.15,0.30,3001)
for nm,f in (('mu/e',f1),('tau/mu',f2),('tau/e',f3)):
    v=[f(d) for d in ds]; root=[brentq(f,ds[i],ds[i+1]) for i in range(len(ds)-1) if v[i]*v[i+1]<0]
    print(nm,'delta =',root)
# uncertainty: tau/mu from tau mass +-
d_mu=brentq(f1,0.2,0.25); print('delta(mu/e) = %.9f; 2/9 = %.9f; diff %.3e'%(d_mu,2/9,d_mu-2/9))
for nm,mt in (('tau-0.12',mta-dmta),('tau',mta),('tau+0.12',mta+dmta)):
    g=lambda d:(lambda m:m[2]/m[1]-mt/mmu)(masses(d)); h=lambda d:(lambda m:m[2]/m[0]-mt/me)(masses(d))
    print(nm,'delta from tau/mu: %.7f   from tau/e: %.7f'%(brentq(g,0.2,0.25),brentq(h,0.2,0.25)))
# predicted tau from e,mu at delta(mu/e) and at 2/9
for d in (d_mu,2/9):
    m=masses(d); print('delta %.9f: tau/mu pred %.5f -> m_tau = %.4f MeV (using m_mu)'%(d,m[2]/m[1],m[2]/m[1]*mmu))
# measured Koide Q
Q=(me+mmu+mta)/(math.sqrt(me)+math.sqrt(mmu)+math.sqrt(mta))**2; print('Q=',Q)
# sqrt-mass parametrisation with free M: fit delta from sqrt ratios; and general fit of M and delta from e,mu,tau (3 numbers, 2 params + Q fixed by 2/3)
