import math,numpy as np
from scipy.optimize import brentq
me,dme=0.51099895069,0.00000000016; mmu,dmmu=105.6583755,0.0000023; mta,dmta=1776.86,0.12
sq=lambda d,j:(1+math.sqrt(2)*math.cos(d+2*math.pi*j/3))**2
def ratio(d): m=np.sort([sq(d,j) for j in range(3)]); return m[1]/m[0]
R=mmu/me; sR=R*math.hypot(dme/me,dmmu/mmu)
d=brentq(lambda x:ratio(x)-R,0.2,0.25); dd=(ratio(d+1e-7)-ratio(d-1e-7))/2e-7
print('R=%.6f +- %.2e (rel %.1e); dR/ddelta=%.2f; delta=%.10f +- %.1e; 2/9-delta=%.3e = %.0f sigma'%(R,sR,sR/R,dd,d,sR/dd,2/9-d,(2/9-d)/(sR/dd)))
Q=lambda t:(me+mmu+t)/(math.sqrt(me)+math.sqrt(mmu)+math.sqrt(t))**2
for t in (mta-dmta,mta,mta+dmta,1776.9675): print('tau %.4f Q-2/3 = %+.3e'%(t,Q(t)-2/3))
print('tau at Q=2/3 exactly:',brentq(lambda t:Q(t)-2/3,1700,1800))
