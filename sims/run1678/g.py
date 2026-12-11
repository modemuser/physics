import numpy as np, json, math
RES={}
r2=math.sqrt(2)
guide=(206.7703,16.818)
def red(d):  # reduce delta to [0,pi/3]: symmetries delta->-delta, delta+2pi/3
    x=d%(2*math.pi/3)
    return min(x,2*math.pi/3-x)
def brannen(d,r=1/r2):
    lam=np.array([1+(r*2)*math.cos(d+2*math.pi*n/3) for n in range(3)])  # a=1, b=r e^{id}, eig = a+2 r cos(.)
    return lam
def stats(lam):
    m=np.sort(lam**2); 
    Q=(m.sum())/(np.sqrt(m).sum())**2
    ratios=(m[1]/m[0] if m[0]>1e-12 else float('inf'), m[2]/m[1])
    return m,Q,ratios
def line(tag,d):
    lam=brannen(d); m,Q,rt=stats(lam)
    pos=bool((lam>=-1e-12).all())
    dist=abs(math.log(rt[0]/guide[0]))+abs(math.log(rt[1]/guide[1])) if np.isfinite(rt[0]) else float('inf')
    return dict(tag=tag,delta=round(d,5),reduced=round(red(d),5),lam=[round(float(x),4) for x in lam],all_pos=pos,Q=round(float(Q),5),mu_over_e=round(float(rt[0]),3) if np.isfinite(rt[0]) else 'inf',tau_over_mu=round(float(rt[1]),3),logdist=round(dist,3) if np.isfinite(dist) else 'inf')
cands=[('0',0.0),('pi/12 (edge, 2pi/24)',math.pi/12),('2pi/30 (E8 Coxeter 30)',2*math.pi/30),('2/9 (guide, count)',2/9),('2/27 (rotor: flux 2/9 = one tick)',2/27),
 ('2pi/7 (A6 Coxeter)',2*math.pi/7),('4pi/7',4*math.pi/7),('6pi/7',6*math.pi/7),('2pi/9',2*math.pi/9),('2pi/8',2*math.pi/8),('2pi/12',2*math.pi/12),('2pi/4',math.pi/2),('2pi/6 (pi/3)',math.pi/3),('pi/6 (E8 delta=pi/2 equivalent)',math.pi/6),('2pi/21',2*math.pi/21),('2pi/18',2*math.pi/18)]
tab=[line(t,d) for t,d in cands]
for l in tab: print(l)
RES['brannen_table_r=1/sqrt2']=tab
# window edges
print('window |delta-2pi j/3|<=pi/12=',math.pi/12)
# scan: which delta give mu/e=206.77 exact (guide): solve
from scipy.optimize import brentq
f=lambda d: (lambda m:(m[1]/m[0]-guide[0]))(np.sort(brannen(d)**2))
d0=brentq(f,0.15,0.26); print('delta for mu/e=206.77:',d0, ' tau/mu',stats(brannen(d0))[2][1])
RES['delta_for_guide']=d0
# General: M = a e^{i phi} + c (P - P^-1): eigenvalues lam_n = a e^{i phi} + 2 i c sin(2 pi n/3); masses m=|lam|^2 (convention 1)
def gen(a,phi,c=1.0):
    lam=np.array([a*np.exp(1j*phi)+2j*c*math.sin(2*math.pi*n/3) for n in range(3)])
    return np.abs(lam)
def gl(a,phi):
    s=np.sort(gen(a,phi)); m=s**2
    Q1=m.sum()/(np.sqrt(m).sum())**2
    Q2=s.sum()/(np.sqrt(s).sum())**2
    r=(m[1]/m[0] if m[0]>1e-12 else float('inf'), m[2]/m[1])
    return dict(a_over_c=round(a,4),phi=round(phi,4),amp=[round(float(x),4) for x in s],Q_sqrtm_is_amp=round(float(Q1),4),Q_m_is_amp=round(float(Q2),4),mu_over_e=round(float(r[0]),3) if np.isfinite(r[0]) else 'inf',tau_over_mu=round(float(r[1]),3))
gt=[]
for a in [0,1,2,3,4,6,r2,math.sqrt(3),1/r2,2*r2,math.sqrt(6)]:
    for phi,nm in [(0,'0'),(math.pi/2,'pi/2')]:
        g=gl(a,phi); g['phi_name']=nm; gt.append(g); print(g)
RES['general_table']=gt
# at phi=pi/2: amplitudes a+2c sin => Brannen delta=pi/6 equiv, modulus r=c/a ; check Q=2/3 requires a/c=sqrt2
# Q=2/3 locus in (a/c, phi)
from scipy.optimize import brentq
loc=[]
for phi in np.linspace(0,math.pi,13):
    def Q1(a): 
        s=gen(a,phi); m=s**2; return m.sum()/(np.sqrt(m).sum())**2-2/3
    xs=np.linspace(0.05,8,400); vals=[Q1(x) for x in xs]
    roots=[round(brentq(Q1,xs[k],xs[k+1]),4) for k in range(len(xs)-1) if vals[k]*vals[k+1]<0]
    loc.append((round(float(phi),4),roots)); print('phi',round(float(phi),4),'a/c with Q=2/3:',roots)
RES['Q23_locus_a_over_c']=loc
json.dump(RES,open('<local-path>','w'),indent=1,default=str)
