import numpy as np, json, itertools, math
from e8lib import *
S=simple_roots(); C=S@S.T
out={}
# PF vector
w,v=np.linalg.eigh(C); pf=np.abs(v[:,0]); pf=pf/pf.min()
# Bourbaki labels: sorted ratios
ratios=np.sort(pf)
pub=[1,2*math.cos(math.pi/5),2*math.cos(math.pi/30),4*math.cos(math.pi/5)*math.cos(7*math.pi/30),
 4*math.cos(math.pi/5)*math.cos(2*math.pi/15),4*math.cos(math.pi/5)*math.cos(math.pi/30),
 8*math.cos(math.pi/5)**2*math.cos(7*math.pi/30),8*math.cos(math.pi/5)**2*math.cos(2*math.pi/15)]
out['PF']=list(ratios); out['pub']=pub; out['maxdiff']=float(np.max(np.abs(ratios-pub)))
# Coxeter element: product of simple reflections
def refl(s): return np.eye(8)-np.outer(s,s)
T=np.eye(8)
for s in S: T=refl(s)@T
ev=np.linalg.eigvals(T); ph=np.sort((np.angle(ev)/(2*np.pi)*30)%30)
out['coxeter_exponents']=[round(float(x),6) for x in ph]
R=roots()
# orbits
idx={tuple(np.round(r*2).astype(int)):i for i,r in enumerate(R)}
seen=set(); orbs=[]
for i in range(240):
    if i in seen: continue
    o=[];j=i
    while j not in o:
        o.append(j); j=idx[tuple(np.round((T@R[j])*2).astype(int))]
    seen|=set(o); orbs.append(len(o))
out['coxeter_orbit_sizes']=orbs
# M^2 with marks
marks=[2,3,4,6,5,4,3,2]
theta=-(sum(m*s for m,s in zip(marks,S)))   # alpha_0 = -theta, delta = sum n_i alpha_i with n0=1
alpha0=-np.array([ sum(m*S[i] for i,m in enumerate(marks))[k] for k in range(8)])
# highest root theta = sum marks*alpha; alpha_0=-theta
M2=sum(m*np.outer(s,s) for m,s in zip(marks,S))+1*np.outer(alpha0,alpha0)
lam=np.sort(np.linalg.eigvalsh(M2))
mm=np.sqrt(lam); out['M2_sqrt_ratios']=list(mm/mm[0]); out['M2_vs_PF']=float(np.max(np.abs(mm/mm[0]-ratios)))
out['M2_trace']=float(np.trace(M2)); out['M2_det']=float(np.linalg.det(M2))
# H-043 measured list vs PF (published values unchecked / from note)
meas=[1.63,2.00,2.50,2.94,3.19]
out['meas_vs_pf_pct']=[float((m-p)/p*100) for m,p in zip(meas,ratios[1:6])]
# join to the walk: mu = arccos Theta(xi) on quotient classes; any ratio matching PF ratios?
# compute Theta values for N=2,3,4 from run1661's tables
Th={2:[1,1/15,-1/15],3:[1,23/80,1/40,-1/80,-1/20],4:[1,31/60,7/30,1/12,1/15,0,-1/60,-1/30,-1/20,-1/15]}
mus=sorted({round(math.acos(t),12) for N in Th for t in Th[N]})
pos=[m for m in mus if m>1e-9]
pfr=list(ratios[1:])
hits=[]
for a in pos:
    for b in pos:
        if a<b:
            r=b/a
            for k,p in enumerate(pfr):
                if abs(r-p)/p<1e-3: hits.append((a,b,r,k+2,float(p)))
out['n_mu_values']=len(pos); out['n_ratio_pairs']=len(pos)*(len(pos)-1)//2
out['hits_1e-3']=hits
# chance level: number of ratios in [1,5] ; density
rs=sorted([b/a for a in pos for b in pos if a<b and b/a<5.0])
out['n_ratios_in_1_5']=len(rs)
# expected chance hits at 1e-3 rel tolerance: ratios * 7 targets * 2e-3*p/(4)
out['expected_chance_hits']=len(rs)*sum(2e-3*p/4 for p in pfr)
json.dump(out,open('results_a.json','w'),indent=1,default=float)
for k,vv in out.items(): print(k,vv)
