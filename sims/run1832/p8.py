from ringlib import *
import json
R={}
rng=np.random.default_rng(5)
# (c)/(d) ring-momentum backgrounds in reading A, Higgs only: sum rule persists
res=[]
for k in range(5):
    x,y=rng.normal(size=2)+1j*rng.normal(size=2)
    # h~_{d,e} = f(e-d) * zeta^{k d}-type phase (tick eigenvector, ring momentum k) -> antisymmetric array: use h_{de}=F(e-d)*zeta^{k(d+e)/2 ...}; use symmetric phase w^(k(d+e))
    z=np.exp(2j*np.pi/5); Fm={1:x,2:y,3:-y,4:-x}
    H=np.array([[0 if a==b else Fm[(b-a)%5]*z**(k*(a+b)) for b in range(5)] for a in range(5)])
    s=sv(hodge_or(H)); H2=sum(abs(H[a,b])**2 for a in range(5) for b in range(a+1,5))
    res.append(dict(k=k,spec=[float(v) for v in s],s0sq=float(s[0]**2),sum_abs_h2=float(H2),s1sq_plus_s2sq=float(s[1]**2+s[3]**2),pairs_equal=bool(abs(s[1]-s[2])<1e-9 and abs(s[3]-s[4])<1e-9)))
R['A_ring_momentum_backgrounds_higgs_only']=res
print(res[0])
# generic Hodge dual: random 10 complex amplitudes, spectrum vs Pfaffian formulas
vals=[]
for t in range(5):
    H=np.zeros((5,5),dtype=complex)
    for a in range(5):
        for b in range(a+1,5): H[a,b]=rng.normal()+1j*rng.normal(); H[b,a]=-H[a,b]
    pf=[ (lambda idx: H[idx[0],idx[1]]*H[idx[2],idx[3]]-H[idx[0],idx[2]]*H[idx[1],idx[3]]+H[idx[0],idx[3]]*H[idx[1],idx[2]])([k for k in range(5) if k!=i]) for i in range(5)]
    s=sv(hodge_or(H)); su=sv(H)
    s2=sum(abs(H[a,b])**2 for a in range(5) for b in range(a+1,5)); P=sum(abs(p)**2 for p in pf)
    r1=(s2+np.sqrt(s2**2-4*P))/2; r2=(s2-np.sqrt(s2**2-4*P))/2
    vals.append(dict(lepton=[float(v) for v in s],up=[float(v) for v in su],s1sq_formula=float(r1),s2sq_formula=float(r2),pred=[float(np.sqrt(s2)),float(np.sqrt(r1)),float(np.sqrt(r1)),float(np.sqrt(r2)),float(np.sqrt(r2))],max_dev=float(np.max(np.abs(np.array(s)-np.array([np.sqrt(s2),np.sqrt(r1),np.sqrt(r1),np.sqrt(r2),np.sqrt(r2)]))))))
R['A_pfaffian_formula_random']=vals
print([v['max_dev'] for v in vals])
# (b) D part: generic -> five distinct, rank 5 ; sign classes; Higgs+D with random entries
H=Hcirc(0.7,-0.3); M=hodge_or(H)+Dpart({1:0.2,2:0.5,3:-0.4,4:0.1})
R['A_with_D_part_spectrum_example']=[float(v) for v in sv(M)]
# uniform d, all d_j=d, with x,y fixed: spectrum vs d
R['A_uniform_D_scan']={str(d):[float(v) for v in sv(hodge_or(Hcirc(1.0,0.0))+Dpart({j:d for j in range(1,5)}))] for d in (0,0.1,0.5,1.0)}
print(R['A_uniform_D_scan'])
# up-type in A: skew circulant + diagonal d_u: (|d_u|, sqrt(d_u^2+a^2) x2, sqrt(d_u^2+b^2) x2)
Hc=Hcirc(0.7,-0.3).real
for du in (0.0,0.5):
    R['A_up_skew_plus_diag_du=%g'%du]=[float(v) for v in sv(Hc+du*np.eye(5))]
print(R['A_up_skew_plus_diag_du=0.5'], 'higgs-only up', sv(Hc))
json.dump(R,open('p8.json','w'),indent=1)
