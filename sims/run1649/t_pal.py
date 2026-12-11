import numpy as np, itertools
exec(open('run.py').read().split('# ---------- 1.')[0])
rng=np.random.default_rng(11)
for _ in range(5):
    q=rng.uniform(-1.2,1.2,3)
    U2=Uw(q,(2,1,0))@Uw(q,(0,1,2))   # tick1 xyz then tick2 zyx? (matrix product: right applied first)
    c2=(np.trace(U2)/2).real
    c=np.cos(q/2); 
    print(c2, np.cos(2*E0(q)), np.cos(2*np.arccos(np.prod(c))), 2*np.prod(c)**2-1, 'sixth: E_pal vs arccos(ccc):',Ew(U2)/2, np.arccos(np.prod(c)))
print([ (o, abs(Ew(Uw(np.array([.3,.2,.5]),o))-E0(-np.array([.3,.2,.5])))<1e-12, abs(Ew(Uw(np.array([.3,.2,.5]),o))-E0(np.array([.3,.2,.5])))<1e-12) for o in itertools.permutations(range(3))])
