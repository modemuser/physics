import os; os.chdir('<local-path>')
import os; os.environ.setdefault('OMP_NUM_THREADS','2')
import sys; sys.path.insert(0,'<local-path>')
from lib84 import *
import json
out={}
for m in (0.25,0.6):
    N=32
    U=build_U(N,np.full(N,m)).toarray()
    w,V=np.linalg.eig(U)
    # unitary: orthonormalise degenerate subspaces via Schur
    T,Z=sl.schur(U,output='complex'); w=np.diag(T); eps=-np.angle(w)
    sea=Z[:,eps<0]; D=sea@sea.conj().T
    Dp=Z[:,eps>0]@Z[:,eps>0].conj().T
    G=np.diag(np.tile((-1.0)**np.arange(N),16))
    r={}
    r['dim']=16*N; r['n_eps_neg']=int((eps<0).sum()); r['n_eps_pos']=int((eps>0).sum())
    r['min_abs_eps']=float(abs(eps).min()); r['m']=m
    r['bands']=sorted(set(np.round(np.abs(eps),3)))[:3]
    r['max_|eps|']=float(abs(eps).max()); r['pi-m']=float(np.pi-m)
    r['sea_stationary']=float(abs(U@D@U.conj().T-D).max())
    n=np.real(np.diag(D)).reshape(16,N).sum(0)
    r['charge_density_minus8_max']=float(abs(n-8).max())
    r['Gamma_U_Gamma+U']=float(abs(G@U@G+U).max())
    r['Gamma D Gamma - (1-D)']=float(abs(G@D@G-(np.eye(16*N)-D)).max())
    r['E_sea(eps<0 filled)']=float(eps[eps<0].sum()); r['E(eps>0 filled)']=float(eps[eps>0].sum())
    # second cut: bands as phases in (0,2pi): filling the lower half of the 2pi-branch cut at 0 = eps in (0,pi)?  energies in branch (0,2pi) of -angle... 
    e2=np.mod(eps,2*np.pi)   # branch (0,2pi)
    r['E_fill_eps>0_in_branch(0,2pi)']=float(e2[eps>0].sum()); r['E_fill_eps<0_in_branch(0,2pi)']=float(e2[eps<0].sum())
    # excitation costs from the sea: lowest particle (eps>0 empty): min eps ; lowest hole
    r['lowest_particle']=float(eps[eps>0].min()); r['lowest_hole_cost']=float(-eps[eps<0].max())
    # one-extra-walker energy (body at rest above sea)
    # random fillings with same number: energy relative to sea
    rng=np.random.default_rng(1); rel=[]
    for _ in range(2000):
        F=np.zeros(16*N,bool); idx=rng.choice(16*N,8*N,replace=False); F[idx]=True
        rel.append(eps[F].sum()-eps[eps<0].sum())
    r['min_random_filling_minus_sea']=float(min(rel))
    # band content of eps<0 per site : eigenphase multiset at one q
    q=2*np.pi*5/N
    ek=np.sort(-np.angle(np.linalg.eigvals(U0k(q,m)))); r['eps_at_q']=[float(round(x,4)) for x in ek]
    r['omega_q']=float(np.arccos(np.cos(m)*np.cos(q)))
    out[str(m)]=r
json.dump(out,open('results_t1.json','w'),indent=1,default=str)
print(json.dumps(out,indent=1,default=str))
