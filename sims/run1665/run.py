import numpy as np, itertools, json
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix
R={}
# ---- T1
roots=[]
for i,j in itertools.combinations(range(8),2):
    for si in (1,-1):
        for sj in (1,-1):
            v=[0]*8; v[i]=2*si; v[j]=2*sj; roots.append(tuple(v))   # scaled by 2
for s in itertools.product((1,-1),repeat=8):
    if s.count(-1)%2==0: roots.append(tuple(s))
roots=np.array(roots); assert len(roots)==240
R['roots']=240
G=roots@roots.T  # norm 8
assert set(np.diag(G))=={8}
lines=[];seen=set()
for k,r in enumerate(roots):
    if tuple(-r) in seen: continue
    seen.add(tuple(r)); lines.append(k)
L=roots[lines]; n=len(L); R['lines']=n
O=(L@L.T==0); R['orth_degree']=sorted(set(O.sum(1).tolist()))
# frames = 8-cliques in orthogonality graph
frames=[]
def ext(cl,cand):
    if len(cl)==8: frames.append(tuple(cl)); return
    for c in cand:
        if c>cl[-1] if cl else True:
            ext(cl+[c],[d for d in cand if d>c and O[c,d]])
ext([],list(range(n)))
R['frames']=len(frames)
cnt=np.zeros(n,int)
for f in frames:
    for l in f: cnt[l]+=1
R['frames_per_line']=sorted(set(cnt.tolist()))
# 8-sets mutually orthogonal in 8D are automatically bases
A=np.zeros((n,len(frames)),int)
for j,f in enumerate(frames):
    for l in f: A[l,j]=1
# GF(2) nullspace with odd weight: exists? solve A x=0 mod 2, 1.x=1
def gf2_solve(M,b):
    M=np.concatenate([M%2,b.reshape(-1,1)],1).astype(np.uint8); r=0; piv=[]
    rows,cols=M.shape
    for c in range(cols-1):
        p=None
        for i in range(r,rows):
            if M[i,c]: p=i;break
        if p is None: continue
        M[[r,p]]=M[[p,r]]
        for i in range(rows):
            if i!=r and M[i,c]: M[i]^=M[r]
        piv.append(c); r+=1
    return not any(M[i,-1] for i in range(r,rows))
Aodd=np.concatenate([A,np.ones((1,A.shape[1]),int)],0)
b=np.zeros(n+1,int); b[-1]=1
R['parity_proof_exists_GF2']=bool(gf2_solve(Aodd,b))
# ILP: min sum x ; A x = 2y ; sum x = 2z+1
N=len(frames)
nv=N+n+1
Aeq=np.zeros((n+1,nv)); Aeq[:n,:N]=A; Aeq[:n,N:N+n]=-2*np.eye(n)
Aeq[n,:N]=1; Aeq[n,N+n]=-2
beq=np.zeros(n+1); beq[n]=1
c=np.zeros(nv); c[:N]=1
ub=np.concatenate([np.ones(N),np.full(n+1,N)])
res=milp(c,constraints=LinearConstraint(csr_matrix(Aeq),beq,beq),integrality=np.ones(nv),bounds=Bounds(np.zeros(nv),ub),options={'time_limit':600,'disp':False})
R['ilp_status']=res.message; R['ilp_success']=bool(res.success)
if res.x is not None:
    x=np.round(res.x[:N]).astype(int); sel=[frames[j] for j in range(N) if x[j]]
    R['smallest_found_bases']=len(sel)
    rays=sorted({l for f in sel for l in f}); R['rays_in_it']=len(rays)
    cc={}
    for f in sel:
        for l in f: cc[l]=cc.get(l,0)+1
    R['ray_multiplicities']=sorted(set(cc.values()))
    R['all_even']=all(v%2==0 for v in cc.values())
    R['ilp_dual_bound']=getattr(res,'mip_dual_bound',None)
# Weyl orbit: transitive on lines? check via 2-orbits: frames' line-incidence uniform; count orthogonal degree
# ---- T2
m=0.3
ths=np.linspace(0,np.pi,2001)
H=np.diag([-m,m]); psi=np.array([1,1])/np.sqrt(2)
E=(psi@(H+m*np.eye(2))@psi); dE=np.sqrt(psi@H@H@psi-(psi@H@psi)**2)
t=np.pi/(2*m); U=np.diag(np.exp(-1j*np.array([-m,m])*t))
R['T2']={'E_above_ground':float(E),'DeltaE':float(dE),'overlap_at_pi_over_2m':float(abs(psi@U@psi)),'bound_time':np.pi/(2*E)}
# P(R,n)=sin^2(n m): equal-superposition-of-levels not L; L=(|a>+|b>)/sqrt2 in the eigenbasis of X. check
R['T2']['first_orth_time_over_bound']=t/(np.pi/(2*E))
# max rate discrete: m=pi/2
R['T2']['m_pi_2']={'n_orth':np.pi/(2*np.pi/2),'bound':np.pi/(2*np.pi/2)}
# ---- T3
me,mmu,mtau=0.51099895,105.6583755,1776.93
sig_tau=0.09
Q=lambda a,b,c:(a+b+c)/(np.sqrt(a)+np.sqrt(b)+np.sqrt(c))**2
R['T3']={'Q_PDG':Q(me,mmu,mtau)}
def sq(d,mu,k): return mu*(1+np.sqrt(2)*np.cos(d+2*np.pi*k/3))
def fit(me,mmu,mtau):
    from scipy.optimize import brentq
    s=np.sqrt([me,mmu,mtau]); mu=s.sum()/3
    # cos terms
    d=np.arctan2(-sum(s[k]*np.sin(2*np.pi*k/3) for k in range(3)), sum(s[k]*np.cos(2*np.pi*k/3) for k in range(3)))
    return d,mu
# which index n gives which particle: try all assignments, pick consistent with delta ~0.222
for perm in [(0,1,2)]:
    pass
d,mu=fit(me,mmu,mtau)
# the electron is the lightest: sqrt m_k smallest at cos(d+2pi k/3) most negative
best=None
for perm in itertools.permutations(range(3)):
    s=np.zeros(3)
    s[list(perm)]=np.sqrt([me,mmu,mtau])
    d_=np.arctan2(-sum(s[k]*np.sin(2*np.pi*k/3) for k in range(3)), sum(s[k]*np.cos(2*np.pi*k/3) for k in range(3)))
    if best is None or abs(d_-2/9)<abs(best[0]-2/9): best=(d_,perm)
R['T3']['delta_fit_nearest_2_9']=best[0]; R['T3']['assignment_(e,mu,tau)->k']=best[1]
perm=best[1]
def delta_from(mt):
    s=np.zeros(3); s[list(perm)]=np.sqrt([me,mmu,mt])
    return np.arctan2(-sum(s[k]*np.sin(2*np.pi*k/3) for k in range(3)), sum(s[k]*np.cos(2*np.pi*k/3) for k in range(3)))
dd=delta_from(mtau)
R['T3']['delta_at_mtau_1776.93']=dd
R['T3']['delta_range_for_tau_pm_0.09']=[delta_from(mtau-sig_tau),delta_from(mtau+sig_tau)]
R['T3']['ddelta_dmtau_per_MeV']=(delta_from(mtau+.01)-delta_from(mtau-.01))/.02
R['T3']['delta_at_note_mtau_1776.86_pm_0.21']=[delta_from(1776.86),delta_from(1776.86-.21),delta_from(1776.86+.21)]
# predicted tau mass with delta=2/9 from e and mu: solve delta_from(mt)=2/9
from scipy.optimize import brentq
mt_pred=brentq(lambda x:delta_from(x)-2/9,1700,1850)
R['T3']['m_tau_pred_from_e_mu_with_2_9']=mt_pred
R['T3']['mu_ratios_pred']={'mtau/mmu':mt_pred/mmu,'mmu/me':mmu/me,'mtau/me':mt_pred/me}
R['T3']['mu_ratio_measured']={'mtau/mmu':mtau/mmu,'mtau/me':mtau/me}
# alternative: fix mu(M) and delta=2/9 from Q-free: all three masses
mu_=np.sqrt([me,mmu,mtau]).sum()/3
R['T3']['M_param_mu2_MeV']=mu_**2
R['T3']['pred_masses_2_9_with_mu']= [float(sq(2/9,mu_,k)**2) for k in range(3)]
# Q = 2/3 for any delta
R['T3']['Q_any_delta']=[Q(*[sq(dl,1.0,k)**2 for k in range(3)]) for dl in (0.0,0.1,2/9,0.7)]
# circulant
d0=2/9; P=np.roll(np.eye(3),1,axis=0)
Mc=np.eye(3)+(np.exp(1j*d0)*P+np.exp(-1j*d0)*P.T)/np.sqrt(2)
ev=np.sort(np.linalg.eigvalsh(Mc))
R['T3']['circulant_eigs']=ev.tolist(); R['T3']['expected_eigs']=sorted(sq(d0,1,k) for k in range(3))
R['T3']['circulant_Hermitian']=bool(np.allclose(Mc,Mc.conj().T))
# Q in terms of off-diagonal modulus r: eigs 1+2r cos(d+2pik/3): Q = 3(1+2r^2)/(9) ... 
import sympy as sp
r,dl=sp.symbols('r delta',positive=True)
es=[1+2*r*sp.cos(dl+2*sp.pi*k/3) for k in range(3)]
Qs=sp.simplify(sp.trigsimp((sum(e**2 for e in es))/(sum(es))**2))
R['T3']['Q_circulant_offdiag_r']=str(Qs)
R['T3']['r_for_Q_2_3']=str(sp.solve(sp.Eq(Qs,sp.Rational(2,3)),r))
# fourth copy under the form: k=3 is k=0 (periodic): not a new value; the singlet candidates
mu2=mu_
R['T3']['fourth_copy']={'k=3 same as k=0 (Z3 periodic)':float(sq(2/9,mu_,0)**2),
  'singlet sqrt m = mu (1 + 0) i.e. diag part only (m = mu^2)':float(mu_**2),
  'sqrt m=mu(1+sqrt2) (cos=1)':float(sq(0,mu_,0)**2)}
# Koide tau with Q exact from e,mu: solve for tau
mtQ=brentq(lambda x:Q(me,mmu,x)-2/3,1000,3000)
R['T3']['m_tau_from_Q_2_3']=mtQ
json.dump(R,open('<local-path>','w'),indent=1,default=str)
print(json.dumps(R,indent=1,default=str))
