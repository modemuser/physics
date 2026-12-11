from lib58 import *
rng=np.random.default_rng(5); N=8; res={}
psi=rng.normal(size=(8,N,N,N))+1j*rng.normal(size=(8,N,N,N))
# P1: real-space tick vs k-space tick
e1=np.abs(tick(psi)-tick_k(psi)).max(); res['P1_real_vs_k']=float(e1)
# unitarity
res['unitary_norm_err']=float(abs(np.linalg.norm(tick(psi))-np.linalg.norm(psi)))
# P2 gauge covariance with random link phases, chi(x,t), phi
def linkgrad(chi,a): return np.roll(chi,-1,axis=a)-chi      # chi(n+e_a)-chi(n)
th=[rng.uniform(-1,1,(N,N,N)) for _ in range(3)]
chi0=rng.uniform(-3,3,(N,N,N)); chi1=rng.uniform(-3,3,(N,N,N)); q=1.0; phi=rng.uniform(-1,1,(N,N,N))
# step: psi1 = tick(psi0; th, phi) ; gauge-transformed: psi0'=e^{i chi0} psi0, th'=th+grad chi0, phi' s.t. psi1'=e^{i chi1} psi1
# the link phases depend on chi0 (state at start); time phase must give chi1: exp(-i phi') = exp(-i phi) exp(i(chi1 - chi0)) -> phi' = phi - (chi1-chi0)
# note: the links act at start-of-tick positions; psi after the 3 sub-steps lives at same sites as chi0's (shifted) ... see below
psi1=tick(psi,th,phi)
# covariance: start gauge chi0 on start places, end gauge chi1 on end places. For a tick whose places shift by +-1 per axis the
# links of sub-steps see intermediate places: the covariance needs theta transformed with chi on the *same grid sites*; test the
# natural statement: chi0=chi1=chi (same function at all times) and also time-dependent chi via phi
chi=chi0
psi_g=np.exp(1j*chi)*psi; th_g=[th[a]+linkgrad(chi,a) for a in range(3)]
out_g=tick(psi_g,th_g,phi); out=np.exp(1j*chi)*psi1
res['P2_static_chi']=float(np.abs(out_g-out).max())
# time-dependent gauge: chi_t(x) at start, chi_{t+1}(x) at end: th'=th+grad chi_t (links) ; phi'=phi-(chi_{t+1}-chi_t)
# NOTE with intermediate places: links connect places at intermediate times of the sub-steps; with chi_t on all the sub-step places
psi_g=np.exp(1j*chi0)*psi; th_g=[th[a]+linkgrad(chi0,a) for a in range(3)]
phi_g=phi-(chi1-chi0)
out_g=tick(psi_g,th_g,phi_g); out=np.exp(1j*chi1)*psi1
res['P2_time_chi']=float(np.abs(out_g-out).max())
# P3 uniform A: plane wave
kk=np.array([0.7,-0.4,1.1]); m=np.round(kk/(4*np.pi/N)); kk=m*4*np.pi/N
n=np.arange(N); X=np.meshgrid(n,n,n,indexing='ij')
u=rng.normal(size=8)+1j*rng.normal(size=8); u/=np.linalg.norm(u)
pw=np.exp(1j*(kk[0]*X[0]+kk[1]*X[1]+kk[2]*X[2])/2)[None]*u[:,None,None,None]
qA=np.array([0.3,-0.2,0.5])
thu=[np.full((N,N,N),qA[a]/2) for a in range(3)]
out=tick(pw,thu); Vk=Vstack(*(kk-qA)[:,None])[0]
res['P3_uniform_A']=float(np.abs(out-np.exp(1j*(kk[0]*X[0]+kk[1]*X[1]+kk[2]*X[2])/2)[None]*(Vk@u)[:,None,None,None]).max())
# time-like phi uniform: constant phase
out=tick(pw,None,np.full((N,N,N),0.4)); res['P3_phi_const']=float(np.abs(out-np.exp(-0.4j)*tick(pw)).max())
# P7 exact continuity: substep by substep
def cont_check(psi4,a):
    p=apply_loc(PiP[a],psi4); m=apply_loc(PiM[a],psi4)
    rp=(np.abs(p)**2).sum(0); rm=(np.abs(m)**2).sum(0)
    new=Fa_pos(psi4,a,None); rn=(np.abs(new)**2).sum(0); ro=(np.abs(psi4)**2).sum(0)
    J=rp-np.roll(rm,-1,axis=a)       # J(n+1/2)=rho_+(n)-rho_-(n+1)
    div=J-np.roll(J,1,axis=a)
    return float(np.abs(rn-ro+div).max()), float(np.abs(rn-ro).max())
res['P7_continuity_substeps']=[cont_check(psi[:4],a) for a in range(3)]
# also check the identity rho_+ + rho_- = rho (orthogonality) and J = <(-iL_a)>
a=0; p=apply_loc(PiP[a],psi[:4]); m=apply_loc(PiM[a],psi[:4])
res['J_equals_psi_alpha_psi']=float(np.abs(((np.abs(p)**2).sum(0)-(np.abs(m)**2).sum(0))-np.einsum('i...,ij,j...->...',psi[:4].conj(),-1j*L[a],psi[:4]).real).max())
json.dump(res,open('<local-path>','w'),indent=1); print(json.dumps(res,indent=1))
