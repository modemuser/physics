import sys, json
exec(open('<local-path>').read().split("# ---------- A. what")[0])
exec("inv=np.linalg.inv")
src=open('<local-path>').read()
# reuse parts B and C definitions without re-running A
b=src.split("# ---------- B. the stack labels")[1].split("# ---------- C. involution table")[0]
exec(b)
c=src.split("# ---------- C. involution table, dressed free tick (family step in the tick)")[1].split("rows=[]")[0]
exec(c)
EX={}
k=rng.uniform(-2,2,3); nu=0.4
EX['conj V_L(k,nu) - V_L(k,-nu)']=float(np.abs(VLn(k,nu).conj()-VLn(k,-nu)).max())
EX['conj V_R(k,nu) - V_R(k,-nu)']=float(np.abs(VRn(k,nu).conj()-VRn(k,-nu)).max())
# Weyl s8 as the map
M8=L94.word_perm_matrix([8])
rho8=lambda e: L94.mat_apply(M8,e)
Phi8=Phi_of(rho8)
k0=np.array([0.31,-0.52,0.77]); nu0=float(np.dot(k0,s1)-2/3)
EX['Phi = mirror of node 8: involution (kR=+k,pitch -1)']=inv_violation(k0,nu0,+1,-1,Phi8)
EX['Phi = mirror of node 8: involution (kR=+k,pitch +1)']=inv_violation(k0,nu0,+1,+1,Phi8)
EX['Phi = mirror of node 8: |Phi F_L Phi^T - F_R^-1| (stack)']=phi_violation(k0,nu0,+1,-1,Phi8)
# does s8 map equal my orbit reflection?
Phir=Phi_of(RHO['reflection fixing copy 1'])
EX['mirror of node 8 equals the orbit reflection fixing copy 1 on all 64 labels']=bool(np.array_equal(Phi8,Phir))
# is e + s8 e a Higgs-shaped root (the E8 crossing)?
Hs=set(L70.H)
EX['number of e in M+ with e + s8(e) a Higgs-shaped root (of 64)']=int(sum(tuple(a+b for a,b in zip(e,rho8(e))) in Hs for e in order))
EX['number of e in M+ with e + s8(e) a root (any) (of 64)']=int(sum(tuple(a+b for a,b in zip(e,rho8(e))) in set(R) for e in order))
# K = M_R Phi M_L^+ with the mirror of node 8
ka=kap(k0,nu0); FL=Fmat(ka,+1); FR=Fmat(ka,-1)
K=Mmat(FR)@Phi8@Mmat(FL).conj().T
EX['K sv, Phi=s8, stack hands']=sorted(set(np.round(np.linalg.svd(K,compute_uv=False),6).tolist()))
EX['M_R - Phi M_L Phi^T (should be 0 when the involution holds)']=float(np.abs(Mmat(FR)-Phi8@Mmat(FL)@Phi8.T).max())
# degenerate case: K = Mbar M with Phi=1 (4 sv)
K2=Mmat(FR)@Mmat(FL).conj().T
EX['K sv, Phi=1, stack hands']=sorted(set(np.round(np.linalg.svd(K2,compute_uv=False),6).tolist()))
# the stack's inversion (e,f)->(-e,-f) conjugates the helix step to itself: P~ commutes: step(-e)=-step(e), g(-e)=-g(e)
# drift: analytic vs numeric, scaling with m
def fam_sv_k(kappa):
    e0=[e for e in order if copy_of[e]==1][0]; orb=[e0,step(e0),step(step(e0))]; ii=[idx[e] for e in orb]
    return np.sort(np.linalg.svd((Mmat(Fmat(kappa,-1))@Phi8@Mmat(Fmat(kappa,1)).conj().T)[np.ix_(ii,ii)],compute_uv=False))
def omega_rest_branch(kvec,n,m,nu):
    ka=float(np.dot(kvec,s1)-nu); sig=fam_sv_k(ka)[n]
    ph_=np.angle(np.linalg.eigvals(VLn(kvec,nu)))
    return sig,ph_
res={}
for m in (0.035,0.07,0.14,0.5):
    row={}
    for n in (0,1,2):
        h=1e-4; kd=np.array([1,1,1])/np.sqrt(3)
        out=[]
        for t in (h,-h):
            sig,ph_=omega_rest_branch(t*kd,n,m,2/3)
            j=np.argmin(np.abs(ph_-2/3)); out.append(np.arccos(np.cos(m*sig)*np.cos(ph_[j])))
        row[n]=(out[0]-out[1])/(2*h)
    res[m]=row
EX['d omega / dk along (1,1,1)/sqrt3 at k=0, nu=2/3, by branch, by m']={str(m):{str(n):float(v) for n,v in r.items()} for m,r in res.items()}
# analytic: d omega/dkappa = [sin(m sigma) cos(phi) * m sigma'(kappa)] / sin(omega) with dkappa/dk = s1.khat = sqrt3/2
def sig_n(ka,n): return fam_sv_k(ka)[n]
for n in (0,1,2):
    ka=-2/3; hh=1e-5
    dsig=(sig_n(ka+hh,n)-sig_n(ka-hh,n))/(2*hh)
    EX[f'dsigma_{n}/dkappa at kappa=-2/3 (sigma_n={sig_n(ka,n):.5f})']=float(dsig)
# the sigma ordering by branch continuity: sorted svs; ok at this range?
# the three-direction pattern of s_i
for i,t in enumerate(fl):
    kd=np.array(t,float)/np.sqrt(3)
    EX[f'k.s_{i+1} for khat = fl_{i+1}/sqrt3']=float(np.dot(kd,s1))
json.dump(EX,open('<local-path>','w'),indent=1)
print(json.dumps(EX,indent=1))
