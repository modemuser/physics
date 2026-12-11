import numpy as np, itertools, json
np.set_printoptions(precision=4,suppress=True,linewidth=170)
OUT={}
# quaternion algebra on coefficient vectors (1,ex,ey,ez)
def qmul(p,q):
    a0,a1,a2,a3=p; b0,b1,b2,b3=q
    return np.array([a0*b0-a1*b1-a2*b2-a3*b3, a0*b1+a1*b0+a2*b3-a3*b2, a0*b2-a1*b3+a2*b0+a3*b1, a0*b3+a1*b2-a2*b1+a3*b0])
E4=np.eye(4)
def Lm(q): return np.array([qmul(q,E4[:,j]) for j in range(4)]).T
def Rm(q): return np.array([qmul(E4[:,j],q) for j in range(4)]).T
L=[Lm(E4[:,a+1]) for a in range(3)]; R=[Rm(E4[:,a+1]) for a in range(3)]
Cj=np.diag([1,-1,-1,-1.])
# net
Lk=list(itertools.product([1,-1],repeat=3)); idx={t:i for i,t in enumerate(Lk)}
fl=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
# 8-dim ordering: tau=0 (f) links in quaternion order then tau=1 (b): link -t_f
order=fl+[tuple(-x for x in t) for t in fl]
perm=[idx[t] for t in order]          # net basis index of our basis element
P=np.zeros((8,8)); 
for i,j in enumerate(perm): P[j,i]=1   # our vector -> net vector
def D(k): return np.diag([np.exp(1j*sum(k[a]*t[a] for a in range(3))/2) for t in order])
S8=np.ones((8,8))/4-np.eye(8)
Rev=np.kron(np.array([[0,1],[1,0]]),np.eye(4))
def U(k): return Rev@D(k)@S8
# check against run1647 net.py
import sys; sys.path.insert(0,'<local-path>')
import net
rng=np.random.default_rng(3)
k=rng.uniform(-1,1,3)
Unet=net.Gall(k)@net.S8
OUT['check_vs_run1647']=float(abs(P.T@Unet@P-U(k)).max())
# 1. E_a
Ea=[np.diag([1 if (t[a]==1) else -1 for t in fl]).astype(float) for a in range(3)]
OUT['E_a_equals_minus_LaRa']=[float(abs(Ea[a]+L[a]@R[a]).max()) for a in range(3)]
OUT['L_a']=[l.astype(int).tolist() for l in L]; OUT['R_a']=[r.astype(int).tolist() for r in R]
OUT['LaRb_commute']=float(max(abs(L[a]@R[b]-R[b]@L[a]).max() for a in range(3) for b in range(3)))
OUT['La_Lb_anticommute']=float(abs(L[0]@L[1]+L[1]@L[0]).max()); OUT['La_sq']=float(abs(L[0]@L[0]+np.eye(4)).max())
OUT['L_x L_y = L_z (L_x L_y = L(e_x e_y))']=float(abs(L[0]@L[1]-L[2]).max())
# 2. S4
w=np.array([1,1,1,1])/2.
S4=np.ones((4,4))/2-np.eye(4)
OUT['S4=L_w R_w C']=float(abs(S4-Lm(w)@Rm(w)@Cj).max())
OUT['S4 = L_w(2Pi0-1)L_w^-1']=float(abs(S4-Lm(w)@np.diag([1,-1,-1,-1])@Lm(w).T).max())
OUT['C L_a C = -R_a']=[float(abs(Cj@L[a]@Cj+R[a]).max()) for a in range(3)]
# S8, Rev, D in tensor terms
tz=np.diag([1,-1]); tx=np.array([[0,1],[1,0]])
Dk=lambda k: sum(0 for _ in [0])  # placeholder
def Dtensor(k):
    from scipy.linalg import expm
    Ek=sum(k[a]*Ea[a] for a in range(3))
    return expm(0.5j*np.kron(tz,Ek))
OUT['D=exp(i/2 sum k_a E_a tau_z)']=float(abs(D(k)-Dtensor(k)).max())
u2=np.array([1,1])/np.sqrt(2)
Pu=np.kron(np.outer(u2,u2),np.outer(w,w))
OUT['S8=2 Pi_+ (x) |w><w| -1']=float(abs(S8-(2*Pu-np.eye(8))).max())
# L_a, R_a on 8-dim (same on both tetrahedra)
L8=[np.kron(np.eye(2),l) for l in L]; R8=[np.kron(np.eye(2),r) for r in R]
OUT['[Rev, L8],[Rev,R8]']=float(max(abs(Rev@x-x@Rev).max() for x in L8+R8))
OUT['[S8,L8_a] (a=x,y,z)']=[float(abs(S8@x-x@S8).max()) for x in L8]
OUT['[S8,R8_a]']=[float(abs(S8@x-x@S8).max()) for x in R8]
OUT['[S8,L_a R_a]']=[float(abs(S8@(np.kron(np.eye(2),L[a]@R[a]))-(np.kron(np.eye(2),L[a]@R[a]))@S8).max()) for a in range(3)]
# 3. joint commutant
def commutant_dim(mats):
    n=mats[0].shape[0]; rows=[]
    for A in mats:
        # X A - A X = 0 : (A^T kron I - I kron A) vec(X)
        rows.append(np.kron(A.T,np.eye(n))-np.kron(np.eye(n),A))
    M=np.vstack(rows); s=np.linalg.svd(M,compute_uv=False)
    null=int((s<1e-9).sum()); 
    return null+ (n*n-len(s))
ks=[rng.uniform(-2,2,3) for _ in range(6)]
OUT['commutant_dim_one_k_generic']=commutant_dim([U(ks[0])])
OUT['commutant_dim_joint_2k']=commutant_dim([U(x) for x in ks[:2]])
OUT['commutant_dim_joint_6k']=commutant_dim([U(x) for x in ks])
OUT['commutant_dim_joint_6k_plus_k0']=commutant_dim([U(x) for x in ks]+[U(np.zeros(3))])
# four-label alternating walk W = D(-k) S D(k) S  (8-dim, S = S8)  and on tetra only
def W(k): return D(-k)@S8@D(k)@S8
OUT['commutant_alt_joint_6k']=commutant_dim([W(x) for x in ks])
OUT['commutant_alt_one_k']=commutant_dim([W(ks[0])])
# joint commutant basis structure: is it abelian? 
def commutant_basis(mats):
    n=mats[0].shape[0]; M=np.vstack([np.kron(A.T,np.eye(n))-np.kron(np.eye(n),A) for A in mats])
    u,s,vh=np.linalg.svd(M); null=vh[(np.r_[s,np.zeros(vh.shape[0]-len(s))]<1e-9)]
    return [v.conj().reshape(n,n,order='F') if False else v.reshape(n,n,order='F') for v in null]
cb=commutant_basis([U(x) for x in ks])
OUT['commutant_basis_dim']=len(cb)
if len(cb)>1:
    mx=0
    for X in cb:
        for Y in cb: mx=max(mx,abs(X@Y-Y@X).max())
    OUT['commutant_max_commutator']=float(mx)
# is the joint commutant spanned by ... : do L8,R8, L8R8,tau ops lie in it?
OUT['L8 in commutant?']=[float(abs(U(ks[0])@x-x@U(ks[0])).max()) for x in L8]
# does the commutant contain operators L,R-type? project: test overlap
# eigen-structure at generic k
ev,V=np.linalg.eig(U(ks[0])); ph=np.angle(ev)
OUT['eigenphases_generic_k']=sorted(ph.tolist())
# frozen: eigenvalue +-1 exactly independent of k
fro=[i for i in range(8) if abs(abs(ev[i].real)-1)<1e-9 and abs(ev[i].imag)<1e-9]
OUT['n_frozen_at_generic_k']=len(fro)
# 4. Weyl walk on the four links by left action
sig=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.array([[1,0],[0,-1]],complex)]
from scipy.linalg import expm
def UL(k):  # left action: sigma_a Psi = i L_a Psi in link coefficients
    M=[expm(1j*k[a]*(1j*L[a])/2) for a in range(3)]
    return M[2]@M[1]@M[0]
# check it is the Weyl walk on columns of Psi: build Psi matrix from coefficients
def Pm(psi): return psi[0]*np.eye(2)+sum(psi[a+1]*(-1j)*sig[a] for a in range(3))
def Pv(Mx): 
    # inverse: coefficients: Mx = p0 + p_a(-i sigma_a) ; p0=tr/2 ; p_a = (i/2) tr(sigma_a M)
    return np.array([np.trace(Mx)/2]+[ (1j/2)*np.trace(sig[a]@Mx) for a in range(3)])
psi=rng.normal(size=4)+1j*rng.normal(size=4)
Uw=lambda q: expm(1j*q[2]*sig[2]/2)@expm(1j*q[1]*sig[1]/2)@expm(1j*q[0]*sig[0]/2)
OUT['UL = Weyl walk on Psi (left) err']=float(abs(UL(k)@psi-Pv(Uw(k)@Pm(psi))).max())
# displacement operators A_d
ds=list(itertools.product([1,-1],repeat=3)); Ad={}
for d in ds:
    A=np.eye(4,dtype=complex)
    for a in (0,1,2): A=((np.eye(4)+d[a]*1j*L[a])/2)@A     # x first
    Ad[d]=A
# check sum_d e^{ik.d/2} A_d = UL(k)
Us=sum(np.exp(1j*sum(k[a]*d[a] for a in range(3))/2)*Ad[d] for d in ds)
OUT['UL=sum_d e^{ik.d/2}A_d err']=float(abs(Us-UL(k)).max())
OUT['A_d rank']=[int(np.linalg.matrix_rank(Ad[d],tol=1e-9)) for d in ds]
OUT['A_d nonzero entries (of 16)']=[int((abs(Ad[d])>1e-12).sum()) for d in ds]
OUT['A_d max |entry|']=[float(abs(Ad[d]).max()) for d in ds]
# does the out-link label fix the displacement? For each out link i, count d with a nonzero row i
OUT['displacements reaching each out-link']=[int(sum(1 for d in ds if abs(Ad[d][i,:]).max()>1e-12)) for i in range(4)]
# net, for comparison: forward links displacement fixed by link label
# per-third: spin third a = W_a^dag D_a W_a ; net third a diag(E_a)
iL=[1j*l for l in L]
OUT['[iL_a,iL_b] ~ noncommuting (norm)']=float(abs(iL[0]@iL[1]-iL[1]@iL[0]).max())
OUT['[E_a,E_b]']=float(abs(Ea[0]@Ea[1]-Ea[1]@Ea[0]).max())
# a single unitary V with V E_a V^dag = iL_a for all a? impossible (commuting vs not). also check spectra equal per a
OUT['spectra E_a vs iL_a']=[sorted(np.linalg.eigvalsh(Ea[a]).round(6).tolist())==sorted(np.linalg.eigvalsh(iL[a]).round(6).tolist()) for a in range(3)]
# natural turn between thirds: T_ab = W_a W_b^dag ; find W_a with W_a^dag E_a W_a = iL_a: eigenbasis maps
def Wmap(a):
    ea,Va=np.linalg.eigh(Ea[a]); el,Vl=np.linalg.eigh(iL[a])
    # sort so +1 then -1
    ia=np.argsort(-ea); il=np.argsort(-el)
    return Va[:,ia]@Vl[:,il].conj().T   # W with W iL W^dag = E ; (not unique: U(2)xU(2) freedom)
# 4b. Weyl walk via net-like coin: is UL(k) = C2 D4(k) C1 with D4 diag over only 4 forward-link phases? rank test of Fourier support
# the Fourier support of UL has 8 displacements; net forward tetra has 4 -> cannot be done in one step on 4 links
OUT['n_displacements UL']=8; OUT['n_displacements net forward step']=4
# palindrome identity check and what net tick is in thirds with left turns
# Test: modified tick with D replaced by left-turn walk on tetra: spectrum of Rev (UL(k)(x)tau_z-ish) S8 : probe only
def Umod(k):
    Du=UL(k); Dd=UL(-k)
    Dm=np.block([[Du,np.zeros((4,4))],[np.zeros((4,4)),Dd.conj()]])
    return Rev@Dm@S8
ph=lambda M: np.sort(np.angle(np.linalg.eigvals(M)))
q=np.array([.1,.2,.3])
OUT['probe: Umod eigenphases small k']=ph(Umod(q)).tolist()
OUT['probe: net eigenphases small k']=ph(U(q)).tolist()
# 5. frozen sectors under L,R: expectation of Casimirs and invariance
def frozen_proj(k):
    ev,V=np.linalg.eig(U(k)); 
    # unitary => V from eig of normal matrix with degeneracy: use Schur-like via eigh of Hermitian combo
    from scipy.linalg import schur
    T,Z=schur(U(k),output='complex'); ev=np.diag(T)
    res={}
    for val,name in ((1,'+1'),(-1,'-1')):
        cols=[i for i in range(8) if abs(ev[i]-val)<1e-8]
        res[name]=Z[:,cols]@Z[:,cols].conj().T
    return res
res5={}
for kk in (np.array([.3,.5,.7]),ks[0],ks[1]):
    pr=frozen_proj(kk)
    d={}
    for name,Pn in pr.items():
        d[name+' dim']=int(round(np.trace(Pn).real))
        d[name+' |[P,iL8_a]|']=[float(abs(Pn@(1j*x)-(1j*x)@Pn).max()) for x in L8]
        d[name+' |[P,iR8_a]|']=[float(abs(Pn@(1j*x)-(1j*x)@Pn).max()) for x in R8]
        # Casimir of the combined L+R? vector under diagonal SU(2) (conj action) = (L_a R_a... ) the diag spin: generators (iL_a - iR_a)/?
        # diagonal rotation generators J_a = (L_a - R_a)/2 (conjugation Psi->g Psi g^-1)
        J=[ (L8[a]-R8[a])/2 for a in range(3)]
        Jc=-sum(j@j for j in J)   # = j(j+1)
        d[name+' <J_diag^2> avg over sector']=float(np.trace(Pn@Jc).real/max(1,np.trace(Pn).real))
        d[name+' |[P,J_diag_a]|']=[float(abs(Pn@j-j@Pn).max()) for j in J]
        tzz=np.kron(tz,np.eye(4)); d[name+' <tau_z>']=float(np.trace(Pn@tzz).real/max(1,np.trace(Pn).real))
        d[name+' <tau_x>']=float(np.trace(Pn@Rev).real/max(1,np.trace(Pn).real))
    res5[str(np.round(kk,2).tolist())]=d
OUT['frozen_sectors']=res5
# k=0 : decomposition of U(0)=Rev S8 eigenspaces under L,R: sectors
U0=U(np.zeros(3)); 
for val in (1,-1):
    ev0,V0=np.linalg.eigh(( U0+U0.T)/2) if False else (None,None)
w0,v0=np.linalg.eigh((U0+U0.conj().T)/2)  # U0 is real symmetric (Rev S8 symmetric)
OUT['U0 symmetric?']=float(abs(U0-U0.T).max()); OUT['U0 eigs']=sorted(np.round(np.linalg.eigvalsh(U0),6).tolist())
# 4-dim quaternion space = (1/2,1/2): decompose 8-dim into tetra-sym/antisym: vector+scalar etc
# group action on the 4-dim: SO(4) vector; real rep irreducible: Casimirs L^2=R^2=3/4
OUT['Casimir L (s=iL/2... ) -sum (L_a/2)^2 on C^4']=float(-sum((l/2)@(l/2) for l in L)[0,0])
# U0 under the diagonal SO(3) (conjugation): scalar (1) + vector (3) on each tetrahedron: U0 on scalar sector, on vector sector
Js=[ (l-r)/2 for l,r in zip(L8,R8)]
Cj_=-sum(j@j for j in Js)
OUT['U0 commutes with diag SO(3) J_a?']=[float(abs(U0@j-j@U0).max()) for j in Js]
# eigenspaces of U0 in terms of J^2 (spin 0 = {1_f,1_b}, spin 1 = {e_a f, e_a b})
for val in (1,-1):
    pass
ev0,V0=np.linalg.eigh(U0)
OUT['U0 eigvec <J^2> per eigenvalue']={str(round(float(e),4)):round(float((V0[:,i].conj()@Cj_@V0[:,i]).real),4) for i,e in enumerate(ev0)}
# U0 commutes with right? L? 
OUT['[U0,L8_a]']=[float(abs(U0@x-x@U0).max()) for x in L8]
json.dump(OUT,open('<local-path>','w'),indent=1,default=str)
for kx,v in OUT.items():
    if kx in('frozen_sectors',): continue
    print(kx,':',v)
print(json.dumps(res5,indent=0)[:3500])
