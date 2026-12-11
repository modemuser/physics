import numpy as np, itertools
from numpy.linalg import matrix_rank
I4=np.eye(4)
Lx=np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]],complex)
Ly=np.array([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]],complex)
Lz=np.array([[0,0,0,-1],[0,0,-1,0],[0,1,0,0],[1,0,0,0]],complex)
Rx=np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,1],[0,0,-1,0]],complex)
Ry=np.array([[0,0,-1,0],[0,0,0,-1],[1,0,0,0],[0,1,0,0]],complex)
Rz=np.array([[0,0,0,-1],[0,0,1,0],[0,-1,0,0],[1,0,0,0]],complex)
L=[Lx,Ly,Lz]; R=[Rx,Ry,Rz]
kr=lambda A,B=None: np.kron(A,A if B is None else B)
def swap(d=4):
    S=np.zeros((d*d,d*d))
    for i in range(d):
        for j in range(d): S[j*d+i,i*d+j]=1
    return S
S=swap(); Id=np.eye(16)
comm=lambda A,B: np.allclose(A@B,B@A)
print("L,R commute:",all(comm(a,b) for a in L for b in R))
print("RxRy=",[ (R[0]@R[1]==s*R[2]).all() for s in (1,-1)], " LxLy=Lz:",np.allclose(Lx@Ly,Lz))
# spin / second-factor swaps via Dirac identity
Ss=(Id-sum(kr(l) for l in L))/2
Sf=(Id-sum(kr(r) for r in R))/2
print("Ss,Sf swaps (involutions):",np.allclose(Ss@Ss,Id),np.allclose(Sf@Sf,Id))
print("SWAP == Ss.Sf :",np.allclose(S,Ss@Sf), " Ss,Sf commute:",comm(Ss,Sf))
# E_a = SWAP kr(-L_a) = SWAP kr(L_a)
E=[S@kr(l) for l in L]
print("E_a == Ss kr(L_a) . Sf :",all(np.allclose(E[i],Ss@kr(L[i])@Sf) for i in range(3)))
# joint decomposition: spin singlet/triplet (Ss=-1/+1) x factor singlet/triplet (Sf=-1/+1)
def proj(M,v,tol=1e-9):
    w,V=np.linalg.eig(M) # M hermitian-ish? use eigh
    return None
def sub(ops_signs):
    P=Id
    for M,s in ops_signs: P=P@(Id+s*M)/2
    return P
print("--- decomposition of C^4(x)C^4 (16) ---")
res={}
for ss,sf in itertools.product([-1,1],repeat=2):
    P=sub([(Ss,ss),(Sf,sf)])
    d=int(round(np.trace(P).real))
    name=("spin "+("singlet" if ss==-1 else "triplet")+" x factor "+("singlet" if sf==-1 else "triplet"))
    print(f" {name}: dim {d}, swap sign {ss*sf:+d}")
print("--- joint E_a eigenspaces ---")
for sg in itertools.product([1,-1],repeat=3):
    P=sub([(E[i],sg[i]) for i in range(3)]); d=int(round(np.trace(P).real))
    if d:
        parts=[]
        for ss,sf in itertools.product([-1,1],repeat=2):
            Q=sub([(Ss,ss),(Sf,sf)]); t=int(round(np.trace(P@Q).real))
            if t: parts.append(f"{t} in (spin {'S' if ss==-1 else 'T'}, factor {'S' if sf==-1 else 'T'})")
        print(f" signs {sg}: dim {d}; "+", ".join(parts))
# general: E_a on spin triplet cartesian states: eigenvalues
print("--- E_a restricted to spin triplet x factor singlet/triplet (eigenvalues) ---")
for ss,sf in itertools.product([-1,1],repeat=2):
    P=sub([(Ss,ss),(Sf,sf)])
    for a in range(3):
        w=np.linalg.eigvals(E[a]@P); w=np.round(w,6)
        print(f"  (ss={ss:+d},sf={sf:+d}) E_{'xyz'[a]} nonzero-subspace eigs: +1:{int(sum(abs(w-1)<1e-6))} -1:{int(sum(abs(w+1)<1e-6))} (of dim {int(round(np.trace(P).real))}; zeros counted out)")
# every axis n
rng=np.random.default_rng(1)
def En(n):
    Ln=sum(n[i]*L[i] for i in range(3)); return S@kr(Ln)
def common_eigs(ops):
    # vectors psi with E_n psi = s_n psi for all given n, any signs s_n in +-1
    out=[]
    for sg in itertools.product([1,-1],repeat=len(ops)):
        M=np.vstack([(ops[i]-sg[i]*Id) for i in range(len(ops))])
        r=16-matrix_rank(M,tol=1e-9)
        if r: out.append((sg,r))
    return out
axes=[np.array(v)/np.linalg.norm(v) for v in ([1,0,0],[0,1,0],[0,0,1],[1,1,0],[1,1,1],[1,2,3],[.3,-.5,.8])]
for k in (3,4,5,6,7):
    print(f" first {k} axes: states with E_n psi = +-psi for each, signs and dim:",common_eigs([En(n) for n in axes[:k]]))
print(" E_n^2=1 for random n:",all(np.allclose(En(n)@En(n),Id) for n in axes))
# singlet-spin subspace: E_n = -Sf on it ?
Psing=sub([(Ss,-1)])
n=axes[5]
print(" on spin singlet: E_n = -SWAP_f for every n:",np.allclose(En(n)@Psing,-Sf@Psing))
# --- (b) turn the 2 into 1: H = +i eigenspace of Rz
w,V=np.linalg.eig(Rz); H=V[:,np.abs(w-1j)<1e-8]
print("--- H = Rz=+i eigenspace, dim",H.shape[1],"; L_a preserve H:",all(matrix_rank(np.hstack([H,l@H]),tol=1e-9)==2 for l in L))
HH=np.kron(H,H)  # 16x4 basis of H(x)H
PHH=HH@np.linalg.pinv(HH)
print(" H(x)H dim",HH.shape[1],"; Sf = identity on it:",np.allclose(Sf@PHH,PHH))
for sg in itertools.product([1,-1],repeat=3):
    Pj=sub([(E[i],sg[i]) for i in range(3)])@PHH
    d=int(round(np.trace(Pj@Pj.conj().T@np.linalg.pinv(Pj@Pj.conj().T)).real)) if np.abs(Pj).max()>1e-9 else 0
    d=matrix_rank(Pj,tol=1e-9)
    if d: print(f"  in H(x)H signs {sg}: dim {d}; swap sign on it: {np.round(np.trace(S@Pj).real/d):+.0f}")
# explicit singlet
u1=np.array([1,0,0,-1j]); u2=np.array([0,1,1j,0])
print(" Rz u1=i u1, Rz u2 = i u2:",np.allclose(Rz@u1,1j*u1),np.allclose(Rz@u2,1j*u2))
psi=np.kron(u1,u2)-np.kron(u2,u1)
print(" psi = u1(x)u2-u2(x)u1: E_a psi = -psi:",[np.allclose(e@psi,-psi) for e in E]," swap psi=-psi:",np.allclose(S@psi,-psi))
# --- (3) blind operators
print("=== (3) which tower operators are blind to the second factor (commute with R_b on hand 1; with L_b on hand 2) ===")
Rev=np.block([[np.zeros((4,4)),I4],[I4,np.zeros((4,4))]])
J8=np.ones((8,8)); S8=J8/4-np.eye(8)
D2=lambda X,Y: np.block([[X,np.zeros((4,4))],[np.zeros((4,4)),Y]])
def F(Lm,c,s): return c*I4-s*Lm
def Vs(Ls,c,s):
    A=F(Ls[2],c[2],s[2])@F(Ls[1],c[1],s[1])@F(Ls[0],c[0],s[0])
    B=F(Ls[0],c[0],s[0])@F(Ls[1],c[1],s[1])@F(Ls[2],c[2],s[2])
    return Rev@D2(A,B)@S8
th=np.array([.31,.47,.83]); c=np.cos(th/2); s=np.sin(th/2)
Lr=[l.real for l in L]; Rr=[r.real for r in R]
V=Vs(Lr,c,s); VR=Vs(Rr,c,s)
for b in range(3):
    Rb=D2(Rr[b],Rr[b]); Lb=D2(Lr[b],Lr[b])
    print(f" b={'xyz'[b]}: hop F_a[L] blind to R_b: {all(comm(F(Lr[a],c[a],s[a]),Rr[b]) for a in range(3))}; D2(A,B) blind: True-by-block; Rev blind: {comm(Rev,Rb)}; S8 blind to D2(R_b,R_b): {comm(S8,Rb)}; V*[L] blind: {comm(V,Rb)}; V_R[R] blind to D2(L_b,L_b): {comm(VR,Lb)}")
# commutant of V* inside D2(X,X'), X,X' in algebra generated by R (span 1,Rx,Ry,Rz)
basis=[I4]+Rr
def commutant_dim(Vm,basis,mixed=True):
    gens=[]
    for X in basis:
        for Y in (basis if mixed else [X]):
            if not mixed and False: pass
            gens.append(D2(X,Y))
    M=np.array([(Vm@G-G@Vm).ravel() for G in gens]).T
    return len(gens)-matrix_rank(M,tol=1e-9)
print(" dim of {D2(X,Y): X,Y in span(1,Rx,Ry,Rz)} commuting with V*(generic k):",commutant_dim(V,basis),"of 16 (the scalars D2(1,1) always do)")
# T1, T2, Mm
Mm=np.array([[.5,-.5,-.5,-.5],[-.5,-.5,-.5,.5],[-.5,.5,-.5,-.5],[-.5,-.5,.5,-.5]])
T2=D2(Mm,Mm); T1=-(S8@T2)
print(" Mm L_a Mm^T = -R_a (swaps the roles):",[np.allclose(Mm@Lr[a]@Mm.T,-Rr[a]) for a in range(3)])
print(" T2 blind to D2(R_b,R_b)?",[comm(T2,D2(Rr[b],Rr[b])) for b in range(3)]," T1 blind?",[comm(T1,D2(Rr[b],Rr[b])) for b in range(3)])
# the pair: P16 = hand1 (+) hand2 ; hand1: spin=L, second factor=R ; hand2: spin=R, second factor=L
# generators Gh(X) = -S8 D2(X,X) S8
Gh=lambda X: -(S8@D2(X,X)@S8)
G1=[Gh(Lr[a]) for a in range(3)]; G2=[Gh(Rr[a]) for a in range(3)]
print(" Gamma^(1)_a (from L) blind to D2(R_b,R_b)? (conjugated by S8:)",[comm(G1[0],D2(Rr[b],Rr[b])) for b in range(3)])
# K: pairK(T1)= [[0,-T1^T],[T1,0]]
Kp=np.block([[np.zeros((8,8)),-T1.T],[T1,np.zeros((8,8))]])
Rhand1=np.block([[D2(Rr[0],Rr[0]),np.zeros((8,8))],[np.zeros((8,8)),D2(Lr[0],Lr[0])]]) # "second factor" of each hand
print(" K commutes with diag(second-factor-x of hand1, of hand2) =diag(D2(R,R),D2(L,L)):",comm(Kp,Rhand1))
Rhand1b=np.block([[D2(Rr[0],Rr[0]),np.zeros((8,8))],[np.zeros((8,8)),D2(Rr[0],Rr[0])]])
print(" K commutes with diag(D2(R,R),D2(R,R)):",comm(Kp,Rhand1b))
print("=== commutant details ===")
gens=[(i,j,D2(basis[i],basis[j])) for i in range(4) for j in range(4)]
M=np.array([(V@G-G@V).ravel() for _,_,G in gens]).T
u,sv,vh=np.linalg.svd(M)
null=vh[np.sum(sv>1e-9):]
print(" null space dim",len(null)," (X=sum a_i basis_i in hand-block 1, Y in block 2; coefficient 4x4 matrices a_ij)")
for v in null[:10]:
    print(np.round(v.reshape(4,4).real,3)) if False else None
# which D2(X,Y) with X,Y in span commute? check X=Y=r.R and X=-Y
for name,(X,Y) in {"D2(1,1)":(I4,I4),"D2(1,-1)":(I4,-I4),"D2(Rx,Rx)":(Rr[0],Rr[0]),"D2(Rx,-Rx)":(Rr[0],-Rr[0]),"D2(Rx,Ry)":(Rr[0],Rr[1])}.items():
    G=D2(X,Y); print(" ",name,"commutes with V*:",comm(V,G))
# structure: does the commutant act as a rep? check rank of nullspace as span of D2's
# also test commutant with V* using the span(1,R) but with generic 8x8 blocks acting on the 4 links: signed perms of links?
# R_b as signed permutation; S8 commutes with all (unsigned) permutations; sign pattern matters
print(" R_x as signed permutation matrix, entries:",np.round(Rr[0]).astype(int).tolist())
# J4 R_b J4 relations: R_b 1 =
print(" R_x (1,1,1,1) =",Rr[0]@np.ones(4)," (not proportional -> S8 sees it)")
# Is the tick blind on the octet q-subspace? q=(1-Rev)/2 (vectors (v,-v)): 
q=(np.eye(8)-Rev)/2
for b in range(3):
    Rb=D2(Rr[b],Rr[b])
    print(f" b={'xyz'[b]}: Rb q == q Rb: {comm(Rb,q)};  on octet, V* Rb vs Rb V* (acting on q-subspace): {np.allclose(V@Rb@q,Rb@V@q)}; S8 Rb q: {np.allclose(S8@Rb@q,Rb@S8@q)}")
# on octet (v,-v): S8 acts as -1 (S8 q = -q); so S8 trivial there
print(" S8 q = -q:",np.allclose(S8@q,-q))
# V* on the octet = Rev D2(A,B) S8 : D2(A,B) vs D2(R)
print(" hence on the octet the tick is Rev D2(A,B)(-1): blind to D2(R,R):",all(comm(Rev@D2(F(Lr[2],c[2],s[2])@F(Lr[1],c[1],s[1])@F(Lr[0],c[0],s[0]),F(Lr[0],c[0],s[0])@F(Lr[1],c[1],s[1])@F(Lr[2],c[2],s[2]))@(-np.eye(8)),D2(Rr[b],Rr[b])) for b in range(3)))
print("=== commutant (corrected: the 16 products were linearly dependent; true space is 8-dim: D2(X,Y), X,Y in span(1,Rx,Ry,Rz)) ===")
Z4=np.zeros((4,4))
def comm_null(th, Lm=Lr, Bm=Rr):
    c=np.cos(th/2); s=np.sin(th/2); Vm=Vs(Lm,c,s)
    bs=[I4]+Bm
    gens=[D2(b,Z4) for b in bs]+[D2(Z4,b) for b in bs]
    M=np.array([(Vm@G-G@Vm).ravel() for G in gens]).T
    u,sv,vh=np.linalg.svd(M); r=int(np.sum(sv>1e-9)); return vh[r:], r
for th in (np.array([.31,.47,.83]),np.array([1.1,.2,.9]),np.array([.5,.5,.5]),np.array([0.,0.,0.])):
    nl,r=comm_null(th); print(" k-angles",th,": rank",r,"commutant dim (of 8)",len(nl))
nl,r=comm_null(np.array([.31,.47,.83]))
for v in nl: print("   (x:1,Rx,Ry,Rz | y:1,Rx,Ry,Rz) =",np.round(v,3))
print("  (the commutant is exactly D2(1,1): only the scalar; so NO R-turn of either hand/block is a symmetry of V*[L])")
nlR,rR=comm_null(np.array([.31,.47,.83]),Lm=Rr,Bm=Lr)
print(" mirror: V_R[R] vs span(1,L): commutant dim",len(nlR))
print("=== (3b) Dirac octet: is the second factor a spectator? ===")
Z8=np.zeros((8,8))
def blk(A,B): return np.block([[A,Z8],[Z8,B]])
print(" Mm R_b Mm^T = ",[ [s_ for s_ in (1,-1) for l in [Lr[b]] if np.allclose(Mm@Rr[b]@Mm.T,s_*l)] for b in range(3)],"(sign of L_b) ; Mm L_b Mm^T = -R_b")
Gam=[blk(Gh(Lr[a]),Gh(Rr[a])) for a in range(3)]   # Gamma_a = diag(Gh L, Gh R)
Qp=blk(q,q)
# second-factor operator on the pair: hand1: R_b ; hand2: Mm R_b Mm^T (the same second factor seen from hand 2, i.e. conjugated by the meeting)
Phi=[blk(D2(Rr[b],Rr[b]),D2(Mm@Rr[b]@Mm.T,Mm@Rr[b]@Mm.T)) for b in range(3)]
print(" Phi_b commutes with Q:",[comm(P,Qp) for P in Phi])
for b in range(3):
    print(f" b={'xyz'[b]}: [K,Phi_b]Q=0 {np.allclose((Kp@Phi[b]-Phi[b]@Kp)@Qp,0)}; [Gamma_a,Phi_b]Q=0 for a=x,y,z: {[np.allclose((Gam[a]@Phi[b]-Phi[b]@Gam[a])@Qp,0) for a in range(3)]}; Phi_b commutes with K on whole 16: {comm(Kp,Phi[b])}, with Gamma_a whole: {[comm(Gam[a],Phi[b]) for a in range(3)]}")
# Phi_b obey quaternion rules (second factor is a spin-1/2 itself)
print(" Phi_x Phi_y = +-Phi_z on 16:",np.allclose(Phi[0]@Phi[1],Phi[2]),np.allclose(Phi[0]@Phi[1],-Phi[2])," Phi^2=-1:",np.allclose(Phi[0]@Phi[0],-np.eye(16)))
# Rev blind, U0: 
U0=blk(Rev@S8,Rev@S8)
print(" U0=diag(Rev S8, Rev S8) commutes with Phi_b:",[comm(U0,P) for P in Phi])
# the hand label: operator H = diag(1,-1) on 8+8, commutes with Phi? with Gamma? with K (K swaps hands)?
Hh=blk(np.eye(8),-np.eye(8))
print(" hand label H commutes with Phi_b:",[comm(Hh,P) for P in Phi],"; with Gamma_a:",[comm(Hh,g) for g in Gam]," anticommutes with K:",np.allclose(Hh@Kp,-Kp@Hh))
# multiplicities of the Dirac algebra on the octet: rank 8 = 4 x 2 ; the 2 is Phi
print(" octet dim",int(round(np.trace(Qp))),"; commutant of {K,Gamma_a} on octet has dim (should be 4 = 2x2 matrices of the Phi factor):")
alg=[Kp]+Gam
# commutant of the algebra restricted to octet: use basis of octet
w,Vq=np.linalg.eigh((Qp+Qp.T)/2); Bq=Vq[:,w>0.5]
res=[Bq.T@g@Bq for g in alg]
# solve X g = g X for all g in 8x8
rows=[]
for g in res:
    rows.append(np.kron(np.eye(8),g)-np.kron(g.T,np.eye(8)))
Mx=np.vstack(rows); print("   commutant dim:",64-matrix_rank(Mx,tol=1e-9))
# is Phi in the commutant, and do Phi_b restricted generate it?
Phs=[Bq.T@P@Bq for P in Phi]
print("   Phi_b restricted are in commutant:",[all(np.allclose(p@g,g@p) for g in res) for p in Phs])
print("=== what is Mm R_b Mm^T ? ===")
for b in range(3):
    X=Mm@Rr[b]@Mm.T
    co=[np.trace(Y.T@X)/4 for Y in [I4]+Lr+Rr]
    print(" b=",'xyz'[b],"coefficients on (1,Lx,Ly,Lz,Rx,Ry,Rz):",np.round(co,3))
