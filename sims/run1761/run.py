# run1761: real skew Q commuting with the pair tick W_m(k) for all k, m (numerics, matrices from sims libs = the Lean ones)
import sys, numpy as np
sys.path.insert(0,'<local-path>')
from common import *
def Wm(m,k):
    return (np.cos(m)*np.eye(16)-np.sin(m)*Kr)@U0(k)
rng=np.random.default_rng(1761)
print("orth check", abs(Wm(.7,KS[0])@Wm(.7,KS[0]).T-np.eye(16)).max(), "K^2+1", abs(Kr@Kr+np.eye(16)).max())
# commutant: X W - W X = 0 for all samples; vec(X) nullspace
def commutant(samples):
    rows=[]
    I=np.eye(16)
    for m,k in samples:
        W=Wm(m,k)
        rows.append(np.kron(I,W.T)-np.kron(W,I)*0 - np.kron(W,I)*0)
    return rows
def nullsp(samples, tol=1e-9):
    A=[]
    I=np.eye(16)
    for m,k in samples:
        W=Wm(m,k)
        # (X W - W X) row-major vec: vec(XW)=kron(I,W^T)vec(X); vec(WX)=kron(W,I)vec(X)
        A.append(np.kron(I,W.T)-np.kron(W,I))
    A=np.vstack(A); u,s,vt=np.linalg.svd(A); r=(s<tol).sum()
    return vt[len(s)-r:] if r>0 else np.zeros((0,256)), s
for label,samples in [("one (m,k)",[(0.7,KS[0])]),("one m, 8 k",[(0.7,k) for k in KS]),("8 m,8 k",[(rng.uniform(0.2,1.3),k) for k in KS])]:
    N,s=nullsp(samples)
    mats=[v.reshape(16,16) for v in N]
    # skew part dimension
    sk_=[ (M-M.T)/2 for M in mats]
    S=np.array([x.ravel() for x in sk_]); 
    rk=np.linalg.matrix_rank(S,tol=1e-8) if len(S) else 0
    print(label,": commutant dim",len(N),"  skew-part rank",rk)
    if label=="8 m,8 k":
        # restrict to skew elements: solve for X=-X^T commuting
        pass
# skew commutant, all samples: parametrize X skew
idx=[(i,j) for i in range(16) for j in range(i+1,16)]
def skew_basis():
    B=[]
    for i,j in idx:
        E=np.zeros((16,16)); E[i,j]=1; E[j,i]=-1; B.append(E)
    return B
SB=skew_basis()
def skew_null(samples,tol=1e-9):
    rows=[]
    for m,k in samples:
        W=Wm(m,k)
        rows.append(np.array([ (E@W-W@E).ravel() for E in SB]).T)
    A=np.vstack(rows); u,s,vt=np.linalg.svd(A); r=(s<tol).sum()
    return vt[len(s)-r:] , s
samples=[(rng.uniform(0.2,1.3),k) for k in KS]
N,s=skew_null(samples)
print("skew commutant dim (8 m,8 k):",len(N))
Qs=[sum(c*E for c,E in zip(v,SB)) for v in N]
for Q in Qs:
    ev=np.linalg.eigvals(Q); print(" skew Q: |Q^2+1|max-ish eig imag", np.round(np.sort(ev.imag),3))
    # is Q^2=-1 ?
    print("  |Q^2+1|=",abs(Q@Q+np.eye(16)).max(), " [Q,K]=",abs(Q@Kr-Kr@Q).max(), " [Q,Z]=",abs(Q@Zh-Zh@Q).max())
# also per fixed m (m-independence)? commutant at m=0 (W=U) and K-free
for mm in [0.0,0.7]:
    N,s=skew_null([(mm,k) for k in KS]); print("m=",mm," skew commutant over 8 k:",len(N))
# fixed k, one m: skew commutant
N,s=skew_null([(0.7,KS[0])]); print("one (m,k): skew commutant dim",len(N))

print("\n--- intertwiners S (all real 16x16) with S W(m,k) = W'(m,k) S for all samples, k-independent S ---")
def inter(rel, samples, tol=1e-9):
    I=np.eye(16); A=[]
    for m,k in samples:
        W=Wm(m,k); Wp=rel(m,k)
        A.append(np.kron(I,W.T)-np.kron(Wp,I))   # vec(S W)=kron(I,W^T)vec S ; vec(Wp S)=kron(Wp,I)vec S
    A=np.vstack(A); u,s,vt=np.linalg.svd(A); r=(s<tol).sum()
    N=vt[len(s)-r:]
    return [v.reshape(16,16) for v in N]
samples=[(rng.uniform(0.2,1.3),k) for k in KS]
rels={"W^T (=W^-1)":lambda m,k:Wm(m,k).T,
      "W(m,-k)":lambda m,k:Wm(m,-k),
      "W(-m,k)":lambda m,k:Wm(-m,k),
      "W(-m,-k)":lambda m,k:Wm(-m,-k),
      "W(m,-k)^T":lambda m,k:Wm(m,-k).T,
      "W(-m,k)^T":lambda m,k:Wm(-m,k).T,
      "-W":lambda m,k:-Wm(m,k)}
for name,r in rels.items():
    N=inter(r,samples)
    print("S W = [%s] S : solution dim %d"%(name,len(N)), end="")
    if N:
        # find an orthogonal one? report random combo's singular values spread
        S=sum(rng.normal()*M for M in N); sv=np.linalg.svd(S,compute_uv=False)
        print("  generic sol sing.vals min/max %.3g %.3g"%(sv.min(),sv.max()),end="")
        print("  K in span?" , end=" ")
        A=np.array([M.ravel() for M in N]).T; x,res,_,_=np.linalg.lstsq(A,Kr.ravel(),rcond=None); print(np.linalg.norm(A@x-Kr.ravel())<1e-8,end="")
        x,res,_,_=np.linalg.lstsq(A,Zh.ravel(),rcond=None); print("  Z in span?",np.linalg.norm(A@x-Zh.ravel())<1e-8,end="")
    print()
# K W K^-1 at one sample vs W^T, W(m,-k)^T
m,k=samples[0]; W=Wm(m,k)
print("K W K^-1 - W^T  :",abs(Kr@W@Kr.T-W.T).max()," ; K W K^-1 - W(-m,k)^T:",abs(Kr@W@Kr.T-Wm(-m,k).T).max()," ; Z W Z - W(-m,k):",abs(Zh@W@Zh-Wm(-m,k)).max())
# spectrum: all eigenphases + shell check cos w = cos m cos phi is automatic; list degeneracies at a sample
ev=np.linalg.eigvals(W); print("eigenphases omega (sorted):",np.round(np.sort(np.angle(ev)),4))
# canonical complex structure J(W) from skew part; commutes with W
A=(W-W.T)/2; w,Uu=np.linalg.eigh(-A@A); s=np.sqrt(np.clip(w,0,None)); keep=s>1e-6
J=A@((Uu[:,keep]*(1/s[keep]))@Uu[:,keep].T)
print("J(W): J^2+P:",abs(J@J+((Uu[:,keep])@Uu[:,keep].T)).max()," rank",keep.sum()," [J,W]=",abs(J@W-W@J).max())
# k-dependence of J: compare J at two k
def Jof(m,k):
    W=Wm(m,k); A=(W-W.T)/2; w,Uu=np.linalg.eigh(-A@A); s=np.sqrt(np.clip(w,0,None)); keep=s>1e-6
    return A@((Uu[:,keep]*(1/s[keep]))@Uu[:,keep].T)
print("|J(k1)-J(k2)|:",abs(Jof(.7,KS[0])-Jof(.7,KS[1])).max())
# does K W(m,k) K^-1 relation: K W K^-1 = (c-sK)K U K^-1 ; K U K^-1 = U^T -> =(c-sK)U^T
print("K W K^-1 - (c-sK)U^T:",abs(Kr@W@Kr.T-(np.cos(m)*np.eye(16)-np.sin(m)*Kr)@U0(k).T).max())
