from common import *
import json
out={}
# ---- A(i)/B: the two-hand meeting, complex and real
print("T1 real?",abs(np.imag(L96.T1)).max(),"T1 orth",abs(T1@T1.T-np.eye(8)).max())
print("K^2+1",abs(Kr@Kr+np.eye(16)).max(),"K orth",abs(Kr@Kr.T-np.eye(16)).max(),"K antisym",abs(Kr+Kr.T).max(),"X^2-1",abs(Xs@Xs-np.eye(16)).max())
res=[]
for k in KS[:6]:
    U=U0(k)
    r={}
    r['U_orth']=abs(U@U.T-np.eye(16)).max()
    r['XUX-U^T']=abs(Xs@U@Xs-U.T).max()
    r['KUK^-1-U^T']=abs(Kr@U@Kr.T-U.T).max()
    r['[K,U]']=abs(Kr@U-U@Kr).max()
    for m in (0.3,0.9):
        c,s=np.cos(m),np.sin(m)
        WR=(c*np.eye(16)-s*Kr)@U              # real
        WC=(c*np.eye(16)-1j*s*Xs)@U           # complex (Lean form)
        eU=np.linalg.eigvals(U); eWR=np.linalg.eigvals(WR); eWC=np.linalg.eigvals(WC)
        a=np.sort(2*np.cos(np.angle(eWR))); b=np.sort(2*np.cos(np.angle(eWC))); u=np.sort(c*2*np.cos(np.angle(eU)))
        r[f'WR_orth_{m}']=abs(WR@WR.T-np.eye(16)).max()
        r[f'WC_unit_{m}']=abs(WC@WC.conj().T-np.eye(16)).max()
        r[f'cosLaw_real_{m}']=abs(a-u).max()
        r[f'cosLaw_cplx_{m}']=abs(b-u).max()
        r[f'spec_real_vs_cplx_{m}']=abs(a-b).max()
        # split version cosh (real, no i): non-orthogonal
        Wh=(np.cosh(m)*np.eye(16)-np.sinh(m)*Xs)@U
        r[f'sinh_orth_defect_{m}']=abs(Wh@Wh.T-np.eye(16)).max()
    res.append(r)
for key in res[0]: print(f"{key:28s} max over k {max(abs(r[key]) for r in res):.2e}")
out['mass']={key:max(abs(r[key]) for r in res) for key in res[0]}
# ---- B: the space of intertwiners K U(k) = U(k)^T K for all k ; and single hand
def intertw(Vf,n,ks):
    rows=[]
    for k in ks:
        V=Vf(k); # K V - V^T K =0 : vec row-major K: (K V)->kron(I,V^T) ; (V^T K) -> kron(V^T,I)
        rows.append(np.kron(np.eye(n),V.T)-np.kron(V.T,np.eye(n)))
    M=np.vstack(rows); u,s,vh=np.linalg.svd(M); r=(s>1e-9*s[0]).sum()
    return [x.reshape(n,n) for x in vh[r:]]
ks=[rng.uniform(-3,3,3) for _ in range(5)]
I16=intertw(U0,16,ks); IL=intertw(VL,8,ks)
print("single hand intertwiners K V = V^T K, dim:",len(IL))
print("two-hand intertwiners dim:",len(I16))
# classify: symmetric / antisymmetric parts, block structure
Bs=np.array([x.ravel() for x in I16]).T
def inspan(M,B): 
    c,res,_,_=np.linalg.lstsq(B,M.ravel(),rcond=None); return np.linalg.norm(B@c-M.ravel())
print("X in span",inspan(Xs,Bs),"K in span",inspan(Kr,Bs),"block-diagonal elements: ",
      [abs(x[:8,8:]).max()<1e-9 and abs(x[8:,:8]).max()<1e-9 for x in I16])
# project the intertwiner space onto the antisym orthogonal K with K^2=-1: parametrise antisym elements
anti=[ (x-x.T)/2 for x in I16]; sym=[(x+x.T)/2 for x in I16]
Ba=np.array([a.ravel() for a in anti]).T
print("rank of antisym parts",np.linalg.matrix_rank(Ba,1e-9),"rank of sym parts",np.linalg.matrix_rank(np.array([a.ravel() for a in sym]).T,1e-9))
# do the antisymmetric ones stay intertwiners? (K U = U^T K  => K^T U = ... ) check
ok=[]
for a in anti:
    ok.append(max(abs(a@U0(k)-U0(k).T@a).max() for k in ks))
print("antisym parts are intertwiners (resid):",ok)
# candidates in-hand
cands={}
for a,Ra in enumerate(Rr):
    Rb=np.kron(np.eye(2),Ra); cands[f'R_{a}']=np.kron(np.eye(2),Rb)
cands['Reps (fwd/bwd rot in hand)']=np.kron(np.eye(2),np.kron(np.array([[0,-1],[1,0]]),np.eye(4)))
for a in range(3): cands[f'L_{a}']=np.kron(np.eye(4),L3[a])
cands['L_x sym swap']=None
for nm,G in cands.items():
    if G is None: continue
    r=max(abs(G@U0(k)@G.T-U0(k).T).max() for k in ks[:3]); c=max(abs(G@U0(k)-U0(k)@G).max() for k in ks[:3])
    print(f"candidate {nm:30s} G^2+1={abs(G@G+np.eye(16)).max():.1e}  inverts U? resid {r:.2f}  commutes with U? resid {c:.2f}")
    out['cand_'+nm]=[float(r),float(c)]
# quaternionic: Jtot canonical, anticommutation with K
js=[]
for k in KS[:6]:
    JL,sL,rL=canonJ(VL(k)); JR,sR,rR=canonJ(VRh(k)); Jt=np.block([[JL,Z8],[Z8,JR]])
    PL=-JL@JL; PR=-JR@JR; Pt=-Jt@Jt
    anti_=abs(Kr@Jt@Kr.T+Jt).max()      # K J K^-1 = -J on all of the 16 (J=0 on static..)
    mapped=abs(Kr@Jt@Kr.T+Jt)
    js.append((rL,rR,abs(Kr@Jt@Kr.T+Jt).max(), abs(Kr@Pt@Kr.T-Pt).max()))
print("rank of J_L,J_R, |K J K^-1 + J|, |K P K^-1 - P| :",js)
out['J_K']=[list(map(float,x)) for x in js]
json.dump(out,open('tA_results.json','w'),indent=1,default=float)
