from common import *
import json
out={}
Sg=np.kron(np.eye(2),S8)       # S8 on each hand
# 1. quaternion structure J_tot, K
rows=[]
for k in KS[:6]:
    JL,_,rL=canonJ(VL(k)); JR,_,rR=canonJ(VRh(k)); Jt=np.block([[JL,Z8],[Z8,JR]]); Pt=-Jt@Jt
    r=dict(rank=int(rL+rR),KJKinv_plus_J=abs(Kr@Jt@Kr.T+Jt).max(),JKJK_plus_P=abs(Jt@Kr@Jt@Kr+Pt).max(),
           K_preserves_moving=abs(Kr@Pt@Kr.T-Pt).max(), JR_vs_T2JL_minus_k=abs(JR-T2@canonJ(VL(-np.array(k)))[0]@T2.T).max())
    rows.append(r)
for key in rows[0]: print(f"{key:24s}",max(abs(r[key]) for r in rows))
out['quat']={key:float(max(abs(r[key]) for r in rows)) for key in rows[0]}
# small k: J_R vs Rev khat.R ; J_L vs Rev khat.L
for kh in ([0,0,1.],[1,1,1.],[1,2,3.]):
    kh=np.array(kh)/np.linalg.norm(kh); lam=1e-3
    JR,_,_=canonJ(VRh(lam*kh)); Pm=-JR@JR
    C=Rv@np.kron(np.eye(2),sum(kh[a]*Rr[a] for a in range(3))); print("J_R vs Rev khat.R",np.round(kh,2),np.linalg.norm(JR-Pm@C@Pm)/np.linalg.norm(JR))
    Cl=Rv@np.kron(np.eye(2),sum(kh[a]*L3[a] for a in range(3)));print("   J_R vs Rev khat.L",np.linalg.norm(JR-Pm@Cl@Pm)/np.linalg.norm(JR))
# 2. charge: equal k shift on both hands keeps K inversion; opposite shift breaks it
qA=np.array([0.4,-0.2,0.7])
def Uq(k,qa,qb): return np.block([[VL(k-qa),Z8],[Z8,VRh(k-qb)]])
k=KS[1]
print("equal charges |K U K^-1 - U^T|",abs(Kr@Uq(k,qA,qA)@Kr.T-Uq(k,qA,qA).T).max(),"opposite",abs(Kr@Uq(k,qA,-qA)@Kr.T-Uq(k,qA,-qA).T).max())
out['charge']=[float(abs(Kr@Uq(k,qA,qA)@Kr.T-Uq(k,qA,qA).T).max()),float(abs(Kr@Uq(k,qA,-qA)@Kr.T-Uq(k,qA,-qA).T).max())]
# 3. position-space reality: V(-k) vs V(k); reversal law; Majorana-type structure on the pair
d=[abs(VL(-k)-VL(k)).max() for k in KS[:4]]; print("|V(-k)-V(k)|",d)
rv=[abs(VL(-k)-S8@VL(k).T@S8).max() for k in KS[:4]]; print("reversal |V(-k)-S8 V^T S8|",rv)
rvR=[abs(VRh(-k)-S8@VRh(k).T@S8).max() for k in KS[:4]]; print("reversal hand R",rvR)
Sig=Sg@Kr
print("Sigma=S K: Sigma U(k) Sigma^-1 vs U(-k):",max(abs(Sig@U0(k)@np.linalg.inv(Sig)-U0(-k)).max() for k in KS[:4]),"Sigma^2+1:",abs(Sig@Sig+np.eye(16)).max(),"Sigma^2-1:",abs(Sig@Sig-np.eye(16)).max(),"[S,K]:",abs(Sg@Kr-Kr@Sg).max())
Sig2=Sg@Xs
print("with X: Sigma^2-1:",abs(Sig2@Sig2-np.eye(16)).max(),"Sigma^2+1",abs(Sig2@Sig2+np.eye(16)).max(), "[S,X]",abs(Sg@Xs-Xs@Sg).max())
out['pos_real']=dict(Vmk_minus_Vk=float(max(d)),reversal=float(max(rv)),reversalR=float(max(rvR)),SK_comm=float(abs(Sg@Kr-Kr@Sg).max()))
# 4. family: real 6x6 vs Hermitian 3x3; real ring
P=np.roll(np.eye(3),1,axis=0)
def Mc(dl): u=np.exp(1j*dl); return np.eye(3)+(u*P+np.conj(u)*P.T)/np.sqrt(2)
def Mr(dl):
    Rt=lambda a: np.array([[np.cos(a),-np.sin(a)],[np.sin(a),np.cos(a)]])
    return np.eye(6)+(np.kron(P,Rt(dl))+np.kron(P.T,Rt(-dl)))/np.sqrt(2)
for dl in (0.0,2/9,0.7):
    ec=np.sort(np.linalg.eigvalsh(Mc(dl))); er=np.sort(np.linalg.eigvalsh(Mr(dl)))
    pred=np.sort(1+np.sqrt(2)*np.cos(dl+2*np.pi*np.arange(3)/3))
    J=np.kron(np.eye(3),np.array([[0,-1],[1,0]]))
    print(f"delta {dl:.4f} |er(6) - doubled ec| {abs(er-np.repeat(ec,2)).max():.1e}  |ec-pred| {abs(ec-pred).max():.1e}  [J,Mr] {abs(J@Mr(dl)-Mr(dl)@J).max():.1e}")
q=7; N=3*q; S=np.roll(np.eye(N),1,axis=0); MN=np.eye(N)+(S+S.T)/np.sqrt(2); eN=np.sort(np.linalg.eigvalsh(MN))
for j0 in (0,1,3):
    dl=2*np.pi*j0/N; ec=np.sort(np.linalg.eigvalsh(Mc(dl)))
    # each eigenvalue of Mc must occur in eN
    print("ring N=21 j0",j0,"delta",round(dl,4),"max dist of Brannen triple from ring spectrum",max(min(abs(eN-x)) for x in ec))
# 5. Bell with real two-rebit
Zp=np.array([[1,0],[0,-1.]]); Xp=np.array([[0,1],[1,0.]]); I2=np.eye(2)
phi=np.array([1,0,0,1.])/np.sqrt(2)
A=lambda a: np.cos(2*a)*Zp+np.sin(2*a)*Xp
E=lambda a,b: phi@np.kron(A(a),A(b))@phi
a,a2,b,b2=0,np.pi/4,np.pi/8,-np.pi/8
S=E(a,b)+E(a,b2)+E(a2,b)-E(a2,b2); print("real rebit CHSH",S,"E(a,b)-cos2(a-b)",E(0.3,1.1)-np.cos(2*(0.3-1.1)))
out['bell_real']=float(S)
# real singlet-like from tick: R^4 = H: involutions L_a R_b symmetric; their commutation (a rebit pair)
LR=[[L3[a]@np.kron(np.eye(1),Rr[b]) for b in range(3)] for a in range(3)]
Lh=[l[:4,:4] if False else l for l in L3]
print("L_a R_b symmetric involution?",[ (abs(Lh[a]@Rr[b]-(Lh[a]@Rr[b]).T).max()<1e-12, abs((Lh[a]@Rr[b])@(Lh[a]@Rr[b])-np.eye(4)).max()<1e-12) for a in range(3) for b in range(3)][:3])
# 6. Born/norm: V orthogonal -> real norm conserved; a 'complex amplitude' is a real 2-vector
psi=rng.normal(size=8); print("norm kept by V*:",abs(np.linalg.norm(VL(KS[0])@psi)-np.linalg.norm(psi)))
json.dump(out,open('tD_results.json','w'),default=float,indent=1)
