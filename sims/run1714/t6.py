# Part C(i): mass meeting
from lib14 import *
import json, scipy.linalg as sl
rng=np.random.default_rng(6); out={}; one=np.array([1.,0,0,0])
Ll=[Lx,Ly,Lz]
def Fr(a,k,right): 
    G=(Rr if right else Ll)[a]; return np.cos(k/2)*np.eye(4)-np.sin(k/2)*G
def A_gen(k,right): return Fr(2,k[2],right)@Fr(1,k[1],right)@Fr(0,k[0],right)
def VR(k,S,right=True):
    k=np.asarray(k,float); A=A_gen(k,right); B=A_gen(-k,right).T
    D=np.zeros((8,8)); D[:4,:4]=A; D[4:,4:]=B; return Rv@D@S
def coinR(n=None):
    w=np.r_[U0,U0]/np.sqrt(2); vecs=[w]
    if n is not None:
        n=np.asarray(n,float)/np.linalg.norm(n); Ln=sum(n[a]*Ll[a] for a in range(3)); vecs.append(np.kron(np.eye(2),Ln)@w)
    return 2*sum(np.outer(v,v) for v in vecs)-np.eye(8)
# (1) reversal-law X on the pair (V'(k), V'(-k)) with the SAME coin
def test_pair_reversal(S,label):
    k=rng.uniform(-2,2,3); V1=tick(k,S); V2=tick(-k,S)
    Z=np.zeros((8,8)); U0m=np.block([[V1,Z],[Z,V2]]); X=np.block([[Z,S],[S,Z]])
    r=dict(X_involution=float(abs(X@X-np.eye(16)).max()), X_inverts=float(abs(X@U0m@X-np.linalg.inv(U0m)).max()))
    mm=0.37; Um=(np.cos(mm)*np.eye(16)-np.sin(mm)*X@np.eye(16)*0)  # placeholder
    # M = cos m - i sin m X (complex); U_m = M U0
    M=np.cos(mm)*np.eye(16)-1j*np.sin(mm)*X; W=M@U0m
    om=np.angle(np.linalg.eigvals(W)); phi=np.angle(np.linalg.eigvals(U0m))
    # every omega must satisfy cos w = cos m cos phi for some phi
    err=max(min(abs(np.cos(w)-np.cos(mm)*np.cos(phi))) for w in om)
    r['mass law: max_w min_phi |cos w - cos m cos phi|']=float(err); r['unitary']=float(abs(W@W.conj().T-np.eye(16)).max())
    out['C1 reversal pair '+label]=r
test_pair_reversal(coin(None,u=U0),'V* (real coin)')
test_pair_reversal(coin(np.array([1.,0,0]),u=U0),"V'_x")
test_pair_reversal(coin(np.array([.3,-.5,.8]),u=U0),"V'_n generic")
# (2) the two-hand pair: V_L (left turns) with V_R (right turns): intertwiner W: V_R(k) W = W V_L(k)^T
def solve_W(S_L,S_R,nks=6,tol=1e-8):
    ks=[rng.uniform(-3,3,3) for _ in range(nks)]; rows=[]; I=np.eye(8)
    for k in ks:
        VL=tick(k,S_L); VRk=VR(k,S_R)
        # vec row-major: VR W -> kron(VR,I) ; W VL^T -> kron(I, VL)
        rows.append(np.kron(VRk,I)-np.kron(I,VL))
    M=np.vstack(rows); u,s,vh=np.linalg.svd(M); r=(s>tol*s[0]).sum(); return [v.reshape(8,8) for v in vh[r:]],s[-4:]
for label,SL,SR in [('V* real coin both',coin(None,u=U0),coinR(None)),("complex coins (R_x on L hand, L_x on R hand)",coin(np.array([1.,0,0]),u=U0),coinR(np.array([1.,0,0]))),("complex coins n=(.3,-.5,.8)",coin(np.array([.3,-.5,.8]),u=U0),coinR(np.array([.3,-.5,.8])))]:
    N,sv=solve_W(SL,SR)
    r=dict(null_dim=len(N),smallest_sv=[float(x) for x in sv])
    if N:
        # best orthogonal element: polar of first
        Wm=N[0]; Uu,s_,Vh=np.linalg.svd(Wm); Wo=Uu@Vh; r['sing values of W']=np.round(s_,4).tolist()
        # check intertwiner after polar when W~ proportional to orthogonal
        for k in [rng.uniform(-3,3,3) for _ in range(3)]:
            pass
        r['polar W intertwines err']=float(max(abs(VR(k,SR)@Wo-Wo@tick(k,SL).T).max() for k in [rng.uniform(-3,3,3) for _ in range(5)]))
        Z=np.zeros((8,8)); X=np.block([[Z,Wo.T],[Wo,Z]])
        U0m=lambda k: np.block([[tick(k,SL),Z],[Z,VR(k,SR)]])
        r['X inv err']=float(max(abs(X@U0m(k)@X-np.linalg.inv(U0m(k))).max() for k in [rng.uniform(-3,3,3) for _ in range(3)]))
        if r['polar W intertwines err']<1e-8:
            mm=0.37; M=np.cos(mm)*np.eye(16)-1j*np.sin(mm)*X; k=rng.uniform(-2,2,3); W=M@U0m(k)
            om=np.angle(np.linalg.eigvals(W)); phi=np.angle(np.linalg.eigvals(U0m(k)))
            r['mass law err']=float(max(min(abs(np.cos(w)-np.cos(mm)*np.cos(phi))) for w in om))
    out['C1 two-hand pair '+label]=r
json.dump(out,open('t6_results.json','w'),indent=1,default=float)
for a,b in out.items(): print(a,':',b)
