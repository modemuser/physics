from common import *
import json
res={}
# A(i) Rev S8 = 1-2Pminus
M=Rv@S8
res['RevS8_vs_1-2Pminus']=float(abs(M-(I8-2*Pminus)).max())
res['rank_Pminus']=int(round(np.trace(Pminus)))
# span: vectors (v,v) with v in u*ImH, i.e. v.u=0
# eigen of M: -1 on triplet, +1 on the other 5
ev=np.sort(np.linalg.eigvalsh(M)); res['eig_RevS8']=ev.tolist()
# sectors: sym: Rev=+1 (4: u + triplet), antisym Rev=-1 (4)
# check P_minus range = {(v,v): v perp u}
Bt=[]
for a in range(3):
    h=np.zeros(4); h[a+1]=1
    # u*e_a (left mult by u then e_a): quaternion product u e_a
    v=Q(U0,np.eye(4)[a+1]); Bt.append(np.r_[v,v]/np.sqrt(2))
Pt=Pproj(Bt); res['Pminus_eq_triplet_u*ImH']=float(abs(Pt-Pminus).max())
res['u_dot_triplet']=float(max(abs(np.dot(U0,np.array(b[:4])*np.sqrt(2))) for b in Bt))
# S8 and Rev on sectors
for name,vec in [('w(sym scalar)',w0),("w'(antisym scalar)",wp)]+[('triplet_sym%d'%a,Bt[a]) for a in range(3)]+[('triplet_anti%d'%a,np.r_[Bt[a][:4],-Bt[a][4:]]) for a in range(3)]:
    res['Rev*S8 on '+name]=float(vec@M@vec)
# A(ii) rank-2: P_n = Pminus - |t_n><t_n|; coin S'=2Pcoin-1 ; check R_n restricted to range P
def tn_vec(n):
    n=np.asarray(n,float)/np.linalg.norm(n)
    v=sum(n[a]*Q(U0,np.eye(4)[a+1]) for a in range(3)); return np.r_[v,v]/np.sqrt(2)
out={}
for n in [(1,0,0),(0,1,0),(0,0,1),(1,2,3)]:
    # Which triplet direction is left out for coin plane span{w, R_n w}? R_n w =(u n,u n)/sqrt2 -> right product
    Rw=np.kron(np.eye(2),Rn(n))@w0
    Pc=Pproj([w0,Rw]); S1=2*Pc-I8
    P2=0.5*(I8-Rv@S1)       # meeting 1-2P2 = Rev S'
    chk=abs(Rv@S1-(I8-2*P2)).max()
    rk=int(round(np.trace(P2)))
    R8=np.kron(np.eye(2),Rn(n))
    # restrict R8 to range P2
    u_,s_,vh=np.linalg.svd(P2); B=u_[:,:rk]
    Rr_=B.T@R8@B; M2=B.T@(I8-2*P2)@B
    out[str(n)]=dict(rank=rk,P2_is_projector=float(abs(P2@P2-P2).max()),
       invariant=float(abs(R8@B-B@Rr_).max()),Rn2_minus_meeting=float(abs(Rr_@Rr_-M2).max()),
       Rn_skew=float(abs(Rr_+Rr_.T).max()), meeting_is_minus1=float(abs(M2+np.eye(rk)).max()),
       P2_in_sym=float(abs(Rv@P2-P2).max()), P2_eq_Pminus_minus_tn=None)
    # which n-direction of the triplet is removed
    Pd=Pminus-P2; out[str(n)]['removed_rank']=int(round(np.trace(Pd)))
    # removed vector = R_n applied? compute
    ww,vv=np.linalg.eigh(Pd); t=vv[:,-1]
    out[str(n)]['removed_vec_in_triplet_dir']=[float(np.dot(t,b)) for b in Bt]
res['rank2']=out
# commutant of V'_n: J^2=-1 solutions
V1=lambda k: tick(k,coin((1,0,0)))
C=commutant(V1,KS); res['commutant_dim_Vprime_x']=len(C)
# symmetric/antisym parts
# general J=a*1+b*Rn: check basis
R8x=np.kron(np.eye(2),Rn((1,0,0)))
res['R_n in commutant']=float(max(abs(R8x@V1(k)-V1(k)@R8x).max() for k in KS))
# any J commuting with tick and with J^2=-1 : J=a+bR -> a=0,b=+-1
# express commutant basis in {1,R}: project
Bm=np.array([x.ravel() for x in C]); 
def inspan(X): 
    c,res_,_,_=np.linalg.lstsq(Bm.T,X.ravel(),rcond=None); return float(np.linalg.norm(Bm.T@c-X.ravel()))
res['1 in commutant span']=inspan(I8); res['R8x in commutant span']=inspan(R8x)
# 2x2 roots of -1: family
res['note_2x2']='real J with J^2=-1 on R^2: [[a,b],[c,-a]], a^2+bc=-1 : 2-parameter family; orthogonal ones: +-rot90'
# check commutant of V' with only the restricted info: all J commuting with V'(k) with J^2=-1 -> +-R
# V* (rank 3): commutant dim
Vs=lambda k: Vstar(k)
res['commutant_dim_Vstar']=len(commutant(Vs,KS))
json.dump(res,open('tA1_results.json','w'),indent=1)
for k,v in res.items(): print(k,v)
