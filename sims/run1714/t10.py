from lib14 import *
rng=np.random.default_rng(10); out={}
k=rng.uniform(-3,3,3); x,y,z=np.cos(k)
D=blockD(k); Bm=D[:4,:4]; Am=D[4:,4:]
# r=4 tick: V = -Rev D  (coin d=0). Re(pq)
Sd0=-np.eye(8)  # S' = -1 everywhere
V=tick(k,Sd0); ph=phases(V)
cosPhi=(x*y*z)  # to be replaced by the sympy result; compute from matrices instead:
Vsq=V@V; out['r=4 (-Rev D) phases']=np.round(ph,5).tolist()
out['Re tr(BA)/4 (=cos Phi)']=float(np.trace(Bm@Am)/4)
# P_- ranks
for r,(nm) in enumerate(['r=0 (quaternionic line, d=4)','r=1 (3-dim real coin)','r=2 (complex line)','r=3 (V*)','r=4 (no coin)']): pass
def Pminus_plane(vs):
    # projector onto span{(v,v)/sqrt2}
    P=np.zeros((8,8))
    for v in vs: w=np.r_[v,v]/np.sqrt(2); P+=np.outer(w,w)
    return P
# triplet of V*: v orthogonal to u: u e for e in {i,j,k} (u*e quaternion product)
trip=[Q(U0,E4[a]) for a in (1,2,3)]
for r in range(0,5):
    if r<4: P=Pminus_plane(trip[:r])
    else: P=Pminus_plane(trip)+np.outer(np.r_[U0,U0],np.r_[U0,U0])/2
    V=np.block([[Astar(-k).T,np.zeros((4,4))],[np.zeros((4,4)),Astar(k)]])@(np.eye(8)-2*P)
    out['r=%d meeting: orth'%r]=float(abs(V@V.T-np.eye(8)).max())
    out['r=%d phases'%r]=np.round(phases(V),4).tolist()
# check r=3 == V*, r=2 with plane (u e_j, u e_k) == V'_n with n'' = ? 
V3=np.block([[Astar(-k).T,np.zeros((4,4))],[np.zeros((4,4)),Astar(k)]])@(np.eye(8)-2*Pminus_plane(trip)); out['r=3 vs V* err']=float(abs(V3-Vstar(k)).max())
# plane P_-^(2) = (u C_n)^perp in triplet; for n_orig = x : R_x u = u i: orth complement in triplet = {u j, u k}
V2=np.block([[Astar(-k).T,np.zeros((4,4))],[np.zeros((4,4)),Astar(k)]])@(np.eye(8)-2*Pminus_plane([trip[1],trip[2]]))
out['r=2 with plane (uj,uk) vs V\'_(n_orig=x) err']=float(abs(V2-tick(k,coin(np.array([1.,0,0]),u=U0))).max())
# (i) event of two with NOT: EZ = (1+J_ev)/sqrt2 on each pair (f_i,b_i)
s2=np.array([[0,-1],[1,0.]]); J_ev=np.kron(s2,np.eye(4)); Z=np.kron(np.diag([1,-1.]),np.eye(4)); Eh=np.kron(np.array([[1,1],[1,-1]])/np.sqrt(2),np.eye(4))
out['(EZ)^2 = J_ev err']=float(abs((Eh@Z)@(Eh@Z)-J_ev).max())
w=np.r_[U0,U0]/np.sqrt(2)
out['EZ w = (0,u)? err']=float(abs(Eh@Z@w-np.r_[np.zeros(4),U0]).max())
for nm,S in [('V*',coin(None,u=U0)),("V'_x",coin(np.array([1.,0,0]),u=U0))]:
    V=tick(k,S); out['[J_ev,Rev] anticommutes? |J Rev + Rev J|']=float(abs(J_ev@Rv+Rv@J_ev).max())
    out['[J_ev,%s]'%nm]=float(abs(J_ev@V-V@J_ev).max()); out['J_ev V %s J_ev^-1 vs V^-1 err'%nm]=float(abs(J_ev@V@J_ev.T-V.T).max())
# principal angles between plane span{w,J_ev w} and span{w,R_n w}
pl_E=np.c_[w,J_ev@w]; pl_C=np.c_[w,np.kron(np.eye(2),Rn(np.array([1.,0,0])))@w]
sv=np.linalg.svd(pl_E.T@pl_C,compute_uv=False); out['principal angles (deg) event plane vs complex line']=np.round(np.degrees(np.arccos(np.clip(sv,0,1))),4).tolist()
# tick built from the event plane coin: S_E = 2(1 x uu^T)-1
SE=np.kron(np.eye(2),2*np.outer(U0,U0)-np.eye(4)); VE=tick(k,SE)
out['event-plane coin tick: phases']=np.round(phases(VE),5).tolist()
import json as _j
def commutant_dim(Uf):
    ks=[rng.uniform(-3,3,3) for _ in range(6)]; I=np.eye(8)
    M=np.vstack([np.kron(I,Uf(kk).T)-np.kron(Uf(kk),I) for kk in ks]); s=np.linalg.svd(M,compute_uv=False); return int((s<1e-9*s[0]).sum())+max(0,64-len(s))
out['event-plane coin tick: real commutant dim']=commutant_dim(lambda kk: tick(kk,SE))
out['event-plane coin tick: complex structure J (J^2=-1) exists? commutant dim even>=2 means maybe']=None
# does event-plane tick equal two decoupled-then-swapped real-line walkers: eigen phases vs V*
json=_j; json.dump(out,open('t10_results.json','w'),indent=1,default=float)
for a,b in out.items(): print(a,':',b)
