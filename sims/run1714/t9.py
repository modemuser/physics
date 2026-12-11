from lib14 import *
import json
rng=np.random.default_rng(9); out={}
def commutant(Uf,nk=6,tol=1e-9):
    ks=[rng.uniform(-3,3,3) for _ in range(nk)]; I=np.eye(8)
    M=np.vstack([np.kron(I,Uf(k).T)-np.kron(Uf(k),I) for k in ks])   # J V - V J: vec(JV)=kron(I,V^T), vec(VJ)=kron(V,I)
    u,s,vh=np.linalg.svd(M); r=(s>tol*s[0]).sum(); return vh[r:],s
for nm,S in [('V* real line',coin(None,u=U0)),("V'_x (u orig)",coin(np.array([1.,0,0]),u=U0)),("V' generic n",coin(np.array([.3,-.5,.8]),u=U0)),('quaternionic line (diag(B,A))',coin(quat=True)),('quaternionic coin 3-dim real',None)]:
    if S is None: continue
    N,s=commutant(lambda k,S=S: tick(k,S)); out['commutant real dim: '+nm]=len(N)
# for complex tick: which block-phase generators commute? J_n (both blocks) vs J_f only, J_b only, opposite signs
n=np.array([1.,0,0]); Rn_=Rn(n); S=coin(n,u=U0); k=rng.uniform(-2,2,3); V=tick(k,S)
Jboth=np.kron(np.eye(2),Rn_); Jf=np.kron(np.diag([1,0]),Rn_); Jfb=np.kron(np.diag([1,-1]),Rn_)
out['[J_both,V]']=float(abs(Jboth@V-V@Jboth).max()); out['[J_f only,V]']=float(abs(Jf@V-V@Jf).max()); out['[J_f - J_b,V]']=float(abs(Jfb@V-V@Jfb).max())
# other right turns on the complex tick
for m,nm_ in [((0,1,0),'R_y'),((0,0,1),'R_z')]:
    Jm=np.kron(np.eye(2),Rn(m)); out['[%s,V\'_x]'%nm_]=float(abs(Jm@V-V@Jm).max())
# U(1) phase on all links with position-dependent phases would need real-space hops; k-space: constant phase = J
# charge conjugation: complex spectrum symmetric? Is spec(V_c(k)) = conj spec(V_c(-k))?
Vc_k=Vc(k,S,n); Vc_mk=Vc(-k,S,n)
a=np.sort(np.angle(np.linalg.eigvals(Vc_k))); b=np.sort(np.angle(np.linalg.eigvals(Vc_mk)))
out['complex phases at k']=np.round(a,5).tolist(); out['complex phases at -k']=np.round(b,5).tolist()
out['complex phases at k negated sorted']=np.round(np.sort(-a),5).tolist()
# eigenvalue count: charge of real band: number of real-8 phases that belong to J=+i sector
# Right-multiplication U(1) charge of each band; trace of Vc
out['tr Vc = 2C - 2i n.g check']=None
json.dump(out,open('t9_results.json','w'),indent=1,default=float)
for a_,b_ in out.items(): print(a_,':',b_)
