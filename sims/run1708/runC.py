# lead (not a result): V' = Rev D(k) (2P - 1), P = projector onto the J-complex line of the coin vector, J = right multiplication by e_x
import sys; sys.path.insert(0,'<local-path>')
from lib8 import *
Q=lambda p,q: np.array([p[0]*q[0]-p[1]*q[1]-p[2]*q[2]-p[3]*q[3], p[0]*q[1]+p[1]*q[0]+p[2]*q[3]-p[3]*q[2], p[0]*q[2]-p[1]*q[3]+p[2]*q[0]+p[3]*q[1], p[0]*q[3]+p[1]*q[2]-p[2]*q[1]+p[3]*q[0]])
Rr=[np.array([Q(np.eye(4)[i],np.eye(4)[a+1]) for i in range(4)]).T for a in range(3)]
J=np.kron(np.eye(2),Rr[0])
u=np.ones(4)/2; w=np.r_[u,u]/np.sqrt(2); Jw=J@w
P=np.outer(w,w)+np.outer(Jw,Jw); Sp=2*P-np.eye(8)
def Vp(k):
    k=np.asarray(k,float); A=Astar(k); B=Astar(-k).T
    D=np.zeros((8,8)); D[:4,:4]=A; D[4:,4:]=B; return Rv@D@Sp
rng=np.random.default_rng(3)
out={}
k=rng.uniform(-1,1,3); V=Vp(k)
out['orth']=float(np.abs(V@V.T-np.eye(8)).max()); out['[J,V]']=float(np.abs(J@V-V@J).max())
out['reversal law S V(-k) S V(k)=1']=float(np.abs(Sp@Vp(-k)@Sp@V-np.eye(8)).max())
out['Jw.w']=float(w@Jw)
p=np.sort(np.angle(np.linalg.eigvals(V))); out['phases']=np.round(p,5).tolist()
ph=lambda k:np.sort(np.angle(np.linalg.eigvals(Vp(k))))
out['phases_k0']=np.round(ph(np.zeros(3)),5).tolist()
out['k0_eig_mult']={'+1':int((abs(np.linalg.eigvals(Vp(np.zeros(3)))-1)<1e-8).sum()),'-1':int((abs(np.linalg.eigvals(Vp(np.zeros(3)))+1)<1e-8).sum())}
# speeds along several directions
sp=[]
for d in [(1,0,0),(0,0,1),(1,1,0),(1,1,1),(1,2,3)]:
    d=np.array(d,float); d/=np.linalg.norm(d); h=1e-4
    q=ph(h*d); sp.append(np.round(np.sort(np.minimum(abs(q),np.pi-abs(q)))/h,4).tolist())
out['band speeds (min dist to 0,pi)/|k| per direction']=sp
# complex form: right-C structure, basis (x, Jx): V' = a + bJ -> 4x4 complex
# choose complex basis: R^8 = C^4 with i := J. Build via eigenbasis of J.
wJ,VJ=np.linalg.eig(J); idx=[i for i in range(8) if wJ[i].imag>0.5]; Bc=VJ[:,idx]   # 8x4 complex, J Bc = i Bc
# real-linear map to complex: x -> Bc^dagger x (since the 4 columns of Bc, with conjugates, span C^8)
Bc=Bc/np.linalg.norm(Bc,axis=0)
Vc=Bc.conj().T@V@Bc*1.0
out['complex 4x4 unitary err']=float(np.abs(Vc.conj().T@Vc-np.eye(4)).max())
out['complex 4x4 phases']=np.round(np.sort(np.angle(np.linalg.eigvals(Vc))),5).tolist()
# static bands: count phases within 1e-6 of 0 or pi at generic k
out['static_bands at generic k']=int(((abs(p)<1e-6)|(abs(abs(p)-np.pi)<1e-6)).sum())
print(json.dumps(out,indent=1)) if (json:=__import__('json')) else 0
json.dump(out,open('<local-path>','w'),indent=1)
