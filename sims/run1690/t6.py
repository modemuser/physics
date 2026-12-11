from lib90 import *
J,info=sector_J(Vst)
Rev2=np.kron(Rev,Rev)
def Vblk(k): return blk(prod_order(k,(0,1,2)),prod_order(k,(2,1,0)))
S64=np.ones((64,64))/32-np.eye(64); S8=np.ones((8,8))/4-np.eye(8)
Jt=[np.kron(J[a],np.eye(8))+np.kron(np.eye(8),J[a]) for a in range(3)]
out=[]
from scipy.linalg import schur
for name,n in [('z',[0,0,1]),('111',[1,1,1]),('123',[1,2,3])]:
    n=u_unit(n)
    for K in [0.05,0.2,0.8]:
        k=K*n/2; T2=np.kron(Vblk(k),Vblk(k)); Jn=sum(n[a]*Jt[a] for a in range(3)); J2=sum(x@x for x in Jt)
        res={}
        for nm,S in [('pairS64',S64),('rigid',np.kron(S8,S8))]:
            M=Rev2@T2@S; T,Z=schur(M,output='complex'); ph=np.angle(np.diag(T))
            # states with Jn expectation ~ -2 or +2 and J2 ~6
            Jd=np.einsum('ij,ji->i',Z.conj().T@Jn@Z,np.eye(64)).real
            # exact: pick eigenvectors that are Jn=-2 pure
            best=[]
            for i in range(64):
                v=Z[:,i]; jn=(v.conj()@Jn@v).real; j2=(v.conj()@J2@v).real
                if abs(abs(jn)-2)<0.05 and abs(j2-6)<0.2: best.append((float(ph[i]),float(jn),float(j2)))
            res[nm]=best
        om=float(omnet(K*n))
        # compare
        r=dict(dir=name,K=K,omega_s_K=om,pairS64_J2_states=res['pairS64'],rigid_J2_states=res['rigid'],
               pairS64_minus_target=[float(min(abs(np.exp(1j*p)-np.exp(1j*t)) for t in (om,-om,np.pi-om,om-np.pi))) for p,_,_ in res['pairS64']])
        out.append(r); print(name,K,'oms',om,'pairS64',[(round(a,6),round(b,2)) for a,b,c in res['pairS64']],'dist to {+-oms, pi-+oms}',r['pairS64_minus_target'],'rigid',[(round(a,6),round(b,2)) for a,b,c in res['rigid']])
json.dump(out,open('res6.json','w'),indent=1)
