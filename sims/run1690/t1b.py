from lib90 import *
J,info=sector_J(Vst)
Rev2=np.kron(Rev,Rev)
def Vblk(k): return blk(prod_order(k,(0,1,2)),prod_order(k,(2,1,0)))
S8=np.ones((8,8))/4-np.eye(8); S64=np.ones((64,64))/32-np.eye(64)
Sb,Ab=sym_basis(8)
Jt=[np.kron(J[a],np.eye(8))+np.kron(np.eye(8),J[a]) for a in range(3)]
out={}
def cluster(M,Jn,J2,K,center,half=0.12):
    w,V=np.linalg.eig(M)
    # make unitary-orthonormal via Schur
    from scipy.linalg import schur
    T,Z=schur(M,output='complex'); ev=np.diag(T)
    ph=np.angle(ev)
    d=np.abs(np.exp(1j*ph)-np.exp(1j*center))
    sel=np.where(d<half*K)[0]
    if len(sel)==0: return dict(n=0)
    Q=Z[:,sel]
    Mj=Q.conj().T@Jn@Q; Mj=(Mj+Mj.conj().T)/2
    wv,v=np.linalg.eigh(Mj)
    st=Q@v
    j2=[float((st[:,i].conj()@J2@st[:,i]).real) for i in range(len(wv))]
    return dict(n=int(len(sel)),Jn=[round(float(x),3) for x in wv],J2=[round(x,2) for x in j2],phase_over_K=sorted(set(np.round(ph[sel]/K,4))),
                spread_vs_omega_s=float(np.max(np.abs(ph[sel]-ph[sel].mean()))))
for name,n in [('z',[0,0,1]),('111',[1,1,1]),('123',[1,2,3])]:
    n=u_unit(n)
    for K in [0.05,0.2]:
        k=K*n/2
        Jn_=sum(n[a]*Jt[a] for a in range(3)); J2_=sum(x@x for x in Jt)
        T2=np.kron(Vblk(k),Vblk(k)); om=float(omnet(K*n))
        r={'omega_s_K_over_K':om/K}
        for nm,S in [('rigid S8xS8',np.kron(S8,S8)),('pair S64',S64)]:
            M=Rev2@T2@S
            r[nm+' at +c']=cluster(M,Jn_,J2_,K,0.5*K)
            r[nm+' at -c']=cluster(M,Jn_,J2_,K,-0.5*K)
            r[nm+' at pi-c']=cluster(M,Jn_,J2_,K,np.pi-0.5*K)
            r[nm+' at pi+c']=cluster(M,Jn_,J2_,K,np.pi+0.5*K)
        # Sym / Alt restrictions of the S64 pair
        for nm,B in [('Sym',Sb),('Alt',Ab)]:
            M=B.T@(Rev2@T2@S64)@B
            Jn_b=B.T@Jn_@B; J2_b=B.T@J2_@B
            r['pair S64 '+nm+' at +c']=cluster(M,Jn_b,J2_b,K,0.5*K)
            r['pair S64 '+nm+' at pi-c']=cluster(M,Jn_b,J2_b,K,np.pi-0.5*K)
        out['%s_K%g'%(name,K)]=r
        print(name,K)
        for kk,v in r.items(): print('  ',kk,v)
json.dump(out,open('res1b.json','w'),indent=1,default=float)
