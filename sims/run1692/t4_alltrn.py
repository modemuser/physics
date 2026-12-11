from lib92 import *
np.set_printoptions(precision=6,suppress=True,linewidth=170)
res={}
Xs=np.array([[0,1],[1,0]],complex)
def Gq(a,kind):
    """4x4 generator in psi components for one link-set"""
    G=fl(a)+fr(a) if kind=='b' else fl(a)-frT(a)
    return toq(G)
def spin_total(a,kind,n):  # total spin generator on n link-sets (n=1: 4 dim, n=2: 16 dim)
    g=Gq(a,kind); d=4**n; S=np.zeros((d,d),complex)
    for j in range(n):
        ops=[np.eye(4)]*n; ops=list(ops); ops[j]=g
        M=ops[0]
        for o in ops[1:]: M=np.kron(M,o)
        S+=M
    return S
def make_tick(n,kind,lam,scat):
    d=4**n
    G=[spin_total(a,kind,n) for a in range(3)]
    def A(k):
        M=np.eye(d,dtype=complex)
        for a in range(3): M=expm(1j*lam*k[a]/2*G[a])@M
        return M
    Revn=np.kron(np.array([[0,1],[1,0]]),np.eye(d))
    if scat=='uniform': w=np.ones(2*d)/np.sqrt(2*d); S=2*np.outer(w,w)-np.eye(2*d)
    elif scat=='S8xS4':     # n=2: reflection about uniform on (s,mu) x on nu
        w8=np.ones(8)/np.sqrt(8); S8_=2*np.outer(w8,w8)-np.eye(8)
        u=np.ones(4)/2; S4=2*np.outer(u,u)-np.eye(4)
        S=np.kron(S8_,S4)  # ordering (s,mu,nu)
    elif scat=='S8':        # n=1
        S=S8
    def U(k):
        k=np.asarray(k,float); return Revn@blk_d(A(k),A(-k).conj().T,d)@S
    return U,G,A
def blk_d(A,B,d):
    Z=np.zeros((d,d)); return np.block([[A,Z],[Z,B]])
def bands(U,K=1e-3):
    out={}
    for nm,n in (('z',(0,0,1)),('111',(1,1,1)),('123',(1,2,3)),('110',(1,1,0))):
        n=np.array(n,float); n/=np.linalg.norm(n)
        ph=np.angle(np.linalg.eigvals(U(K*n))); 
        sp=np.where(np.abs(ph)>np.pi/2,np.sign(ph)*np.pi-ph,ph)/K   # speed relative to nearest of 0 or pi
        out[nm]=sp
    return out
def summarize(sp):
    s=np.round(sp,2)
    vals,cnt=np.unique(np.round(np.abs(s),2),return_counts=True)
    return dict(zip(vals.tolist(),cnt.tolist()))
def main():
 for n,kinds in ((1,('b','a')),(2,('b','a'))):
  for kind in kinds:
    lam=1/2**n
    for scat in (('S8',) if n==1 else ('uniform','S8xS4')):
        U,G,A=make_tick(n,kind,lam,scat)
        k=np.array([.3,-.7,1.1]); u=U(k)
        un=np.abs(u@u.conj().T-np.eye(u.shape[0])).max()
        Sx=None
        # T2: S U(-k) S = U(k)^-1 ; need S: rebuild
        d=4**n
        if scat=='uniform': w=np.ones(2*d)/np.sqrt(2*d); Sm=2*np.outer(w,w)-np.eye(2*d)
        elif scat=='S8xS4':
            w8=np.ones(8)/np.sqrt(8); u_=np.ones(4)/2; Sm=np.kron(2*np.outer(w8,w8)-np.eye(8),2*np.outer(u_,u_)-np.eye(4))
        else: Sm=S8
        t2=np.abs(Sm@U(-k)@Sm-np.linalg.inv(U(k))).max()
        b=bands(U)
        print('level',n,kind,'lam',lam,scat,'dim',2*d,'unit',un,'T2',t2)
        for nm in b: print('   ',nm,summarize(b[nm]))
        # helicity along z of the bands at c for k||z : <Jz>, <Jz^2>
        Kz=1e-3*np.array([0,0,1.]); Uz=U(Kz); ev,V=np.linalg.eig(Uz); ph=np.angle(ev)
        Jz=np.kron(np.eye(2),G[2]/2)
        hel=[]
        for i in range(len(ph)):
            sp=ph[i]/1e-3
            if abs(abs(sp)-0.5)<0.02 or abs(abs(np.angle(np.exp(1j*(ph[i]-np.pi))))/1e-3-0.5)<0.02:
                v=V[:,i]/np.linalg.norm(V[:,i]); hel.append((round(float(ph[i]/1e-3),3) if abs(ph[i])<1 else round(float(np.angle(np.exp(1j*(ph[i]-np.pi)))/1e-3),3)+1000*0+0.0,round(float(np.real(v.conj()@Jz@v)),3),round(float(np.real(v.conj()@Jz@Jz@v)),3)))
        print('   bands at speed 1/2 along z (speed, <Jz>, <Jz^2>) :',hel)
        res[f'n{n}_{kind}_{scat}']=dict(unit=float(un),t2=float(t2),summ={nm:summarize(b[nm]) for nm in b},hel=hel)
if __name__=='__main__':
    main(); json.dump(res,open('res4.json','w'),default=str)
