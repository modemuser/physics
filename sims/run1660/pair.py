import sys, json, os; sys.path.insert(0,'<local-path>')
os.environ.setdefault('OMP_NUM_THREADS','2')
from lib60 import *
def tick_fac(psi,g,conj):
    """psi (8,N,R): tick of one factor along axis 1 (positions), components axis 0"""
    PP,PM=projs(g,conj)
    u=np.tensordot(S8c,psi,axes=(1,0))
    f=u[:4]; b=u[4:]
    def F(x): 
        p=np.tensordot(PP,x,axes=(1,0)); m=np.tensordot(PM,x,axes=(1,0))
        return np.roll(p,1,axis=1)+np.roll(m,-1,axis=1)
    return np.concatenate([F(b),F(f)],axis=0)    # Rev swaps blocks: out=[b-block, f-block]
def pair_free(Psi,N):
    # Psi (c1,x1,c2,x2)
    P=Psi.reshape(8,N,8*N); P=tick_fac(P,'L',False).reshape(8,N,8,N)
    Q=np.transpose(P,(2,3,0,1)).reshape(8,N,8*N)       # (c2,x2,c1,x1)
    Q=tick_fac(Q,'R',True).reshape(8,N,8,N)
    return np.transpose(Q,(2,3,0,1)).copy()
def packet_copy(N,x0,k0,s,g,sign):
    """one-copy 8-comp packet of V_g (free), gaussian std s cubes, centre x0 cubes, central k0, band phase = sign*omega (omega=|k|/2 on axis)"""
    jj=np.fft.fftfreq(N,1.0/N); kk=4*np.pi*jj/N
    w=np.exp(-s**2*(kk-k0)**2); sel=np.where(w>1e-5)[0]
    V=VL if g=='L' else VR
    def vec(k,ref=None):
        ev,vecs=np.linalg.eig(V(np.array([k,0,0.]))); tgt=sign*abs(k)/2
        idx=[i for i in range(8) if abs(np.exp(1j*np.angle(ev[i]))-np.exp(1j*tgt))<1e-6]
        Q,_=np.linalg.qr(vecs[:,idx]); return Q@Q.conj().T
    P0=vec(k0); ref=P0@np.ones(8)/np.sqrt(8); ref/=np.linalg.norm(ref)
    C=np.zeros((8,N),complex)
    for j in sel:
        k=kk[j]; v=vec(k)@ref; v=v/np.linalg.norm(v)*np.exp(-1j*np.angle(np.vdot(ref,v)))
        C[:,j]=w[j]*v*np.exp(-1j*k*x0)
    psi=np.fft.ifft(C,axis=1)*N; return psi/np.sqrt((abs(psi)**2).sum())
def make_pair(N,x1,x2,p1,p2,s):
    """L particle (positive energy, momentum p1>0) x antiparticle of R (momentum p2>0): conj of R packet with momentum -p2 and phase +omega"""
    psiL=packet_copy(N,x1,p1,s,'L',-1)
    chi=packet_copy(N,x2,-p2,s,'R',+1)
    Rb=np.conj(chi)
    return np.einsum('ax,by->axby',psiL,Rb)
def meeting(Psi,a,b,m,A):
    P=Psi[:,a:b,:,a:b]
    SP=np.transpose(P,(2,3,0,1))
    Ai=np.linalg.inv(A)
    Phi=np.einsum('ij,kl,jxly->ixky',A,Ai,SP)
    Psi=Psi.copy(); Psi[:,a:b,:,a:b]=np.cos(m)*P-1j*np.sin(m)*Phi
    return Psi
def run(p1,p2,m,wD,A,N=240,s=6.0,T=130,x_start=25.0,Dcentre=58.0,verbose=False):
    Psi=make_pair(N,x_start,x_start,p1,p2,s)
    a=int(2*(Dcentre-wD/2)); b=int(2*(Dcentre+wD/2))
    mid=(a+b)//2
    for t in range(T):
        Psi=pair_free(Psi,N)
        if m!=0: Psi=meeting(Psi,a,b,m,A)
    d=(abs(Psi)**2).sum((0,2))      # (x1,x2)
    tot=d.sum()
    TT=d[b:,b:].sum(); RR=d[:a,:a].sum(); inn=d[a:b,a:b].sum()
    mix=tot-TT-RR-inn
    return dict(p1=p1,p2=p2,m=m,wD=wD,E=(p1+p2)/2,tot=float(tot),T=float(TT/tot),R=float(RR/tot),inside=float(inn/tot),mixed=float(mix/tot))
if __name__=='__main__':
    A=np.load('A1d.npy')[int(sys.argv[1])]
    p1=float(sys.argv[2]); p2=float(sys.argv[3]); m=float(sys.argv[4]); wD=float(sys.argv[5])
    r=run(p1,p2,m,wD,A); r['A']=int(sys.argv[1]); print(json.dumps(r),flush=True)
