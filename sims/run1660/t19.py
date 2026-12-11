import sys, json, os; sys.path.insert(0,'<local-path>')
from lib60 import *
Jt=[np.kron(JL[a],np.eye(8))+np.kron(np.eye(8),-np.conj(JR[a])) for a in range(3)]
w,v=np.linalg.eigh(Jt[0]); 
J2=sum(j@j for j in Jt)
def proj(h):
    idx=[i for i in range(64) if abs(w[i]-h)<1e-6]; return v[:,idx]@v[:,idx].conj().T
Pp=proj(1.0); Pm=proj(-1.0)
# longitudinal triplet state J_x=0, J^2=2
w0,v0_=np.linalg.eigh(J2+0*Jt[0]); 
Q2=v0_[:,abs(w0-2)<1e-6]; P2=Q2@Q2.conj().T; Pl=P2@proj(0.0)@P2
Pl_rank=np.linalg.matrix_rank(Pl,tol=1e-6)
X=swapW(T1)
def tickg(psi,mx,th):
    out=[]
    for c,g in enumerate(('L','R')):
        PP,PM=projs(g); u=S8c@psi[8*c:8*c+8]
        def F(x):
            p=PP@x; m=PM@x
            return np.roll(p,1,axis=1)*np.exp(1j*th)+np.roll(m,-1,axis=1)*np.exp(-1j*th)
        out.append(np.concatenate([F(u[4:]),F(u[:4])],axis=0))
    o=np.concatenate(out,axis=0); c_=np.cos(mx)[None]; s_=np.sin(mx)[None]
    return c_*o-1j*s_*(X@o)
def bil(psi):
    N=psi.shape[1]; return np.einsum('ax,bx->abx',psi[:8],np.conj(psi[8:])).reshape(64,N)
def analyse(m,k0,qE,N=512,s=8.0,T=256):
    psi=make_packet(N,N/4.0,k0,s,m)
    mx=np.full(N,m); ser=[]; hw=[]
    ks=4*np.pi*np.fft.fftfreq(N,1.0/N)/N
    for t in range(T):
        b=bil(psi); nb=(abs(b)**2).sum()
        hw.append(((abs(Pp@b)**2).sum()/nb,(abs(Pm@b)**2).sum()/nb,(abs(Pl@b)**2).sum()/nb,nb))
        bt=np.fft.fft(b,axis=1)/N       # (64,K)
        ser.append(np.stack([Pp@bt,Pm@bt],0))   # (2,64,K)
        psi=tickg(psi,mx,-0.5*qE*t)
    ser=np.array(ser)              # (T,2,64,K)
    S=np.abs(np.fft.fft(ser,axis=0))**2
    S=S.sum((1,2))                 # (T,K) spectrum in omega per K
    om=2*np.pi*np.fft.fftfreq(T,1.0)
    # shell: |omega| near |K|/2 (c=1/2 cube/tick, K per cube) within +-2 bins; K window 0.1..1.2
    dw=2*np.pi/T
    tot=0; shell=0; allw=0
    for j,K in enumerate(ks):
        if 0.1<abs(K)<1.2:
            sp=S[:,j]; allw+=sp.sum()
            sel=np.abs(np.abs(om)-abs(K)/2)<3*dw
            shell+=sp[sel].sum()
    hw=np.array(hw)
    return dict(m=m,k0=k0,qE=qE,h_plus_mean=float(hw[:,0].mean()),h_minus_mean=float(hw[:,1].mean()),h_long_mean=float(hw[:,2].mean()),shell_fraction=float(shell/allw),Kwindow_weight=float(allw),totS=float(S.sum()),
                kfinal=k0+qE*T)
if __name__=='__main__':
    print('Pl rank',Pl_rank,'rank Pp',np.linalg.matrix_rank(Pp,tol=1e-6),'rank Pm',np.linalg.matrix_rank(Pm,tol=1e-6),flush=True)
    out=[]
    for (m,k0,qE) in ((0.25,0.02,0.0),(0.25,0.6,0.0),(0.25,0.02,0.004),(0.25,0.6,0.004),(0.0,0.6,0.0),(0.25,0.02,0.01)):
        r=analyse(m,k0,qE); out.append(r); print(r,flush=True)
    json.dump(out,open('t19.json','w'))
