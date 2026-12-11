# T4: Klein step for the body U_m along a cube axis (k_y = k_z = 0), exact wave matching on the half-step grid + packet check
import sys; sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>')
import io, contextlib, json
with contextlib.redirect_stdout(io.StringIO()):
    from lib62 import *
    import lib2
from lib2 import swapW, T1
import scipy.linalg as sl
X1=swapW(T1)
I4=np.eye(4)
PiP={}; 
Rev16=np.kron(np.eye(2),Rev); S16=np.kron(np.eye(2),S8)
def Qpm(sign):   # blocks: L forward, L backward, R forward, R backward ; F_x = Pi+ T + Pi- T^-1, Pi_pm=(1 -+ i G_x)/2, T: shift +1 half step (psi(n-1))
    P=lambda G:(I4-1j*sign*G[0])/2
    return sl.block_diag(P(L),P(L),P(R),P(R))
def Gmats(m):
    Mm=np.cos(m)*np.eye(16)-1j*np.sin(m)*X1
    Gp=Mm@Rev16@Qpm(+1)@S16      # multiplies psi(n-1)
    Gm=Mm@Rev16@Qpm(-1)@S16      # multiplies psi(n+1)
    return Gp,Gm
def Ufree(kx,m):
    Gp,Gm=Gmats(m); z=np.exp(1j*kx/2)       # psi(n)=z^n v, x=n/2, k kx per cube: e^{i kx x}=z^n
    return Gp/z+Gm*z
# check against Ustack at k=(kx,0,0)
sys.path.insert(0,'<local-path>')
import t3
kt=np.array([[0.7,0,0]]); chk=np.abs(Ufree(0.7,0.3)-t3.Ustack(kt,0.3)[0]).max()
def modes(lam,m):
    """roots z of det(Gp/z + Gm z - lam)=0 -> list of (z, v)"""
    Gp,Gm=Gmats(m); n=16
    A=np.block([[np.zeros((n,n)),np.eye(n)],[-Gp,lam*np.eye(n)]]); B=np.block([[np.eye(n),np.zeros((n,n))],[np.zeros((n,n)),Gm]])
    w,vr=sl.eig(A,B)
    fin=np.isfinite(w)&(abs(w)>1e-10)&(abs(w)<1e10)
    return w[fin],vr[:n,fin]
def classify(lam,m,tol=1e-7):
    Gp,Gm=Gmats(m)
    w,v=modes(lam,m)
    prop=[];evL=[];evR=[]    # evL: |z|>1 (decays toward -inf), evR: |z|<1
    used=np.zeros(len(w),bool)
    for i in range(len(w)):
        if used[i]: continue
        if abs(abs(w[i])-1)<tol:
            grp=[j for j in range(len(w)) if abs(w[j]-w[i])<1e-6 and not used[j]]
            for j in grp: used[j]=True
            Q,_=np.linalg.qr(v[:,grp]); z=w[i]; z=z/abs(z)
            dU=1j*(-Gp/z+Gm*z)              # d/dkappa of U(z), z=e^{i kappa}
            Vm=(1j/lam)*(Q.conj().T@dU@Q); Vm=(Vm+Vm.conj().T)/2
            vel,ev=np.linalg.eigh(Vm); Qb=Q@ev
            for a,vv in enumerate(vel): prop.append((z,Qb[:,a],float(vv)))
        else:
            used[i]=True
            (evL if abs(w[i])>1 else evR).append((w[i],v[:,i]/np.linalg.norm(v[:,i])))
    return prop,evL,evR
def scatter(omega,phi0,m,inc=0):
    lam=np.exp(-1j*omega)
    Gp,Gm=Gmats(m)
    propL,evL,evR_unused=classify(lam,m)
    lamR=lam*np.exp(1j*phi0)
    propR,evLR,evR=classify(lamR,m)
    inc_modes=[p for p in propL if p[2]>1e-9]
    ref_modes=[p for p in propL if p[2]<-1e-9]
    tr_modes=[p for p in propR if p[2]>1e-9]
    if len(inc_modes)==0: return None
    zi,vi,vgi=inc_modes[inc]
    # unknowns: reflected propagating (left), left evanescent (|z|>1), transmitted (right), right evanescent (|z|<1)
    Lm=[(z,v) for z,v,_ in ref_modes]+evL
    Rm=[(z,v) for z,v,_ in tr_modes]+evR
    def psiL(n,coef): return sum(c*z**n*v for c,(z,v) in zip(coef,Lm))
    # build linear system: equations at n=0 and n=1
    nL=len(Lm); nR=len(Rm)
    def psi_at(n):
        cols=[]
        if n<=0:
            for (z,v) in Lm: cols.append(np.concatenate([z**n*v]))
            return np.hstack([np.array(cols).T if cols else np.zeros((16,0)),np.zeros((16,nR))])
        else:
            for (z,v) in Rm: cols.append(z**n*v)
            return np.hstack([np.zeros((16,nL)),np.array(cols).T if cols else np.zeros((16,0))])
    inc_at=lambda n: zi**n*vi
    ph=np.exp(-1j*phi0)
    # eq at n=0: lam psi(0) = Gp psi(-1) + Gm psi(1)
    E0=lam*psi_at(0)-Gp@psi_at(-1)-Gm@psi_at(1)
    b0=-(lam*inc_at(0)-Gp@inc_at(-1)-Gm@inc_at(1)) if False else None
    # the incident wave lives on n<=0 only (left medium): contributes to psi(0),psi(-1) but not psi(1)
    b0=-(lam*inc_at(0)-Gp@inc_at(-1))
    # eq at n=1: lam psi(1) = ph (Gp psi(0) + Gm psi(2))
    E1=lam*psi_at(1)-ph*(Gp@psi_at(0)+Gm@psi_at(2))
    b1=ph*(Gp@inc_at(0))
    A=np.vstack([E0,E1]); b=np.concatenate([b0,b1])
    sol,res,rk,sv=np.linalg.lstsq(A,b,rcond=None)
    resid=np.linalg.norm(A@sol-b)
    fl_inc=vgi*np.linalg.norm(vi)**2
    Rr=sum(abs(sol[j])**2*abs(ref_modes[j][2])*np.linalg.norm(ref_modes[j][1])**2 for j in range(len(ref_modes)))/fl_inc
    Tt=sum(abs(sol[nL+j])**2*abs(tr_modes[j][2])*np.linalg.norm(tr_modes[j][1])**2 for j in range(len(tr_modes)))/fl_inc
    return dict(R=float(Rr),T=float(Tt),resid=float(resid),n_unknown=nL+nR,rank=int(rk),nprop_inc=len(inc_modes),nref=len(ref_modes),ntr=len(tr_modes),nevL=len(evL),nevR=len(evR),vg_inc=float(vgi))
if __name__=='__main__':
    print('Ufree vs Ustack',chk)
    m=0.2; phi0=0.5
    out={}
    for om in (0.25,0.35,0.5,0.65,0.75,0.9,1.2,-0.3,-0.6):
        r=scatter(om,phi0,m); print(om,r)
