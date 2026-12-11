import sys; sys.path.insert(0,'<local-path>')
from lib60 import *
import scipy.linalg as sl
PPa=np.zeros((16,16),complex); PMa=np.zeros((16,16),complex)
for c,g in enumerate(('L','R')):
    PP,PM=projs(g)
    for blk in (0,1):
        sl_=slice(8*c+4*blk,8*c+4*blk+4); PPa[sl_,sl_]=PP; PMa[sl_,sl_]=PM
S16=np.kron(np.eye(2),S8c)
Rev16=np.kron(np.eye(2),Rev.astype(complex))
X16=swapW(T1)
def Mloc(m): return np.cos(m)*np.eye(16)-1j*np.sin(m)*X16
def modes(om,m):
    """roots z and vectors of  lam v = M Rev (PP z^-1 + PM z) S8 v"""
    lam=np.exp(-1j*om); M=Mloc(m)
    A1=M@Rev16@PPa@S16   # coefficient of z^{-1}
    A2=M@Rev16@PMa@S16   # coefficient of z
    # (lam - A2 z - A1/z) v=0  -> multiply z: (-A2 z^2 + lam z - A1) v=0 ; linearize
    n=16
    # companion: [0 I; -A1 lam] [v; z v] = z [I 0;0 A2] ...  (A2 z^2 - lam z + A1) v=0
    Aa=np.block([[np.zeros((n,n)),np.eye(n)],[-A1,lam*np.eye(n)]])
    Bb=np.block([[np.eye(n),np.zeros((n,n))],[np.zeros((n,n)),A2]])
    w,vr=sl.eig(Aa,Bb)
    ok=np.isfinite(w)
    return w[ok],vr[:n,:][:,ok]
def classify(w,vr,om,m,tol=1e-6):
    out=[]
    for z,v in zip(w,vr.T):
        v=v/np.linalg.norm(v)
        if abs(abs(z)-1)<tol:
            # group velocity via derivative of eigenphase of V(q)
            q=np.angle(z); h=1e-6
            def V(qq): return Mloc(m)@Rev16@(PPa*np.exp(-1j*qq)+PMa*np.exp(1j*qq))@S16
            Vq=V(q); dV=(V(q+h)-V(q-h))/(2*h); lam=np.exp(-1j*om)
            dom=(1j*(v.conj()@dV@v)/lam) if True else 0
            out.append(('prop',z,v,dom.real))
        elif abs(z)<1: out.append(('right',z,v,0))   # decays to +inf
        else: out.append(('left',z,v,0))
    return out
def props(om,m):
    w,v=modes(om,m); w=np.array(w); keep=(abs(w)>1e-6)&(abs(w)<1e6)&(abs(abs(w)-1)<1e-6)
    return [c for c,k in zip(classify(w,v,om,m),keep) if k]
def groups(lst):
    gs=[]
    for c in lst:
        for g in gs:
            if abs(g[0][1]-c[1])<1e-5: g.append(c); break
        else: gs.append([c])
    return gs
def scatter(om,m0,m1,k0,seed=3):
    p0=props(om,m0); p1=props(om,m1)
    z0=np.exp(1j*k0/2)
    inc=[c for c in p0 if c[3]>0 and abs(c[1]-z0)<1e-5]
    outL=[c for c in p0 if c[3]<0]; outR=[c for c in p1 if c[3]>0]
    rng=np.random.default_rng(seed)
    cin=rng.normal(size=len(inc))+1j*rng.normal(size=len(inc))
    lam=np.exp(-1j*om); M0=Mloc(m0); M1=Mloc(m1)
    A1=lambda M:M@Rev16@PPa@S16; A2=lambda M:M@Rev16@PMa@S16
    nu=len(outL)+len(outR)+32
    def psi_cols(n):
        """returns matrix (16,nu) and inhomogeneous vector for psi(n)"""
        C=np.zeros((16,nu),complex); h=np.zeros(16,complex)
        if n<=-2 or n==-1:
            for j,c in enumerate(outL): C[:,j]=c[1]**n*c[2]
            for a,c in zip(cin,inc): h=h+a*c[1]**n*c[2]
            if n==-1: C[:,len(outL)+len(outR):len(outL)+len(outR)+16]=np.eye(16)
        else:
            for j,c in enumerate(outR): C[:,len(outL)+j]=c[1]**n*c[2]
            if n==0: C[:,len(outL)+len(outR)+16:]=np.eye(16)
        return C,h
    rows=[];rhs=[]
    for n in (-2,-1,0,1):
        M=M0 if n<=-1 else M1
        Cm,hm=psi_cols(n-1); C0,h0=psi_cols(n); Cp,hp=psi_cols(n+1)
        Rm=lam*C0-M@Rev16@(PPa@S16@Cm+PMa@S16@Cp); rh=-(lam*h0-M@Rev16@(PPa@S16@hm+PMa@S16@hp))
        rows.append(Rm); rhs.append(rh)
    A=np.vstack(rows); b=np.concatenate(rhs)
    sol,_,rk,_=np.linalg.lstsq(A,b,rcond=None); resid=np.linalg.norm(A@sol-b)
    vin_vec=sum(a*c[2] for a,c in zip(cin,inc)); Jin=np.linalg.norm(vin_vec)**2*inc[0][3]
    def flux(items):
        tot=0
        for g in groups([c for s_,c in items]):
            idx=[(s_,c) for s_,c in items if abs(c[1]-g[0][1])<1e-5]
            vec=sum(s_*c[2] for s_,c in idx); tot+=np.linalg.norm(vec)**2*abs(idx[0][1][3])
        return tot
    itL=list(zip(sol[:len(outL)],outL)); itR=list(zip(sol[len(outL):len(outL)+len(outR)],outR))
    R=flux(itL)/Jin; T=flux(itR)/Jin
    zr=np.exp(-1j*k0/2); Rsame=flux([(s_,c) for s_,c in itL if abs(c[1]-zr)<1e-5])/Jin
    return dict(R=R,T=T,Rsame=Rsame,tot=R+T,resid=resid,rank=int(rk),nunk=nu,ninc=len(inc))
if __name__=='__main__':
    for m0,k0 in ((0.25,0.35),(0.25,0.8),(0.25,1.8),(0.5,0.8),(0.5,2.4)):
        om=np.arccos(np.cos(m0)*np.cos(k0/2))
        print(m0,k0,{a:np.round(b,5) for a,b in scatter(om,m0,0.0,k0).items()})
