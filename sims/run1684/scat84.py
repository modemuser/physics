"""exact lattice scattering at a sharp potential step (phase per tick phi for n>=0), uniform meeting m; all channels.
site recursion: lam psi(n) = e^{-i phi_n} [A1 psi(n-1) + A2 psi(n+1)]"""
import sys; sys.path.insert(0,'<local-path>')
from lib84 import *
def AA(m):
    M=np.cos(m)*np.eye(16)-1j*np.sin(m)*X16
    return M@Rev16@PPa@S16, M@Rev16@PMa@S16
PPa=np.zeros((16,16),complex); PMa=np.zeros((16,16),complex)
for c,g in enumerate(('L','R')):
    PP,PM=projs(g)
    for blk in (0,1):
        s_=slice(8*c+4*blk,8*c+4*blk+4); PPa[s_,s_]=PP; PMa[s_,s_]=PM
S16=np.kron(np.eye(2),S8c); Rev16=np.kron(np.eye(2),Rev.astype(complex))
def Vq(q,m):
    A1,A2=AA(m); return A1*np.exp(-1j*q)+A2*np.exp(1j*q)
def modes(eps,m):
    lam=np.exp(-1j*eps); A1,A2=AA(m); n=16
    Aa=np.block([[np.zeros((n,n)),np.eye(n)],[-A1,lam*np.eye(n)]])
    Bb=np.block([[np.eye(n),np.zeros((n,n))],[np.zeros((n,n)),A2]])
    w,vr=sl.eig(Aa,Bb); ok=np.isfinite(w)&(abs(w)>1e-8)&(abs(w)<1e8)
    return w[ok],vr[:n,:][:,ok]
def Jq(q,m,h=1e-6):
    V=Vq(q,m); dV=(Vq(q+h,m)-Vq(q-h,m))/(2*h); J=1j*V.conj().T@dV; return (J+J.conj().T)/2
def props(eps,m,tol=1e-6):
    w,v=modes(eps,m); out=[]
    for z,vec in zip(w,v.T):
        if abs(abs(z)-1)<tol:
            vec=vec/np.linalg.norm(vec); q=np.angle(z); out.append([z,vec,q,(vec.conj()@Jq(q,m)@vec).real])
    return out
def flux(items,m):
    """items: list of (amp, mode) ; group by z"""
    tot=0; used=[False]*len(items)
    for i,(a,c) in enumerate(items):
        if used[i]: continue
        vec=a*c[1]; used[i]=True
        for j,(b,d) in enumerate(items):
            if not used[j] and abs(d[0]-c[0])<1e-5: vec=vec+b*d[1]; used[j]=True
        tot+=(vec.conj()@Jq(c[2],m)@vec).real
    return tot
def scatter_all(eL,eR,m):
    """per incident channel (left propagating, v>0): R,T. returns list of (q,v,R,T) and resid"""
    pL=props(eL,m); pR=props(eR,m)
    inc=[c for c in pL if c[3]>1e-7]; outL=[c for c in pL if c[3]<-1e-7]; outR=[c for c in pR if c[3]>1e-7]
    wl,vl=modes(eL,m); wr,vr_=modes(eR,m)
    evL=[[z,v/np.linalg.norm(v)] for z,v in zip(wl,vl.T) if abs(z)>1+1e-6]     # decay to the left
    evR=[[z,v/np.linalg.norm(v)] for z,v in zip(wr,vr_.T) if abs(z)<1-1e-6]    # decay to the right
    nEL=len(evL); nER=len(evR)
    lamL=np.exp(-1j*eL); lamR=np.exp(-1j*eR); A1,A2=AA(m)
    nu=len(outL)+len(outR)+nEL+nER+32; o2=len(outL)+len(outR)+nEL+nER; res=[]
    zinc=[]
    for ic in inc:
        h_amp=ic
        def psi_cols(n):
            C=np.zeros((16,nu),complex); h=np.zeros(16,complex)
            if n<=-1:
                for j,c in enumerate(outL): C[:,j]=c[0]**n*c[1]
                for j,c in enumerate(evL): C[:,len(outL)+len(outR)+j]=c[0]**n*c[1]
                h=ic[0]**n*ic[1]
                if n==-1: C[:,o2:o2+16]=np.eye(16)
            else:
                for j,c in enumerate(outR): C[:,len(outL)+j]=c[0]**n*c[1]
                for j,c in enumerate(evR): C[:,len(outL)+len(outR)+nEL+j]=c[0]**n*c[1]
                if n==0: C[:,o2+16:]=np.eye(16)
            return C,h
        rows=[];rhs=[]
        for n in (-2,-1,0,1):
            lam=lamL if n<=-1 else lamR
            Cm,hm=psi_cols(n-1); C0,h0=psi_cols(n); Cp,hp=psi_cols(n+1)
            rows.append(lam*C0-A1@Cm-A2@Cp); rhs.append(-(lam*h0-A1@hm-A2@hp))
        A=np.vstack(rows); b=np.concatenate(rhs)
        sol,_,rk,_=np.linalg.lstsq(A,b,rcond=None); r=np.linalg.norm(A@sol-b)
        Jin=ic[3]
        R=flux(list(zip(sol[:len(outL)],outL)),m)/Jin*(-1)
        T=flux(list(zip(sol[len(outL):len(outL)+len(outR)],outR)),m)/Jin
        res.append((ic[2],Jin,-R if False else R,T,r))
    return res
if __name__=='__main__':
    m=0.25
    for e,phi in ((0.5,0.0),(0.5,0.3),(0.5,0.8),(0.5,1.2),(0.3,0.9)):
        r=scatter_all(e,e-phi,m); print(e,phi,[(round(a,3),round(b,3),round(c,4),round(d,4),round(c+d,6),'%.1e'%f) for a,b,c,d,f in r])
