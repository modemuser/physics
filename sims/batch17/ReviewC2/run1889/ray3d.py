import sys; sys.dont_write_bytecode = True
# 3D semiclassical (Hamilton) motion on the body-centred cubic lattice's combined step:
#   shell  cos w = cos m cos phi(k),  cos phi = prod cos(k_a/2)   (cube side 1, c = 1/2; spine/mass-shell.md)
#   H(x,p) = N(rho) w(p/psi(rho)^2),  N=(1-u)/(1+u), psi=1+u, u=M/(2 rho)   (the two rules; put in)
import numpy as np
def phi_of(k): return np.arccos(np.clip(np.prod(np.cos(k/2),axis=-1),-1,1))
def w_of(k,m): return np.arccos(np.clip(np.cos(m)*np.cos(phi_of(k)),-1,1))
def grad_w(k,m):
    c=np.cos(k/2); s=np.sin(k/2)
    g=np.empty_like(k)
    for a in range(3):
        others=np.prod(np.delete(c,a,axis=-1),axis=-1)
        g[...,a]=0.5*s[...,a]*others
    w=w_of(k,m); sw=np.sin(w)
    # d w/d k_a = (cos m)* g_a / sin w   (the sin(phi) cancels);  m=0: g_a/sin(phi)
    return np.cos(m)*g/np.where(sw>1e-300,sw,1)[...,None]
def Nr(M,r): u=M/(2*r); return (1-u)/(1+u)
def dNr(M,r): u=M/(2*r); return 2*u/(r*(1+u)**2)
def rhs(X,P,m,M):
    r=np.linalg.norm(X,axis=-1); n=X/r[...,None]; u=M/(2*r); psi=1+u; N=(1-u)/(1+u)
    K=P/(psi**2)[...,None]
    w=w_of(K,m); gw=grad_w(K,m)
    Xd=(N/psi**2)[...,None]*gw
    kgw=np.sum(K*gw,axis=-1)
    dpsi=-u/r
    dHdx=(dNr(M,r)*w)[...,None]*n+(N*kgw*(-2*dpsi/psi))[...,None]*n
    return Xd,-dHdx
def rk4(X,P,m,M,dt,nst,rec):
    out=[(0.0,X.copy(),P.copy())]
    for i in range(nst):
        a=rhs(X,P,m,M); b=rhs(X+.5*dt*a[0],P+.5*dt*a[1],m,M); c=rhs(X+.5*dt*b[0],P+.5*dt*b[1],m,M); d=rhs(X+dt*c[0],P+dt*c[1],m,M)
        X=X+dt/6*(a[0]+2*b[0]+2*c[0]+d[0]); P=P+dt/6*(a[1]+2*b[1]+2*c[1]+d[1])
        if (i+1)%rec==0: out.append(((i+1)*dt,X.copy(),P.copy()))
    return out
