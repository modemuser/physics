import numpy as np
# Field: U = M/x, u=U/2, N=(1-u)/(1+u), psi=1+u (psi^2 places per node link). Place coordinate y, dy = psi^2 dx.
class Field:
    def __init__(s, M, x_ref):
        s.M=M; s.x_ref=x_ref
    def u(s,x): return 0.5*s.M/x
    def N(s,x): u=s.u(x); return (1-u)/(1+u)
    def psi(s,x): return 1+s.u(x)
    def y_of_x(s,x):   # integral of psi^2 dx = x + M ln x - M^2/(4x); zero at x_ref
        f=lambda x: x + s.M*np.log(x) - s.M**2/(4*x)
        return f(x)-f(s.x_ref)
    def x_of_y(s,y):
        y=np.asarray(y,float); x=s.x_ref+y/(1+s.M/s.x_ref+ (s.M/s.x_ref)**2/4)
        for _ in range(60):
            f=s.y_of_x(x)-y; df=(1+0.5*s.M/x)**2
            x=x-f/df
        return x
    def _tab(s):
        if not hasattr(s,'_yt'):
            xs=np.geomspace(max(s.M*0.3,5.0),1e5,400001); ysx=s.y_of_x(xs)
            s._yt=np.linspace(max(ysx[0],-1500)+1,1500,120001); xt=np.interp(s._yt,ysx,xs)
            s._Nt=s.N(xt); s._dt=s.M/(xt**2*s.psi(xt)**4); s._xt=xt
    def N_y(s,y): s._tab(); return np.interp(y,s._yt,s._Nt)
    def x_y(s,y): s._tab(); return np.interp(y,s._yt,s._xt)
    def dNdy(s,y): s._tab(); return np.interp(y,s._yt,s._dt)
def we(q,m): return np.arccos(np.cos(m)*np.cos(q))
def dwe(q,m):
    w=we(q,m); sw=np.sin(w)
    return np.where(np.abs(sw)>1e-14, np.cos(m)*np.sin(q)/np.where(sw==0,1,sw), 0.0) 
def ensemble(F,m,y0,sig,q0,sigq,T,ns=6000,dt=0.25,seed=1,grid=None):
    """classical ensemble of H=N(y) we(q), Wigner Gaussian; returns mean y at times (array of T+1 integer ticks)"""
    rng=np.random.default_rng(seed)
    y=rng.normal(y0,sig,ns); q=rng.normal(q0,sigq,ns)
    out=[y.mean()]; t=0.0; nst=int(round(1/dt))
    def rhs(y,q):
        return F.N_y(y)*dwe_safe(q,m), -F.dNdy(y)*we(q,m)
    for tick in range(T):
        for _ in range(nst):
            k1=rhs(y,q); k2=rhs(y+.5*dt*k1[0],q+.5*dt*k1[1]); k3=rhs(y+.5*dt*k2[0],q+.5*dt*k2[1]); k4=rhs(y+dt*k3[0],q+dt*k3[1])
            y=y+dt/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]); q=q+dt/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1])
        out.append(y.mean())
    return np.array(out), (y,q)
def dwe_safe(q,m):
    w=we(q,m)
    return np.cos(m)*np.sin(q)/np.sin(w)
def point(F,m,y0,q0,T,dt=0.05):
    y=np.array([y0],float); q=np.array([q0],float); out=[y0]
    def rhs(y,q): return F.N_y(y)*dwe_safe(q,m), -F.dNdy(y)*we(q,m)
    nst=int(round(1/dt))
    for tick in range(T):
        for _ in range(nst):
            k1=rhs(y,q); k2=rhs(y+.5*dt*k1[0],q+.5*dt*k1[1]); k3=rhs(y+.5*dt*k2[0],q+.5*dt*k2[1]); k4=rhs(y+dt*k3[0],q+dt*k3[1])
            y=y+dt/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]); q=q+dt/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1])
        out.append(y[0])
    return np.array(out)
