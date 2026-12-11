import sys; sys.dont_write_bytecode = True
import numpy as np, sys, json, time
sys.path.insert(0,'.')
from walk1d import *

class Field:
    """harmonic excess u = M/(2 x), isotropic radius x; N=(1-u)/(1+u), psi=1+u, places y(x)=x+M ln x-M^2/(4x)"""
    def __init__(s,M): 
        s.M=M
        xs=np.linspace(M/2*1.00002,20000,400001)
        s.xs=xs; s.ys=xs+M*np.log(xs)-M*M/(4*xs)
    def u(s,x): return s.M/(2*x)
    def N_x(s,x): u=s.u(x); return (1-u)/(1+u)
    def dNdy_x(s,x): u=s.u(x); return 2*u/(x*(1+u)**4)
    def psi2(s,x): return (1+s.u(x))**2
    def y_of_x(s,x): return x+s.M*np.log(x)-s.M**2/(4*x)
    def x_of_y(s,y): return np.interp(y,s.ys,s.xs)
    def N_y(s,y): return s.N_x(s.x_of_y(y))

def build_chain(F,m,y0,n=2048,left=700,pad=60):
    """chain with place index j <-> y = ylo + j; packet released at y0 (index left)"""
    ylo=y0-left
    idx=np.arange(n,dtype=float)
    yy=ylo+idx
    Narr=F.N_y(np.maximum(yy,F.ys[0]+1e-6))
    # smooth seam
    nl=Narr[0]; nr=Narr[-1]
    P=pad
    t=np.linspace(0,1,2*P)
    seam=nr+(nl-nr)*(3*t**2-2*t**3)
    Narr[-P:]=seam[:P]; Narr[:P]=seam[P:]
    ch=Chain(n,m,lambda j:Narr)
    ch.ylo=ylo; ch.Narr=Narr
    return ch

def run_packet(F,m,x0,sig,T,tick=5.0,rec=10.0,q0=0.0,n=2048,left=700):
    y0=F.y_of_x(x0)
    ch=build_chain(F,m,y0,n,left)
    psi=ch.packet(left,sig,q0=q0)
    ts=[];yc=[];qc=[];Ec=[];Nbar=[];E2=[];ybs=[];upf=[]
    nsteps=int(round(T/tick)); per=int(round(rec/tick))
    def rec_():
        yv,qv,E,P=ch.stats(psi)
        ts.append(t); yc.append(yv+ch.ylo); qc.append(qv); Ec.append(E); E2.append(ch.E2);  Nbar.append(np.sum(ch.Narr*P))
    t=0.0; rec_()
    for i in range(nsteps):
        psi=cheb_step(ch,psi,tick); t+=tick
        if (i+1)%per==0: rec_()
    P=np.sum(abs(psi)**2,axis=0)
    return dict(t=np.array(ts),y=np.array(yc),q=np.array(qc),E=np.array(Ec),E2=np.array(E2),N=np.array(Nbar),P=P,Pcum=None,ylo=ch.ylo,norm=float(P.sum()))

def gh(nn):
    x,w=np.polynomial.hermite_e.hermegauss(nn); return x,w/np.sqrt(2*np.pi)
def run_ensemble(F,m,x0,sig,T,dt=0.5,rec=10.0,ngh=12,q0=0.0):
    """Wigner ensemble of Hamilton's equations of N(y) w_e(q): state (x,q); weights from Gauss-Hermite in (y,q)"""
    y0=F.y_of_x(x0); zs,ws=gh(ngh)
    Y=(y0+sig*zs)[:,None]*np.ones((1,ngh)); Q=(q0+zs/(2*sig))[None,:]*np.ones((ngh,1)); Wt=ws[:,None]*ws[None,:]
    X=F.x_of_y(Y.ravel()); Qf=Q.ravel(); Wf=Wt.ravel()
    def f(X,Qf):
        w=shell_w(Qf,m); wp=np.cos(m)*np.sin(Qf)/np.where(np.sin(w)>0,np.sin(w),1)
        return F.N_x(X)*wp/F.psi2(X), -F.dNdy_x(X)*w
    ts=[];yc=[];qc=[];Ec=[];Nb=[];snaps=None
    nst=int(round(T/dt)); per=int(round(rec/dt)); t=0.0
    def rec_():
        yv=F.y_of_x(X) if False else F.y_of_x(X)
        ts.append(t); yc.append(np.sum(Wf*F.y_of_x(X))); qc.append(np.sum(Wf*Qf)); Ec.append(np.sum(Wf*F.N_x(X)*shell_w(Qf,m))); Nb.append(np.sum(Wf*F.N_x(X)))
    rec_()
    for i in range(nst):
        k1=f(X,Qf); k2=f(X+.5*dt*k1[0],Qf+.5*dt*k1[1]); k3=f(X+.5*dt*k2[0],Qf+.5*dt*k2[1]); k4=f(X+dt*k3[0],Qf+dt*k3[1])
        X=X+dt/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]); Qf=Qf+dt/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1]); t+=dt
        if (i+1)%per==0: rec_()
    return dict(t=np.array(ts),y=np.array(yc),q=np.array(qc),E=np.array(Ec),N=np.array(Nb),X=X.copy(),W=Wf.copy())

def point(F,m,x0,T,dt=0.25,rec=10.0):
    X=x0; Q=0.0
    def f(X,Q):
        w=shell_w(Q,m); wp=np.cos(m)*np.sin(Q)/np.sin(w) if w>0 else 0.0
        return F.N_x(X)*wp/F.psi2(X), -F.dNdy_x(X)*w
    ts=[0];yc=[F.y_of_x(x0)];Nn=[F.N_x(x0)];qq=[0.0]
    nst=int(round(T/dt)); per=int(round(rec/dt)); t=0
    for i in range(nst):
        k1=f(X,Q); k2=f(X+.5*dt*k1[0],Q+.5*dt*k1[1]); k3=f(X+.5*dt*k2[0],Q+.5*dt*k2[1]); k4=f(X+dt*k3[0],Q+dt*k3[1])
        X+=dt/6*(k1[0]+2*k2[0]+2*k3[0]+k4[0]); Q+=dt/6*(k1[1]+2*k2[1]+2*k3[1]+k4[1]); t+=dt
        if (i+1)%per==0: ts.append(t); yc.append(F.y_of_x(X)); Nn.append(F.N_x(X)); qq.append(Q)
    return dict(t=np.array(ts),y=np.array(yc),N=np.array(Nn),q=np.array(qq))

def v_walk(ts,y,N,win=2):
    """local speed in local units: (dy/dt)/N, centred difference over +-win records"""
    v=np.full(len(ts),np.nan)
    for i in range(win,len(ts)-win):
        v[i]=(y[i+win]-y[i-win])/(ts[i+win]-ts[i-win])/N[i]
    return v
def v_lat2(m,r): return 1-np.sin(m)**2/np.sin(m*r)**2
def v_ein2(r): return 1-1/r**2
