"""Batched two-body integrator: many binaries at once (numpy), models EIH (1PN) and B(c):
B = each body rides the other's static modem field Lorentz-boosted with the other's velocity (run2125),
with source strength m_j (1 - c u_i(x_j)), u_i = m_i/(2r) (run2126). State: positions, coordinate velocities."""
import numpy as np
def eih_acc(x,v,m):            # x,v: (K,2,2) ; m: (K,2)
    a=np.zeros_like(x)
    for i,j in((0,1),(1,0)):
        d=x[:,i]-x[:,j];r=np.linalg.norm(d,axis=1);n=d/r[:,None]
        mi,mj=m[:,i],m[:,j];vi,vj=v[:,i],v[:,j]
        nvj=(n*vj).sum(1);nvi=(n*vi).sum(1)
        br=5*mi*mj/r**3+4*mj*mj/r**3+mj/r**2*(1.5*nvj**2-(vi*vi).sum(1)+4*(vi*vj).sum(1)-2*(vj*vj).sum(1))
        a[:,i]=(-mj/r**2+br)[:,None]*n+(mj/r**2*(4*nvi-3*nvj))[:,None]*(vi-vj)
    return a
def static_acc(xr,vr,m):       # (K,3),(K,3),(K,)
    r=np.linalg.norm(xr,axis=1);u=m/(2*r);gu=-(m/2)[:,None]*xr/r[:,None]**3
    N=(1-u)/(1+u);psi=1+u;gN=-2*gu/((1+u)**2)[:,None]
    vg=(vr*gu).sum(1);v2=(vr*vr).sum(1)
    gam=(2/psi)[:,None]*(2*vr*vg[:,None]-v2[:,None]*gu)
    return -(N/psi**4)[:,None]*gN-gam+vr*(2*(vr*gN).sum(1)/N)[:,None]
def boostmat(V):               # V: (K,3) -> (K,4,4) lab->rest
    K=len(V);v2=(V*V).sum(1);g=1/np.sqrt(1-v2);L=np.tile(np.eye(4),(K,1,1))
    L[:,0,0]=g;L[:,0,1:]=-g[:,None]*V;L[:,1:,0]=-g[:,None]*V
    w=np.where(v2>0,(g-1)/np.where(v2>0,v2,1),0)
    L[:,1:,1:]+=w[:,None,None]*V[:,:,None]*V[:,None,:];return L
def B_acc(x,v,m,c,gm_dot=False):
    K=len(x);a=np.zeros_like(x);z=np.zeros((K,1))
    for i,j in((0,1),(1,0)):
        V=np.hstack([v[:,j],z]);L=boostmat(V);Li=boostmat(-V)
        d=np.hstack([np.zeros((K,1)),x[:,i]-x[:,j],z]);xr=np.einsum('kab,kb->ka',L,d)[:,1:]
        U=np.einsum('kab,kb->ka',L,np.hstack([np.ones((K,1)),v[:,i],z]));vr=U[:,1:]/U[:,:1]
        r=np.linalg.norm(x[:,i]-x[:,j],axis=1)
        mj=m[:,j]*(1-c*m[:,i]/(2*r))
        ar=static_acc(xr,vr,mj)
        D1=np.einsum('kab,kb->ka',Li,np.hstack([np.ones((K,1)),vr]));D2=np.einsum('kab,kb->ka',Li,np.hstack([z,ar]))
        a[:,i]=((D2[:,1:]*D1[:,:1]-D1[:,1:]*D2[:,:1])/D1[:,:1]**3)[:,:2]
        if gm_dot:   # -d_t h_0k from the source's acceleration: +4 U_j A_j, A_j Newtonian = m_i (x_i - x_j)/r^3
            dd=x[:,i]-x[:,j]
            a[:,i]+=(4*(m[:,j]/r)*m[:,i]/r**3)[:,None]*dd
    return a
def run(model,m1,m2,a,e,c=0.,gm_dot=False,norb=6,spo=12000,progress=None):
    """vectorised over parameter arrays; returns mean periastron advance per orbit for each binary"""
    m1,m2,a,e,c=[np.atleast_1d(np.asarray(z,float)) for z in (m1,m2,a,e,c)]
    K=len(m1);m=np.stack([m1,m2],1);M=m1+m2
    ra=a*(1+e);vrel=np.sqrt(M*(1-e)/(a*(1+e)))
    x=np.zeros((K,2,2));v=np.zeros((K,2,2))
    x[:,0,0]=-m2/M*ra;x[:,1,0]=m1/M*ra;v[:,0,1]=-m2/M*vrel;v[:,1,1]=m1/M*vrel
    dt=2*np.pi*np.sqrt(a**3/M)/spo
    acc=(lambda x,v: eih_acc(x,v,m)) if model=='eih' else (lambda x,v: B_acc(x,v,m,c,gm_dot))
    n=int(norb*spo);R=np.empty((n,K));A=np.empty((n,K));D=dt[:,None,None]
    for s in range(n):
        k1x,k1v=v,acc(x,v)
        k2x,k2v=v+D/2*k1v,acc(x+D/2*k1x,v+D/2*k1v)
        k3x,k3v=v+D/2*k2v,acc(x+D/2*k2x,v+D/2*k2v)
        k4x,k4v=v+D*k3v,acc(x+D*k3x,v+D*k3v)
        x=x+D/6*(k1x+2*k2x+2*k3x+k4x);v=v+D/6*(k1v+2*k2v+2*k3v+k4v)
        rel=x[:,1]-x[:,0];R[s]=np.hypot(rel[:,0],rel[:,1]);A[s]=np.arctan2(rel[:,1],rel[:,0])
        if progress and s%2000==0: progress(s/n)
    A=np.unwrap(A,axis=0);out=[]
    for k in range(K):
        r=R[:,k];ang=A[:,k];i=np.where((r[1:-1]<r[:-2])&(r[1:-1]<=r[2:]))[0]+1
        y0,y1,y2=r[i-1],r[i],r[i+1];o=0.5*(y0-y2)/(y0-2*y1+y2);p=ang[i]+o*(ang[i+1]-ang[i-1])/2
        out.append(np.mean(np.diff(p)-2*np.pi))
    return np.array(out)
