"""Static modem metric -N^2 dt^2 + psi^4 dx^2, N=(1-u)/(1+u), psi=1+u,
u = sum_k m_k/(2 r_k) (superposed excess). Analytic Ricci and effective stress."""
import numpy as np
I3=np.eye(3)
def fields(p,bodies):
    u=0.;du=np.zeros(3);ddu=np.zeros((3,3))
    for m,c in bodies:
        d=p-np.asarray(c,float);r=np.linalg.norm(d);a=m/2
        u+=a/r;du+=-a*d/r**3;ddu+=a*(3*np.outer(d,d)/r**5-I3/r**3)
    return u,du,ddu
def ricci(p,bodies):
    u,du,ddu=fields(p,bodies);psi=1+u;lap=np.trace(ddu)
    N=(1-u)/(1+u);dN=-2*du/(1+u)**2;ddN=-2*ddu/(1+u)**2+4*np.outer(du,du)/(1+u)**3
    R3=(-2/psi)*ddu-(2/psi)*I3*lap+(6/psi**2)*np.outer(du,du)-(2/psi**2)*I3*(du@du)
    G=np.zeros((3,3,3))
    for k in range(3):
        for i in range(3):
            for j in range(3):
                G[k,i,j]=(2/psi)*((k==i)*du[j]+(k==j)*du[i]-(i==j)*du[k])
    hessN=ddN-np.einsum('kij,k->ij',G,dN)
    Rij=R3-hessN/N;Rtt=N*np.trace(hessN)/psi**4
    return Rtt,Rij,u,N,psi
def stress_mixed(p,bodies):
    """T^i_j * sqrt(-g) (coordinate components), and rho"""
    Rtt,Rij,u,N,psi=ricci(p,bodies)
    Rs=-Rtt/N**2+np.trace(Rij)/psi**4
    Tij=(Rij-0.5*Rs*psi**4*I3)/(8*np.pi)
    rho=(Rtt/N**2+0.5*Rs)/(8*np.pi)
    return Tij/psi**4*N*psi**6, rho
