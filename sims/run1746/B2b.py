# B2b: is the sigma^2 deficit the smoothed body's own tidal (internal) stress? D_ij = sum_a  - int rho_a (x-x_a)_j d_i phi_b  at t=0, vs the missing part of int tau.
import numpy as np
from math import pi
N=96;L=19.2;sb=0.4;G=1;m=1;R=1;h=L/N
g=(np.arange(N)-N//2)*h; X,Y,Z=np.meshgrid(g,g,g,indexing='ij')
kk=2*pi*np.fft.fftfreq(N,d=h); KX,KY,KZ=np.meshgrid(kk,kk,kk,indexing='ij'); K2=KX**2+KY**2+KZ**2; K2[0,0,0]=1; Kv=[KX,KY,KZ]
def blob(p):
    d2=(X-p[0])**2+(Y-p[1])**2+(Z-p[2])**2; r=np.exp(-d2/(2*sb**2)); return m*r/r.sum()/h**3
def gphi(rho):
    rh=np.fft.fftn(rho); rh[0,0,0]=0; ph=-4*pi*G*rh/K2; return [np.fft.ifftn(1j*K*ph).real for K in Kv]
p1=np.array([R,0,0.]); p2=-p1; r1=blob(p1); r2=blob(p2); g1=gphi(r1); g2=gphi(r2)
Xc=[X,Y,Z]
def moment(rho,p,gb):   # M_ij = int rho x_j ( - d_i phi_b )
    return np.array([[ -(rho*Xc[j]*gb[i]).sum()*h**3 for j in range(3)] for i in range(3)])
Mx=moment(r1,p1,g2)+moment(r2,p2,g1)          # = int tau_ij (virial, exact)
Fx=-(r1*g2[0]).sum()*h**3
print('int rho1 (-d_x phi2) = F =',Fx, ' x_a F sum xx = ',2*R*Fx*1.0)
tau=np.zeros((3,3))
dd=sum(g1[a]*g2[a] for a in range(3))
for a in range(3):
    for b in range(3):
        tau[a,b]=((g1[a]*g2[b]+g2[a]*g1[b]-(dd if a==b else 0))/(4*pi*G)).sum()*h**3
print('int tau (grid, periodic) xx,yy,zz,xy:',tau[0,0],tau[1,1],tau[2,2],tau[0,1])
print('virial moment sum_a int rho_a x_j(-d_i phi_b):',Mx[0,0],Mx[1,1],Mx[2,2])
print('point-force version sum_a x_aj F_ai: xx = %.4f (others 0)'%(2*R*Fx))
print('traceless xx-yy: tau %.4f  virial-moment %.4f  point-force %.4f'%(tau[0,0]-tau[1,1],Mx[0,0]-Mx[1,1],2*R*Fx))
