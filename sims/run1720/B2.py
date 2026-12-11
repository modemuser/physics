# Test B (cont.): rest-frame decay pattern of J=2 sources into (qm,qm) pairs at k,-k; sequential-emission denominators
import sys; sys.path.insert(0,'<local-path>')
from lib90 import *
P_,err=sector_basis(); phi=[P_[:,i] for i in range(3)]
def lab(v): return sum(v[i]*phi[i] for i in range(3))
def two(a,b): return np.kron(lab(a),lab(b))
ez=np.array([0,0,1.]); ex=np.array([1,0,0.]); ey=np.array([0,1,0.])
ep=(ex+1j*ey)/np.sqrt(2); em=(ex-1j*ey)/np.sqrt(2)
T={'M+2':two(ep,ep),'M+1':(two(ep,ez)+two(ez,ep))/np.sqrt(2),'M0':(3*two(ez,ez)-sum(two(np.eye(3)[i],np.eye(3)[i]) for i in range(3)))/np.sqrt(6)}
k=0.2
print('rest frame K=0, k=0.2: |A(theta)|^2 for (qm(k n), qm(-k n)), n at angle theta from z (in xz plane), compared with Wigner d^2_{M,0}(theta)^2')
from math import cos,sin,pi
for name in ('M0','M+1','M+2'):
    rows=[]
    for th_ in (0,30,45,60,90):
        t=th_*pi/180; n=np.array([sin(t),0,cos(t)])
        b1=bands(k*n); b2=bands(-k*n)
        a=abs(np.vdot(np.kron(b1['qm'][0],b2['qm'][0]),T[name]))**2
        d={'M0':(3*cos(t)**2-1)**2/4,'M+1':(3/2)*sin(t)**2*cos(t)**2*1.0,'M+2':(3/8)*sin(t)**4}[name]
        rows.append((th_,round(float(a),4),round(d,4)))
    print(name,rows)
print('also (qm,qm) amplitude normalisation check: sum over the four sources at theta=90')
# sequential emission: relative weight of sharing z for two vertices with energy denominators 1/(omega1)+1/(omega2) (static source), omega=theta of the walk
def th(k): return 0.5*np.arccos(np.clip(np.prod(np.cos(k),axis=-1),-1,1))
n=np.array([1,1,1.])/np.sqrt(3); K=0.4
print('sequential (X twice, intermediate denominators) |A|^2 relative to z=1/2, static emitter, collinear (111), K=0.4:')
for z in (0.5,0.4,0.3,0.2,0.1,0.02):
    w1=th(z*K*n); w2=th((1-z)*K*n)
    f=(1/w1+1/w2)/(1/th(K/2*n)*2)
    print(' z=%.2f  [(1/w1+1/w2)/(2/w_half)]^2 = %.3f ;  1/(4z(1-z))^2 = %.3f'%(z,f**2,(0.25/(z*(1-z)))**2))
