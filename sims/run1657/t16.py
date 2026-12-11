from lib2 import *
from lib import Astar,Arev,ph as phf
from t1 import AR
from t10 import kk
X1=swapW(T1)
def VLn(k,nu): return Rev@blk(Astar(k),Arev(k))@phf(nu)@S8
def VRn(k,nu):
    k=np.asarray(k,float); A=AR(k); B=AR(-k).conj().T; return Rev@blk(A,B)@phf(nu)@S8
def U0n(k,nu): return np.block([[VLn(k,nu),Z],[Z,VRn(k,nu)]])
def Umn(k,m,nu,X=X1): return Mm(X,m)@U0n(k,nu)
nu=0.15
# 1. does the unique inversion intertwiner survive?
for mode,(Af,Bf) in {'W V_L W^-1 = V_R(k)^-1':(lambda k:VLn(k,nu),lambda k:np.linalg.inv(VRn(k,nu))),
                     'W V_L W^-1 = V_R(-k)':(lambda k:VLn(k,nu),lambda k:VRn(-k,nu)),
                     'W V_L W^-1 = V_R(k)':(lambda k:VLn(k,nu),lambda k:VRn(k,nu)),
                     'W V_L(k) W^-1 = V_R(-k)^-1':(lambda k:VLn(k,nu),lambda k:np.linalg.inv(VRn(-k,nu)))}.items():
    N,s=nullspace([Af(k) for k in kk],[Bf(k) for k in kk],False,1e-7); print('nu=%.2f'%nu,mode,'dim',len(N))
# 2. X1 with nu: inversion law residual
k=np.array([.3,.2,.1]); U=U0n(k,nu); print('|X1 U0n X1 - U0n^-1|',np.abs(X1@U@X1-np.linalg.inv(U)).max())
# 3. k=0 spectrum of U_{m,nu} for several (m,nu)
for m,nu in ((0.2,0.0),(0.0,0.15),(0.2,0.15),(0.2,-0.15),(0.3,0.1)):
    p=np.sort(np.angle(np.linalg.eigvals(Umn(np.zeros(3),m,nu)))); print('k=0 m=%.2f nu=%.2f'%(m,nu),np.round(p,4))
# 4. candidates for scalar-sector law at k=0: print positive phases near 0
import itertools
for m,nu in ((0.2,0.15),(0.3,0.1)):
    p=np.angle(np.linalg.eigvals(Umn(np.zeros(3),m,nu))); pos=np.sort(np.abs(p[np.abs(p)<1.0]))
    print('m,nu',m,nu,'small phases',np.round(pos,4),' sqrt(m2+nu2)',round(np.hypot(m,nu),4),' m+nu',m+nu,' |m-nu|',abs(m-nu), ' arccos(cos m cos nu)',round(np.arccos(np.cos(m)*np.cos(nu)),4))
