# B in 3+1: two identical walkers (symmetric labels, 36) at total momentum K, contact at the same place.
# Computes Pi_S(z) = (1/N^3) sum_q P_S (z - U(K/2+q) x U(K/2-q))^{-1} P_S  on z = (1+eps) e^{i phi}, saved; gates are applied afterwards.
import sys, time, numpy as np
sys.path.insert(0,'<local-path>')
from lib88 import Unet, Vst
from scipy.linalg import schur
walker=sys.argv[1]; N=int(sys.argv[2]); Kz=float(sys.argv[3]); eps_=float(sys.argv[4]); nphi=int(sys.argv[5])
Uw={'net':Unet,'vstar':Vst}[walker]
K=np.array([0,0,Kz])
idx=np.array([[a,b] for a in range(8) for b in range(a,8)])   # 36 sym pairs
t0=time.time()
g=2*np.pi*np.arange(N)/N
Q=np.array(np.meshgrid(g,g,g,indexing='ij')).reshape(3,-1).T   # N^3 x 3
# eigensystems of U(K/2+q) on the whole grid
lam=np.zeros((len(Q),8),complex); Zs=np.zeros((len(Q),8,8),complex)
for i,q in enumerate(Q):
    T_,Z=schur(Uw(K/2+q),output='complex'); lam[i]=np.diag(T_); Zs[i]=Z
print('schur done',time.time()-t0,flush=True)
# index of -q
ii=np.arange(N)
def neg(i):
    a,b,c=np.unravel_index(i,(N,N,N)); return np.ravel_multi_index(((-a)%N,(-b)%N,(-c)%N),(N,N,N))
negi=np.array([neg(i) for i in range(len(Q))])
sgn=np.array([(-1.0)**int(np.sum(np.array(np.unravel_index(i,(N,N,N)))!=0)) for i in range(len(Q))])   # U(k+2pi e)=-U(k) per shifted axis
# use half of q: q and -q give equal Pi_S contributions (exchange symmetry) -> sum over i<=negi with weight 2 (1 for self-paired)
sel=np.where(np.arange(len(Q))<=negi)[0]; wt=np.where(np.arange(len(Q))[sel]==negi[sel],1.0,2.0)
phis=np.linspace(-np.pi,np.pi,nphi,endpoint=False)
zs=(1+eps_)*np.exp(1j*phis)
Pi=np.zeros((nphi,36,36),complex)
chunk=1024
a_,b_=idx[:,0],idx[:,1]
for s0 in range(0,len(sel),chunk):
    s=sel[s0:s0+chunk]; w=wt[s0:s0+chunk]
    Z1=Zs[s]; Z2=Zs[negi[s]]; l1=lam[s]; l2=lam[negi[s]]*sgn[s][:,None]
    # A_S[q, p, (m,n)] = sym combination
    A=(Z1[:,a_,:,None]*Z2[:,b_,None,:]+Z1[:,b_,:,None]*Z2[:,a_,None,:])/np.sqrt(2)
    diag=(a_==b_)
    A[:,diag]=A[:,diag]/np.sqrt(2)*np.sqrt(2)*0.5*np.sqrt(2)  # a=b: (Z1 Z2 + Z1 Z2)/sqrt2 /sqrt2 -> Z1[a,m]Z2[a,n]
    A=A.reshape(len(s),36,64)
    lam2=(l1[:,:,None]*l2[:,None,:]).reshape(len(s),64)
    for iz,z in enumerate(zs):
        F=w[:,None]/(z-lam2)                       # q,64
        M1=(A*F[:,None,:]).transpose(1,0,2).reshape(36,-1)
        M2=np.conj(A).transpose(0,2,1).reshape(-1,36)
        Pi[iz]+=M1@M2
Pi/=N**3
np.savez('Pi_%s_N%d_K%g_e%g.npz'%(walker,N,Kz,eps_),Pi=Pi,phis=phis,eps=eps_,K=Kz,N=N)
print('done',time.time()-t0)
