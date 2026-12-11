import numpy as np
from lib import *
import partB1 as B
# free packets with uniform clock N0 (dither of constant D): group speed vs N0*v_e
def free(N0,m,q0,sig=200,T=400):
    n=int(12*sig)+int(T*1.5)
    ys=np.arange(n)-n//2
    D=1/N0
    S=np.concatenate([[0],np.cumsum(np.full(n,D-1.0))]); h=(np.floor(S[1:]+1e-12)-np.floor(S[:-1]+1e-12)).astype(int)
    HM=h.max()
    kk=np.fft.fftfreq(n)*2*np.pi
    amp=np.exp(-(kk-q0)**2*sig**2)
    vecs=np.zeros((2,n),complex)
    for j,k in enumerate(kk):
        W=np.diag([np.exp(-1j*k),np.exp(1j*k)])@np.array([[np.cos(m),1j*np.sin(m)],[1j*np.sin(m),np.cos(m)]])
        ev,V=np.linalg.eig(W); i=np.argmax(-np.angle(ev)); v=V[:,i]; vecs[:,j]=v*np.exp(-1j*np.angle(v[0]))
    psi=np.zeros((HM+1,2,n),complex)
    for c in range(2): psi[0,c]=np.roll(np.fft.ifft(amp*vecs[c]),n//2)
    psi/=np.sqrt((abs(psi)**2).sum())
    cc,ss=np.cos(m),1j*np.sin(m); ym=[(abs(psi)**2).sum(axis=(0,1))@ys]
    for t in range(T):
        new=np.zeros_like(psi)
        for s_i in range(1,HM+1): new[s_i-1]+=psi[s_i]
        R=cc*psi[0,0]+ss*psi[0,1]; L=ss*psi[0,0]+cc*psi[0,1]
        Rs=np.roll(R,1); Ls=np.roll(L,-1)
        for hh in range(HM+1):
            mk=(h==hh); new[hh,0]+=np.where(mk,Rs,0); new[hh,1]+=np.where(mk,Ls,0)
        psi=new; ym.append((abs(psi)**2).sum(axis=(0,1))@ys)
    return np.array(ym)
for N0 in (1.0,0.9,0.8,0.7,0.5):
    for m,q0 in ((0.3,0.1),):
        y=free(N0,m,q0); v=(y[-1]-y[100])/300
        w=we(q0,m); ve=dwe_safe(np.array(q0),m)
        print(N0,m,q0,"walk v=",v," N0*v_e=",N0*float(ve),"ratio",v/(N0*float(ve)),flush=True)
