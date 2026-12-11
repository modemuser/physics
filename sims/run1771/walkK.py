import numpy as np
from lib import *
def bandvec(kk,m):
    vecs=np.zeros((2,len(kk)),complex); c,s=np.cos(m),np.sin(m)
    for j,k in enumerate(kk):
        W=np.diag([np.exp(-1j*k),np.exp(1j*k)])@np.array([[c,1j*s],[1j*s,c]])
        ev,V=np.linalg.eig(W); i=np.argmax(-np.angle(ev)); v=V[:,i]; vecs[:,j]=v*np.exp(-1j*np.angle(v[0]))
    return vecs
def walk(Nfun,m,sig,q0,T,K,n,y0=0.0):
    """delay-line walk, K sub-ticks per tick: an event takes D=K/N(y_arrival) sub-ticks (error-diffused integers)"""
    ys=np.arange(n)-n//2
    D=K/Nfun(ys.astype(float))
    S=np.concatenate([[0],np.cumsum(D-1.0)])
    h=(np.floor(S[1:]+1e-9)-np.floor(S[:-1]+1e-9)).astype(int); HM=int(h.max())
    kk=np.fft.fftfreq(n)*2*np.pi; amp=np.exp(-(kk-q0)**2*sig**2); vecs=bandvec(kk,m)
    psi=np.zeros((HM+1,2,n),complex)
    for c in range(2): psi[0,c]=np.roll(np.fft.ifft(amp*vecs[c]),n//2)
    psi/=np.sqrt((abs(psi)**2).sum())
    cc,ss=np.cos(m),1j*np.sin(m)
    masks=[(h==hh) for hh in range(HM+1)]
    # fast: arriving amplitude into slot h(y): place index arrays
    ym=[(abs(psi)**2).sum(axis=(0,1))@ys]
    hidx=h
    ar=np.arange(n)
    for t in range(T):
        for sub in range(K):
            new=np.zeros_like(psi); new[:-1]=psi[1:]
            R=cc*psi[0,0]+ss*psi[0,1]; L=ss*psi[0,0]+cc*psi[0,1]
            new[hidx,0,ar]+=np.roll(R,1); new[hidx,1,ar]+=np.roll(L,-1)
            psi=new
        ym.append((abs(psi)**2).sum(axis=(0,1))@ys)
    return np.array(ym),psi
if __name__=="__main__":
    import sys
    for K in (1,5,20):
        for N0 in (0.9,0.8,0.7):
            y,_=walk(lambda y:np.full_like(y,N0),0.3,60,0.1,120,K,2400)
            v=(y[-1]-y[20])/100; ve=float(dwe_safe(np.array(0.1),0.3))
            print(K,N0,"ratio walk/(N0 v_e)=",v/(N0*ve),flush=True)
