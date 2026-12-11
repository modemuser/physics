# delay-line spinor walk: one event per visit, hold 1/N(y) ticks per visit (reading A), place-coordinate chain
import numpy as np, json, sys
from lib import *
def run(M,x_ref,m,sig,q0,T,L=None,hold=True,ens=True):
    F=Field(M,x_ref)
    L=L or int(10*sig)*2+ int(abs(q0)*0+0)+400
    ys=np.arange(-L//2, L//2+1)   # place index relative to the start
    n=len(ys)
    D=1.0/F.N_y(np.clip(ys,-300,300).astype(float)) if hold else np.ones(n)
    S=np.concatenate([[0],np.cumsum(D-1.0)])
    h=(np.floor(S[1:]+1e-12)-np.floor(S[:-1]+1e-12)).astype(int)
    HM=int(h.max())
    # state psi[s,c,y]
    psi=np.zeros((HM+1,2,n),complex)
    # Gaussian on upper band at mean q0 (band e^{-i w}: spinor eigvec of coin-shift at q)
    kk=np.fft.fftfreq(n,1.0)*2*np.pi
    amp=np.exp(-(kk-q0)**2*sig**2)   # |psi(k)|^2 ~ exp(-2 sigk^2... ) sigma_y = sig
    # eigenvector of W(q)=diag(e^{-iq},e^{iq}) [[cos m, i sin m],[i sin m, cos m]]
    vecs=np.zeros((2,n),complex)
    for j,k in enumerate(kk):
        W=np.diag([np.exp(-1j*k),np.exp(1j*k)])@np.array([[np.cos(m),1j*np.sin(m)],[1j*np.sin(m),np.cos(m)]])
        ev,V=np.linalg.eig(W); w=-np.angle(ev); i=np.argmax(w); vecs[:,j]=V[:,i]
        # fix phase gauge continuity: make first comp real positive-ish
        vecs[:,j]*=np.exp(-1j*np.angle(vecs[0,j]+1e-30))
    # position-space: place at index centre
    psik=amp*np.exp(-1j*kk*(0))   # centred at index 0 -> shift to centre
    cen=n//2
    for c in range(2):
        f=np.fft.ifft(psik*vecs[c])  # located at index 0 (wrap) -> roll to centre
        psi[0,c]=np.roll(f,cen)
    psi/=np.sqrt((abs(psi)**2).sum())
    c_,s_=np.cos(m),1j*np.sin(m)
    ymean=[(abs(psi)**2).sum(axis=(0,1))@ys]
    for t in range(T):
        new=np.zeros_like(psi)
        # held components
        for s_i in range(1,HM+1): new[s_i-1]+=psi[s_i]
        # active (s=0)
        R=c_*psi[0,0]+s_*psi[0,1]; Lc=s_*psi[0,0]+c_*psi[0,1]
        Rs=np.roll(R,1); Ls=np.roll(Lc,-1)    # R to y+1, L to y-1
        # arriving at place y gets slot h[y]
        for hh in range(HM+1):
            mask=(h==hh)
            new[hh,0]+=np.where(mask,Rs,0); new[hh,1]+=np.where(mask,Ls,0)
        psi=new
        ymean.append((abs(psi)**2).sum(axis=(0,1))@ys)
    norm=(abs(psi)**2).sum()
    edge=(abs(psi[:,:,:30])**2).sum()+(abs(psi[:,:,-30:])**2).sum()
    res=dict(ymean=np.array(ymean),norm=norm,edge=edge)
    if ens:
        e,_=ensemble(F,m,0.0,sig/np.sqrt(1),q0,1/(2*sig*1.0)*1.0,T,ns=4000,dt=0.5)
        res['ens']=e
    return F,res
if __name__=="__main__":
    out=[]
    for (M,x0,m,sig,q0,T) in [(100,500,0.3,40,0.0,500),(100,500,0.6,40,0.0,500),(100,500,0.1,60,0.0,500),(200,500,0.3,40,0.0,500),(100,500,0.3,40,0.1,500)]:
        F,r=run(M,x0,m,sig,q0,T)
        # point-particle mean-momentum law
        pt=point(F,m,0.0,q0,T)
        d=r['ymean']-r['ymean'][0]; de=r['ens']-r['ens'][0]; dp=pt-pt[0]
        print(f"M={M} x0={x0} m={m} sig={sig} q0={q0} T={T}: walk dy={d[-1]:.4f} ens dy={de[-1]:.4f} point dy={dp[-1]:.4f} walk/ens={d[-1]/de[-1]:.4f} walk/pt={d[-1]/dp[-1]:.4f} norm={r['norm']:.12f} edge={r['edge']:.1e}",flush=True)
        for Tm in (100,200,300,400,500):
            if Tm<=T: print(f"    t={Tm}: walk {d[Tm]:.4f} ens {de[Tm]:.4f} ratio {d[Tm]/de[Tm]:.4f}")
        out.append(dict(M=M,x0=x0,m=m,sig=sig,q0=q0,T=T,walk=d.tolist(),ens=de.tolist(),pt=dp.tolist()))
    json.dump(out,open('results_B1.json','w'))
