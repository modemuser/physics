# Weyl-ordered quantisation of H_obs = (N w + w N)/2 on a place grid: high-precision control (Ehrenfest/orders), scalar band
import numpy as np, json
from lib import *
def run(M,x0,m,sig,q0,T,n=2048,dt=0.05):
    F=Field(M,x0)
    ys=np.arange(n)-n//2; ys=ys.astype(float)
    Ng=F.N_y(ys); kk=np.fft.fftfreq(n)*2*np.pi; wk=we(kk,m)
    psi=np.exp(-ys**2/(4*sig**2)+1j*q0*ys); psi/=np.linalg.norm(psi)   # |psi|^2 sigma_y = sig
    def Hp(p): return 0.5*(Ng*np.fft.ifft(wk*np.fft.fft(p))+np.fft.ifft(wk*np.fft.fft(Ng*p)))
    out=[(abs(psi)**2)@ys]; nst=int(round(1/dt))
    for t in range(T):
        for _ in range(nst):   # RK4 for -i H
            f=lambda p:-1j*Hp(p)
            k1=f(psi);k2=f(psi+.5*dt*k1);k3=f(psi+.5*dt*k2);k4=f(psi+dt*k3)
            psi=psi+dt/6*(k1+2*k2+2*k3+k4)
        out.append((abs(psi)**2)@ys)
    return F,np.array(out),np.linalg.norm(psi)
if __name__=="__main__" and False:
    res=[]
    for (M,x0,m,sig,q0,T) in [(200,500,0.3,40,0.0,500),(200,500,0.3,80,0.0,500),(200,500,0.3,20,0.0,500),(200,500,0.6,40,0.0,500),(200,500,0.1,40,0.0,500),(400,500,0.3,40,0.0,500),(200,500,0.3,40,0.1,500)]:
        F,w,nm=run(M,x0,m,sig,q0,T)
        e,_=ensemble(F,m,0.0,sig,q0,1/(2*sig),T,ns=20000,dt=0.5)
        pt=point(F,m,0.0,q0,T,dt=0.25)
        d=w-w[0]; de=e-e[0]; dp=pt-pt[0]
        print(f"M={M} x0={x0} m={m} sig={sig} q0={q0}: weyl {d[-1]:.6f} ens {de[-1]:.6f} point {dp[-1]:.6f} weyl/ens-1={d[-1]/de[-1]-1:+.2e} weyl/pt-1={d[-1]/dp[-1]-1:+.2e} norm={nm:.12f}",flush=True)
        res.append(dict(M=M,x0=x0,m=m,sig=sig,q0=q0,weyl=d[-1],ens=de[-1],pt=dp[-1]))
    json.dump(res,open('results_B2.json','w'))
