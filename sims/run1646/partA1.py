"""run1646 part A1: E1 corrected. The time-part share |<u|psi>|^2 is constant because u is an eigenvector. The beat is in the
forward-minus-backward weight of a state that is a superposition of the two mobile rest states: psi0 = (u+w)/sqrt2 (all weight on the forward links).
Writes resA1.json"""
import numpy as np, json
V=np.array([(1,0,0),(0,1,0),(0,0,1),(-1,-1,-1),(-1,0,0),(0,-1,0),(0,0,-1),(1,1,1)])
REV=np.array([(l+4)%8 for l in range(8)]); J=np.ones((8,8))/8
def Sth(th): return np.exp(-1j*th)*J-np.exp(1j*th)*(np.eye(8)-J)
def bloch(q,th):
    S=Sth(th); U=np.zeros((8,8),complex)
    for l in range(8): U[REV[l],:]=np.exp(-1j*np.dot(q,V[l]))*S[l,:]
    return U
u=np.ones(8)/np.sqrt(8); w=np.concatenate([np.ones(4),-np.ones(4)])/np.sqrt(8)
FB=np.diag(np.concatenate([np.ones(4),-np.ones(4)]))
out={}
for th in (0.02,0.05,0.1,0.3,0.6,1.0,np.pi/2-0.01,np.pi/2):
    U=bloch(np.zeros(3),th)
    psi=(u+w)/np.sqrt(2); T=int(max(60,8*np.pi/th)); f=[]
    for t in range(T):
        f.append(float(np.real(np.vdot(psi,FB@psi)))); psi=U@psi
    f=np.array(f); ts=np.arange(T)
    best=min(np.linspace(0.005,3.2,6000),key=lambda Om: np.sum((f-np.cos(Om*ts))**2))
    # zero crossings of f -> swaps forward<->backward per tick
    zc=int(np.sum(f[:-1]*f[1:]<0)); 
    out[f'{th:.4f}']=dict(Omega=float(best),Omega_over_th=float(best/th),swaps_per_tick=zc/T,theory_th_over_pi=th/np.pi,T=T,fmax=float(f.max()),fmin=float(f.min()))
    print(round(th,4),out[f'{th:.4f}'])
# band eigenstate: fwd-bwd and time share vs k (positive mobile band) at th=0.3: constant in time by construction; amplitude of beat of a +- superposition at k:
def mobile_pair(q,th):
    U=bloch(q,th); lam,Vv=np.linalg.eig(U); ov=np.abs(Vv.conj().T@u)**2
    order=np.argsort(-ov)[:2]; return lam[order],Vv[:,order]
rows=[]
for th in (0.1,0.5):
    for kk in (0.0,0.05,0.2,0.5):
        q=np.array([kk,0,0.]); lam,Vm=mobile_pair(q,th)
        # beat amplitude of the observable FB in the superposition (v1+v2)/sqrt2 : 2 Re(<v1|FB|v2>)/... = |<v1|FB|v2>|*... ; and diagonal values
        v1=Vm[:,0]/np.linalg.norm(Vm[:,0]); v2=Vm[:,1]/np.linalg.norm(Vm[:,1])
        d1=np.real(np.vdot(v1,FB@v1)); d2=np.real(np.vdot(v2,FB@v2)); off=abs(np.vdot(v1,FB@v2))
        rows.append(dict(th=th,k=kk,fb_band1=float(d1),fb_band2=float(d2),beat_amp=float(off),dE=float(abs(np.angle(lam[0]/lam[1])))))
        print(rows[-1])
out['band_rows']=rows
json.dump(out,open('<local-path>','w'),indent=1)
