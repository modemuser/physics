# Test C: two walkers each with a Z_P clock (P=30, one step per hop); contact only when the clocks agree.
# Sector (ka,kb) fixed (the contact does not see x), nu_tot = 0: relative clock frequency mu_j = 2 pi j/P, j in Z_P.
import sys; sys.path.insert(0,'<local-path>')
from libB import *
import json
S4=frame12(); c=0.5; n8=8
V8=np.vstack([S4,-S4])
def hel_weights(eta,nvec):
    # tensor sum eta_ab sym(v_a v_b); helicity about nvec via rotation generator on R^3 x R^3
    n=nvec/np.linalg.norm(nvec)
    A=np.array([[0,-n[2],n[1]],[n[2],0,-n[0]],[-n[1],n[0],0]]); a=-1j*A; I=np.eye(3)
    Jr=np.kron(a,I)+np.kron(I,a); ev,V=np.linalg.eigh(Jr)
    E=eta.reshape(8,8)
    T=sum(E[i,j]*(np.outer(V8[i],V8[j])+np.outer(V8[j],V8[i]))/2 for i in range(8) for j in range(8)).ravel()
    tot=np.vdot(T,T).real
    if tot<1e-20: return None,tot
    cc=V.conj().T@T
    return [round(float(np.sum(abs(cc[abs(ev-m)<1e-9])**2)/tot),3) for m in range(-2,3)],float(tot)
def build(ka,kb,P,nu_tot=0.0):
    mus=2*np.pi*np.arange(P)/P
    blocks=[np.kron(Up(pvec(S4,ka,nu_tot/2+m)),Up(pvec(S4,kb,nu_tot/2-m))) for m in mus]
    U0=np.zeros((P*64,P*64),complex)
    for j,B in enumerate(blocks): U0[j*64:(j+1)*64,j*64:(j+1)*64]=B
    v0=np.ones((P,1))/np.sqrt(P)           # |T_rel=0> in the clock-frequency basis
    Pi=np.kron(v0@v0.T,np.eye(64))
    return U0,Pi
def levels(K,dirn,g,P=30,share=0.5,nu_tot=0.0):
    d=np.array(dirn,float); d/=np.linalg.norm(d)
    ka=K*share*d; kb=K*(1-share)*d
    U0,Pi=build(ka,kb,P,nu_tot)
    W=(np.eye(P*64)+(np.exp(-1j*g)-1)*Pi)@U0
    ev,V=np.linalg.eig(W)
    # free reference
    ev0,V0=np.linalg.eig(U0)
    return ev,V,ev0,V0,ka,kb
if __name__=='__main__':
    P=30
    out={}
    for dirn in ([0,0,1],):
        for g in (0.1,0.5,1.0,np.pi):
            for K in (0.05,0.1,0.2,0.4,0.8):
                ev,V,ev0,V0,ka,kb=levels(K,dirn,g,P)
                ph=np.angle(ev); ph0=np.angle(ev0)
                cK=c*K
                # free light-pair level: phase 2 w(K/2) (+,+, j=0 mu=0): nearest free phase to +cK among j=0 block... use the global free nearest to cK
                tgt0=ph0[np.argmin(abs(ph0-cK))]
                # perturbed: the level with largest overlap with the free eigenvector(s) at tgt0 (degenerate cluster)
                idx0=np.where(abs(ph0-tgt0)<1e-8)[0]
                Q=V0[:,idx0]; Qo,_=np.linalg.qr(Q)
                wts=np.array([np.linalg.norm(Qo.conj().T@V[:,i])**2/np.vdot(V[:,i],V[:,i]).real for i in range(len(ev))])
                order=np.argsort(-wts)[:4]
                out['g%.3f_K%.2f'%(g,K)]=dict(free=float(tgt0),free_over_cK=float(tgt0/cK),deg=int(len(idx0)),top=[(float(ph[i]),float(wts[i])) for i in order],top_over_cK=[float(ph[i]/cK) for i in order])
                print('g=%.2f K=%.2f free %.5f (%.4f cK, deg %d)  top levels (phase/cK, weight on the free light cluster):'%(g,K,tgt0,tgt0/cK,len(idx0)),[(round(float(ph[i]/cK),4),round(float(wts[i]),3)) for i in order])
    json.dump(out,open('sims/run1720/C1.json','w'),indent=1)
