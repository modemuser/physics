# Test C (cont.): speed of the shifted (bound) level vs clock period P and coupling g, small K
import sys; sys.path.insert(0,'<local-path>')
from C1 import *
def shifted(K,g,P,share=0.5,dirn=(0,0,1)):
    d=np.array(dirn,float); d/=np.linalg.norm(d); ka=K*share*d; kb=K*(1-share)*d
    U0,Pi=build(ka,kb,P)
    W=(np.eye(P*64)+(np.exp(-1j*g)-1)*Pi)@U0
    ev,V=np.linalg.eig(W); ph=np.angle(ev)
    w0=wlaw(S4,ka,0)+wlaw(S4,kb,0)
    lam,Z=np.linalg.eig(U0[:64,:64]); idx=np.where(abs(np.angle(lam)-w0)<1e-9)[0]
    Qo=np.zeros((P*64,len(idx)),complex); Qo[:64,:]=np.linalg.qr(Z[:,idx])[0]
    wts=np.array([np.linalg.norm(Qo.conj().T@V[:,i])**2/np.vdot(V[:,i],V[:,i]).real for i in range(len(ev))])
    # exclude the decoupled free partner (contact amplitude zero): pick the top-weight level whose contact amplitude is nonzero
    best=None
    for i in np.argsort(-wts)[:6]:
        v=V[:,i]/np.linalg.norm(V[:,i]); eta=v.reshape(P,64).sum(axis=0)/np.sqrt(P)
        if np.linalg.norm(eta)**2>1e-8: best=(float(ph[i]),float(wts[i]),float(np.linalg.norm(eta)**2)); break
    return w0,best
if __name__=='__main__':
  out={}
  for g in (0.5,np.pi):
    for P in (6,10,12,15,20,30):
        row=[]
        for K in (0.025,0.05):
            w0,b=shifted(K,g,P)
            row.append((K,b[0],b[0]/(0.5*K),b[1]))
        out['g%.2f_P%d'%(g,P)]=row
        print('g=%.2f P=%d: (K, phase, phase/cK, weight on cluster)'%(g,P),[tuple(round(x,5) for x in r) for r in row]); sys.stdout.flush()
  json.dump(out,open('sims/run1720/C3.json','w'),indent=1)
