# Test C (cont.): the shifted level below the light cluster: speed, offset, dependence on sharing and on the clock period P, helicity of the contact amplitude, swap parity
import sys; sys.path.insert(0,'<local-path>')
from C1 import *
import scipy.linalg as sl
def analyse(K,dirn,g,P,share):
    d=np.array(dirn,float); d/=np.linalg.norm(d); ka=K*share*d; kb=K*(1-share)*d
    U0,Pi=build(ka,kb,P)
    W=(np.eye(P*64)+(np.exp(-1j*g)-1)*Pi)@U0
    ev,V=np.linalg.eig(W); ph=np.angle(ev)
    # free cluster at cK: j=0 block states with phase = w(ka)+w(kb)
    w0=wlaw(S4,ka,0)+wlaw(S4,kb,0)
    lam,Z=np.linalg.eig(U0[:64,:64])      # j=0 block, labels
    idx=np.where(abs(np.angle(lam)-w0)<1e-9)[0]
    Qo=np.zeros((P*64,len(idx)),complex); Qo[:64,:]=np.linalg.qr(Z[:,idx])[0]
    wts=np.array([np.linalg.norm(Qo.conj().T@V[:,i])**2/np.vdot(V[:,i],V[:,i]).real for i in range(len(ev))])
    order=np.argsort(-wts)[:3]
    rows=[]
    for i in order:
        v=V[:,i]/np.linalg.norm(V[:,i]); psi=v.reshape(P,64)
        eta=psi.sum(axis=0)/np.sqrt(P)            # contact amplitude on the labels
        hw,tot=hel_weights(eta,d)
        # swap parity: |j,a,b> -> |-j,b,a>
        sw=np.zeros_like(psi)
        for j in range(P): sw[(-j)%P]=psi[j].reshape(8,8).T.reshape(64)
        par=np.vdot(psi.ravel(),sw.ravel()).real
        rows.append(dict(phase=float(ph[i]),over_cK=float(ph[i]/(c*K)),delta=float(c*K-ph[i]),wt=float(wts[i]),helicity_m_minus2_to_2=hw,contact_norm2=float(tot),swap_parity=float(par)))
    return w0,rows
out={}
for (K,share,g,P) in [(0.2,0.5,0.5,30),(0.2,0.4,0.5,30),(0.2,0.3,0.5,30),(0.2,0.2,0.5,30),(0.2,0.1,0.5,30),(0.2,0.5,0.5,10),(0.2,0.5,0.5,20),(0.2,0.5,0.5,15),(0.2,0.5,0.5,60)]:
    w0,rows=analyse(K,[0,0,1],g,P,share)
    out['K%.1f_sh%.1f_g%.1f_P%d'%(K,share,g,P)]=rows
    print('K=%.1f share=%.1f g=%.1f P=%d  free %.5f (cK=%.5f)'%(K,share,g,P,w0,c*K))
    for r in rows: print('   phase %.5f  delta=cK-phase %.5f  weight %.3f  helicity(-2..2) %s  |contact|^2 %.3g  swap parity %.3f'%(r['phase'],r['delta'],r['wt'],r['helicity_m_minus2_to_2'],r['contact_norm2'],r['swap_parity']))
    sys.stdout.flush()
json.dump(out,open('sims/run1720/C2.json','w'),indent=1)
