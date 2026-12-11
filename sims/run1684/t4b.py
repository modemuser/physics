import os; os.chdir('<local-path>')
os.environ.setdefault('OMP_NUM_THREADS','2')
import sys; sys.path.insert(0,'<local-path>')
from lib84 import *
import json
# Tamm-Dancoff 1 particle + 1 hole on the filled sea (exact within the sector; vacuum and 2p2h channels dropped)
def setup(N,m):
    U=build_U(N,np.full(N,m)).toarray()
    Tt,Zt=sl.schur(U,output='complex'); eps=-np.angle(np.diag(Tt))
    return U,Zt,eps
def make_K(N,Wlist,Pp,Pm):
    idx=[np.array([c*N+x for c in range(16)]) for x in range(N)]
    def K(Psi):
        out=np.zeros_like(Psi)
        for x in range(N):
            ix=idx[x]; B=Psi[np.ix_(ix,ix)]
            for W in Wlist:
                out[np.ix_(ix,ix)]+= -W@B@W + W*np.trace(W@B)
        return Pp@out@Pm
    return K
def evolve(N,m,g,T,Wkind,q0j,lr='LR',nK=8):
    U,Zt,eps=setup(N,m)
    Vp=Zt[:,eps>0]; Vm=Zt[:,eps<0]; Pp=Vp@Vp.conj().T; Pm=Vm@Vm.conj().T
    X=X16; W=X if Wkind=='X' else np.eye(16,dtype=complex)
    K=make_K(N,[W],Pp,Pm)
    x=np.arange(N); q0=2*np.pi*q0j/N
    # momentum eigenvectors of U at q0: take 16x16 k-space eigen decomposition
    Tq,Zq=sl.schur(U0k(q0,m),output='complex'); e=-np.angle(np.diag(Tq))
    Lw=lambda v: np.linalg.norm(v[:8])**2
    pv=[Zq[:,i] for i in range(16) if e[i]>0]; hv=[Zq[:,i] for i in range(16) if e[i]<0]
    # pick: p most L-like (or R), h most R-like; keep degenerate-space ambiguity honest: project then pick max
    if lr=='LR': p=max(pv,key=Lw); h=min(hv,key=Lw)
    elif lr=='LL': p=max(pv,key=Lw); h=max(hv,key=Lw)
    else: p=pv[0]; h=hv[0]
    # use the projected L-part of positive space: build the vector with max L inside the (degenerate) positive eigenspace
    def best(vs,sel):
        Q=np.array(vs).T; Pr=np.zeros((16,16)); Pr[sel,sel]=1
        M=Q.conj().T@Pr@Q; w,v=np.linalg.eigh(M); return Q@v[:,-1],w[-1]
    Lsel=np.arange(8); Rsel=np.arange(8,16)
    if lr=='LR': p,wp=best(pv,Lsel); h,wh=best(hv,Rsel)
    elif lr=='LL': p,wp=best(pv,Lsel); h,wh=best(hv,Lsel)
    p=p/np.linalg.norm(p); h=h/np.linalg.norm(h)
    # full-space orbitals
    def orb(v): return (v[:,None]*np.exp(1j*q0*x)[None,:]).reshape(16*N)/np.sqrt(N)
    P0=orb(p); H0=orb(h)
    Psi=np.outer(P0,H0.conj())
    Psi=Pp@Psi@Pm
    nrm0=np.linalg.norm(Psi); Psi/=nrm0
    kick_leak=[]
    # eigenbasis amplitudes helper
    Ep=eps[eps>0]; Em=eps[eps<0]
    def stats(Psi):
        A=Vp.conj().T@Psi@Vm   # (positive modes, negative modes)
        prob=abs(A)**2
        # momentum of each mode: expectation of translation: use phase of T eigen? compute via overlap with plane waves
        return prob
    # momentum labels of modes: apply translation operator
    Tr=np.zeros((16*N,16*N)); 
    for c in range(16):
        for xx in range(N): Tr[c*N+(xx+1)%N,c*N+xx]=1
    def qlab(V):
        # modes are eigen of U; degenerate subspaces mix momenta, so project onto q instead: use plane-wave projectors
        return None
    # instead: pair distribution over (q_p) via plane-wave projection in position space
    F=np.exp(-1j*2*np.pi*np.outer(np.arange(N),np.arange(N))/N)/np.sqrt(N)  # F[j,x]
    def qdist(Psi):
        # prob that particle has momentum index j (sum over components)
        out=np.zeros(N)
        Pr=Psi.reshape(16,N,16*N)   # particle comp,x ; hole index
        a=np.einsum('jx,cxh->cjh',F,Pr)
        return (abs(a)**2).sum((0,2))
    Lweight=np.zeros(16*N); Lweight[:8*N]=1.0
    def LR_content(Psi):
        Lp=(Lweight[:,None]*abs(Psi)**2).sum(); Rp=((1-Lweight)[:,None]*abs(Psi)**2).sum()
        Lh=(Lweight[None,:]*abs(Psi)**2).sum(); Rh=((1-Lweight)[None,:]*abs(Psi)**2).sum()
        LRc=((Lweight[:,None])*(1-Lweight)[None,:]*abs(Psi)**2).sum(); RLc=(((1-Lweight)[:,None])*Lweight[None,:]*abs(Psi)**2).sum()
        LLc=((Lweight[:,None])*Lweight[None,:]*abs(Psi)**2).sum(); RRc=(((1-Lweight)[:,None])*(1-Lweight)[None,:]*abs(Psi)**2).sum()
        return dict(p_L=float(Lp),p_R=float(Rp),h_L=float(Lh),h_R=float(Rh),L_antiR=float(LRc),R_antiL=float(RLc),L_antiL=float(LLc),R_antiR=float(RRc))
    res=dict(N=N,m=m,g=g,T=T,vertex=Wkind,q0=q0,pair=lr)
    res['initial']=LR_content(Psi); res['initial_qdist_top']=sorted([(int(j),float(v)) for j,v in enumerate(qdist(Psi)) if v>1e-6],key=lambda t:-t[1])[:3]
    # annihilation vertex strength  <0| W_x |p h>: per site  h^dagger W p (plane waves)
    ann=float(abs(sum(np.vdot(H0[idx_],W@P0[idx_]) if False else 0 for idx_ in [0])))
    ann=float(abs(np.vdot(h,W@p)))
    res['vertex_h^dag W p (per site, k-space)']=ann
    res['<E_pair>_initial']=float(np.real(np.vdot(Psi.reshape(-1),(np.diag(eps_full:=None) if False else 0) if False else 0)) if False else 0)
    Evals=None
    A0=Vp.conj().T@Psi@Vm
    Epair=(Ep[:,None]-Em[None,:])
    res['E_pair_initial']=float((abs(A0)**2*Epair).sum())
    traj=[]
    for t in range(T):
        Psi=U@Psi@U.conj().T
        # kick exp(-i g K_P)
        term=Psi; acc=Psi.copy()
        for n in range(1,nK+1):
            term=(-1j*g/n)*K(term); acc=acc+term
        Psi=acc
        if (t+1)%max(1,T//5)==0 or t==T-1:
            A=Vp.conj().T@Psi@Vm
            traj.append(dict(t=t+1,norm=float(np.linalg.norm(Psi)**2),E=float((abs(A)**2*Epair).sum()/(abs(A)**2).sum()),
                             overlap_initial=float(abs(np.vdot(np.outer(P0,H0.conj()).reshape(-1),Psi.reshape(-1)))**2/ (nrm0**2)),**LR_content(Psi/np.linalg.norm(Psi))))
    res['traj']=traj
    qd=qdist(Psi/np.linalg.norm(Psi)); res['final_qdist_top']=sorted([(int(j),float(v)) for j,v in enumerate(qd) if v>1e-4],key=lambda t:-t[1])[:6]
    A=Vp.conj().T@Psi@Vm; pr=abs(A)**2/ (abs(A)**2).sum()
    # distribution of pair energy E=eps_p-eps_m
    Ebins=np.round(Epair,2)
    res['E_pair_hist']=[(float(e),float(pr[Ebins==e].sum())) for e in sorted(set(Ebins[pr>1e-5]))][:12] if False else None
    ev=np.unique(np.round(Epair[pr>1e-4],2)); res['E_pair_values_with_weight>1e-4']=[float(v) for v in ev][:12]
    return res
if __name__=='__main__':
    allr=[]
    for (m,q0j,lr,W,g) in ((0.25,0,'LR','X',0.3),(0.25,3,'LR','X',0.3),(0.25,3,'LR','D',0.3),(0.0,3,'LR','X',0.3),(0.0,3,'LR','D',0.3),(0.0,3,'LL','D',0.3),(0.25,3,'LL','X',0.3)):
        r=evolve(16,m,g,60,W,q0j,lr); allr.append(r)
        print(json.dumps({k:v for k,v in r.items() if k not in ('traj',)},default=str)); print('  final',{k:round(v,4) for k,v in r['traj'][-1].items()},flush=True)
    json.dump(allr,open('results_t4b.json','w'),indent=1,default=str)
