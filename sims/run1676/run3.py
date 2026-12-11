"""task 2 (second construction): the common-flavour photon qubit. All four walkers carry the same k=0 flavour f0 (a source that does not tell flavours apart);
R(p) := T2 L(-p); the antiparticle of L at p has the matrix V_L(-p), so its states are those of L at -p (same for R).
|->_{+K} = W(L,p) x T2 W(L,p)  (h=-1);  |+>_{+K} = T2 W(L,-p) x W(L,-p)  (h=+1);  at -K: p -> -p.
W(L,p) = normalised projection of the helicity-down spinor along p (flavour f0, k=0 gauge) on the positive-energy space of V_L(p)."""
import sys, json; sys.path.insert(0,'<local-path>')
from run2 import *
import scipy.linalg as sla
T2i=np.linalg.inv(T2)
w,v=np.linalg.eigh(JL[2]); U=v[:,abs(w-0.5)<1e-6]          # J_z=+1/2 space of L's spin-1/2 sector, 2 flavours
Jm=JL[0]-1j*JL[1]
def spinor_down_along(p,f):
    u=U[:,f] if np.isscalar(f) else U@np.asarray(f,complex)
    d=Jm@u; d=d/np.linalg.norm(d)
    pn=np.linalg.norm(p); ph=p/pn
    z=np.array([0,0,1.0]); ax=np.cross(z,ph); s=np.linalg.norm(ax)
    if s<1e-14: return d if ph[2]>0 else u/np.linalg.norm(u)   # along -z: helicity -1/2 = J_z=+1/2 = u
    ax=ax/s; al=np.arccos(np.clip(ph@z,-1,1))
    R=sla.expm(-1j*al*sum(ax[a]*JL[a] for a in range(3)))
    return R@d
def posproj(name,p):
    V=chi(name,p)[0]; T,Z=sla.schur(V.astype(complex),output='complex'); ph=np.angle(np.diag(T)); th=theta(p); om=oms(p)
    idx=[i for i in range(8) if min(abs(ph[i]+th),abs(ph[i]+om))<0.1*th]
    B=Z[:,idx]; return B
def W(p,f):
    B=posproj('L',p); s=spinor_down_along(p,f); c=B.conj().T@s; wt=np.linalg.norm(c)**2
    return B@c/np.linalg.norm(c), wt, B.shape[1]
def photon(nvec,K,sg,f):
    p=sg*K*np.asarray(nvec,float)/2
    a,wa,na=W(p,f); b,wb,nb=W(-p,f)
    m=np.kron(a,T2@a); pl=np.kron(T2@b,b)
    return m,pl,(wa,wb,na,nb)
def frame(n):
    e1=np.array([1.0,0,0])-n[0]*n; 
    if np.linalg.norm(e1)<1e-8: e1=np.array([0,1.0,0])-n[1]*n
    e1/=np.linalg.norm(e1); return e1,np.cross(n,e1)
def lin_state(q,phi,fr):
    e=(np.cos(phi)*fr[0]+np.sin(phi)*fr[1]).astype(complex)
    A=np.stack([q['em'],q['ep']],1); c=np.linalg.lstsq(A,e,rcond=None)[0]
    return c/np.linalg.norm(c), np.linalg.norm(A@c-e)
def qmap(m,pl):
    Cm=Cmat(m,('L','Rb')); Cp=Cmat(pl,('R','Lb'))
    u,s,vh=np.linalg.svd(Cm); fr=vh[0].conj(); u2,s2,vh2=np.linalg.svd(Cp)
    return dict(m=m,pl=pl,em=Cm@fr,ep=Cp@fr,flav_overlap=abs(np.vdot(vh[0],vh2[0])),sm=s,sp=s2)
def task(nvec,K,f,verbose=False):
    nvec=np.asarray(nvec,float); nvec=nvec/np.linalg.norm(nvec)
    mA,pA,infoA=photon(nvec,K,+1,f); mB,pB,infoB=photon(nvec,K,-1,f)
    qA=qmap(mA,pA); qB=qmap(mB,pB)
    out={'n':nvec.round(4).tolist(),'K':K,'f0':str(f),'walker_projection_weight':float(infoA[0]),'posenergy_dim':int(infoA[2]),'flav_overlap':float(qA['flav_overlap']),
         'triplet_wt_minus':float(np.linalg.norm(Cmat(mA,('L','Rb')))**2),'triplet_wt_plus':float(np.linalg.norm(Cmat(pA,('R','Lb')))**2)}
    Jn=lambda vec,pair: float(np.real(np.vdot(vec,sum(nvec[a]*Jtot(*pair)[a] for a in range(3))@vec)))
    out['<J.n>_-']=Jn(mA,('L','Rb')); out['<J.n>_+']=Jn(pA,('R','Lb'))
    out['norms']=[float(np.linalg.norm(x)) for x in (mA,pA,mB,pB)]
    # the lattice P is exact on these states: P|->_+ = |+>_-, P|+>_+ = |->_-
    P1=np.kron(T2,T2i); P2=np.kron(T2i,T2)     # (L,Rb)->(R,Lb) and (R,Lb)->(L,Rb)
    out['P_exact_err']=float(max(np.abs(P1@mA-pB).max(),np.abs(P2@pA-mB).max(),np.abs(P1@mB-pA).max(),np.abs(P2@pB-mA).max()))
    fr=frame(nvec)
    # overlap <-|+> same photon
    # energies of the states (expectation of -phase of the pair tick): lattice birefringence
    def Epair(vec,n1,n2,p):
        V1=chi(n1,p)[0]; V2=chi(n2,p)[0]
        H=np.kron(-1j*sla.logm(V1),np.eye(8))+np.kron(np.eye(8),-1j*sla.logm(V2)); return float(np.real(np.vdot(vec,-H@vec)))   # energy = -phase
    pp=K*nvec/2
    out['E_minus']=Epair(mA,'L','Rb',pp); out['E_plus']=Epair(pA,'R','Lb',pp)
    # P eigen-state: P|-,-> = x|++>, P|++> = y|-->   (x=y=1 here)
    x=np.vdot(pB,P1@mA)*np.vdot(pA,P1@mB)   # P|-,-> = x |+,+>
    y=np.vdot(mB,P2@pA)*np.vdot(mA,P2@pB)   # P|+,+> = y |-,->
    res={}
    for eta in [+1,-1]:
        lam=eta*np.sqrt(x*y+0j); vv=np.array([1.0,x/lam]); vv/=np.linalg.norm(vv)
        psi=np.zeros(4,complex); psi[0]=vv[0]; psi[3]=vv[1]
        OA=lambda ph: op(lin_state(qA,ph,fr)[0]); OB=lambda ph: op(lin_state(qB,ph,fr)[0])
        std=(0,np.pi/4,np.pi/8,-np.pi/8)
        S,Es=chsh(psi,OA,OB,std)
        best=0; rng=np.random.default_rng(3)
        for _ in range(8):
            r=minimize(lambda z:-abs(chsh(psi,OA,OB,z)[0]),rng.uniform(0,np.pi,4),method='Nelder-Mead',options={'xatol':1e-10,'fatol':1e-13,'maxiter':4000}); best=max(best,-r.fun)
        Ecorr=[(round(float(d),4),round(chsh(psi,OA,OB,(d,0,0,0))[1][0],6)) for d in np.linspace(0,np.pi/2,5)]
        res['eta=%+d'%eta]=dict(S_std=float(S),E_std=[round(e,6) for e in Es],S_max_linear=float(best),E_vs_a_b0=Ecorr)
    res['analyser_resid_A']=[float(lin_state(qA,ph,fr)[1]) for ph in (0,0.3,1.0)]
    out['result']=res; return out
if __name__=='__main__':
    allr={}
    for nv,lab in [((0,0,1),'axis z'),((0.05,0.02,1),'tilt'),((1,2,2),'(1,2,2)'),((1,1,1),'(1,1,1)')]:
        for f in [0,[1,1]]:
            for K in [0.05,0.2,0.5,1.0,2.0]:
                try: r=task(nv,K,f)
                except Exception as e: print('ERR',lab,K,f,repr(e)); continue
                allr['%s f=%s K=%g'%(lab,f,K)]=r
                print('==',lab,'f0',f,'K',K); print({k:(round(v,7) if isinstance(v,float) else v) for k,v in r.items() if k!='result'})
                for k,v in r['result'].items(): print('  ',k,v)
    json.dump(allr,open(OUT+'results_t3.json','w'),indent=1)
