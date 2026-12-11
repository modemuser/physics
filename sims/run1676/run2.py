"""task 2: polarisation angle, analysers, CHSH on lattice qubits; axis and off axis"""
import sys, json; sys.path.insert(0,'<local-path>')
from run import *
I8=np.eye(8)
def Jtot(n1,n2): return [np.kron(Jc[n1][a],I8)+np.kron(I8,Jc[n2][a]) for a in range(3)]
CART={}
def cart(n1,n2):
    if (n1,n2) in CART: return CART[(n1,n2)]
    J=Jtot(n1,n2); J2=sum(j@j for j in J)
    w,v=np.linalg.eigh(J2); S=v[:,abs(w-2)<1e-6]
    Jr=[S.conj().T@j@S for j in J]
    wz,vz=np.linalg.eigh(Jr[2]); Z0=S@vz[:,abs(wz)<1e-6]
    Tz=Z0; Tx=-1j*np.array([J[1]@Z0[:,f] for f in range(4)]).T; Ty=1j*np.array([J[0]@Z0[:,f] for f in range(4)]).T
    CART[(n1,n2)]=(Tx,Ty,Tz)
    if (n1,n2)==('R','Lb'):   # flavour basis transported from (L,Rb) by P = T2 (x) T2^-1, which is exactly J-covariant (checked x5.py): same flavour labels for both pair types
        T0=cart('L','Rb'); PT=np.kron(T2,T2i); CART[(n1,n2)]=tuple(PT@t for t in T0)
    return CART[(n1,n2)]
def bandvec(name,p):
    B=band(name,p); return B[:,0]
def photon_states(nvec,K,sg):
    """lattice qubit of a photon of momentum sg*K*n: |-> = L(p) x Rb(p) (h=-1 along motion), |+> = R(p) x Lb(p); p = sg*K*n/2"""
    p=sg*K*np.asarray(nvec,float)/2
    return np.kron(bandvec('L',p),bandvec('Rb',p)), np.kron(bandvec('R',p),bandvec('Lb',p))
def Cmat(vec,pair):
    T=cart(*pair); return np.array([[np.vdot(T[j][:,f],vec) for f in range(4)] for j in range(3)])
def qubit_map(nvec,K,sg):
    m,pl=photon_states(nvec,K,sg)
    Cm=Cmat(m,('L','Rb')); Cp=Cmat(pl,('R','Lb'))
    u,s,vh=np.linalg.svd(Cm); f=vh[0].conj()      # reference flavour vector: that of |->
    u2,s2,vh2=np.linalg.svd(Cp)
    return dict(m=m,pl=pl,em=Cm@f,ep=Cp@f,flav_overlap=abs(np.vdot(vh[0],vh2[0])),sm=s,sp=s2)
def lin_state(q,phi):
    e=np.array([np.cos(phi),np.sin(phi),0],complex)
    A=np.stack([q['em'],q['ep']],1); c=np.linalg.lstsq(A,e,rcond=None)[0]
    resid=np.linalg.norm(A@c-e); return c/np.linalg.norm(c), resid
def op(c):
    v=c.reshape(2,1); return 2*(v@v.conj().T)-np.eye(2)
def chsh(psi,OA,OB,ang):
    a,a2,b,b2=ang
    E=lambda x,y: float(np.real(psi.conj()@np.kron(OA(x),OB(y))@psi))
    es=(E(a,b),E(a,b2),E(a2,b),E(a2,b2)); return es[0]+es[1]+es[2]-es[3], es
def task2(nvec,K):
    nvec=np.asarray(nvec,float); nvec=nvec/np.linalg.norm(nvec)
    out={'n':nvec.tolist(),'K':K}
    qA=qubit_map(nvec,K,+1); qB=qubit_map(nvec,K,-1)
    out['flavour_row_overlap_A']=float(qA['flav_overlap'])
    out['triplet_sv_minus_A']=[round(float(x),6) for x in qA['sm']]
    for lab,(vec,pair) in {'-A':(qA['m'],('L','Rb')),'+A':(qA['pl'],('R','Lb')),'-B':(qB['m'],('L','Rb')),'+B':(qB['pl'],('R','Lb'))}.items():
        J=Jtot(*pair)
        out['<J.n>_'+lab]=float(np.real(np.vdot(vec,sum(nvec[a]*J[a] for a in range(3))@vec)))
        out['<J2>_'+lab]=float(np.real(np.vdot(vec,sum(j@j for j in J)@vec)))
        out['tripletwt_'+lab]=float(np.linalg.norm(Cmat(vec,pair))**2)
    Pim=lambda vec,pair: np.kron(Pmat(pair[0]),Pmat(pair[1]))@vec
    cA_m=np.vdot(qB['pl'],Pim(qA['m'],('L','Rb'))); cA_p=np.vdot(qB['m'],Pim(qA['pl'],('R','Lb')))
    cB_m=np.vdot(qA['pl'],Pim(qB['m'],('L','Rb'))); cB_p=np.vdot(qA['m'],Pim(qB['pl'],('R','Lb')))
    out['P_image_weights']=[float(abs(z)) for z in (cA_m,cA_p,cB_m,cB_p)]
    x=cB_m*cA_m; y=cB_p*cA_p           # P|--> = x|++>, P|++> = y|-->
    res={}
    for eta in [+1,-1]:
        lam=eta*np.sqrt(x*y+0j); vv=np.array([1.0,x/lam]); vv=vv/np.linalg.norm(vv)
        psi=np.zeros(4,complex); psi[0]=vv[0]; psi[3]=vv[1]       # basis (A,B): (-,-),(-,+),(+,-),(+,+)
        OA=lambda ph: op(lin_state(qA,ph)[0]); OB=lambda ph: op(lin_state(qB,ph)[0])
        std=(0,np.pi/4,np.pi/8,3*np.pi/8)
        S,Es=chsh(psi,OA,OB,std)
        best=0; rng=np.random.default_rng(1)
        for _ in range(10):
            r=minimize(lambda z:-abs(chsh(psi,OA,OB,z)[0]),rng.uniform(0,np.pi,4),method='Nelder-Mead',options={'xatol':1e-9,'fatol':1e-12,'maxiter':3000}); best=max(best,-r.fun)
        Ecorr=[(round(float(d),4),round(chsh(psi,OA,OB,(d,0,0,0))[1][0],6)) for d in np.linspace(0,np.pi/2,5)]
        res['eta=%+d'%eta]=dict(S_std=float(S),E_std=[round(e,6) for e in Es],S_max_linear=float(best),E_vs_a_at_b0=Ecorr)
    res['analyser_resid_A']=[float(lin_state(qA,ph)[1]) for ph in (0,0.3,1.0)]
    res['P2_x*y']=complex(x*y).__repr__()
    out['result']=res; return out
if __name__=='__main__':
    allr={}
    for nv,lab in [((0.05,0.02,1),'near-axis tilt (0.05,0.02,1)'),((1,2,2),'(1,2,2)'),((1,1,1),'(1,1,1)')]:
        for K in [0.05,0.2,0.5]:
            r=task2(nv,K); allr['%s K=%g'%(lab,K)]=r
            print('==',lab,K); print({k:(round(v,6) if isinstance(v,float) else v) for k,v in r.items() if k!='result'})
            for k,v in r['result'].items(): print('  ',k,v)
    json.dump(allr,open(OUT+'results_t2.json','w'),indent=1)
