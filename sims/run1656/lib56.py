import sys
sys.path.insert(0,'<local-path>')
from lib54 import *
def Vst(k):
    k=np.asarray(k,float)
    return Rev@blk(prod_order(k,(0,1,2)),prod_order(k,(2,1,0)))@S8
def theta(k): return 0.5*np.arccos(np.prod(np.cos(k)))
def bands(k):
    """returns dict of eigenvectors: w (omega pair), tp (+theta),tm, qp (pi-theta?),.. by phase matching"""
    U=Vst(k); ev,V=np.linalg.eig(U)
    # make unitary-orthonormal within degenerate groups via Schur
    from scipy.linalg import schur
    T,Z=schur(U,output='complex'); ev=np.diag(T); V=Z
    ph=np.angle(ev); th=theta(k)
    tgt={'zero':0.0,'pi':np.pi,'wp':omnet(k),'wm':-omnet(k),'tp':th,'tm':-th,'qp':np.pi-th,'qm':-(np.pi-th)}
    out={}; used=set()
    for n,t in tgt.items():
        d=[abs(np.exp(1j*p)-np.exp(1j*t)) if i not in used else 9 for i,p in enumerate(ph)]
        i=int(np.argmin(d)); used.add(i); out[n]=(V[:,i],ph[i],d[i])
    return out
def sector_basis():
    """isometry phi (8x3) onto the -1 sector at k=0 with G_a = (1/2) S_a, (S_a)_bc = -i eps_abc"""
    U0=Vst(np.zeros(3)); w,V=np.linalg.eigh((U0+U0.T)/2)
    Vm=V[:,:3].astype(complex)   # -1 sector
    h=1e-5; G=[]
    for a in range(3):
        e=np.zeros(3); e[a]=h
        d=(Vst(e)-Vst(-e))/(2*h)
        G.append(1j*Vm.conj().T@d@Vm)
    # S_a = 2 G_a ; find Cartesian basis: e_a null vector of S_a
    S=[2*g for g in G]
    es=[]
    for a in range(3):
        w_,v_=np.linalg.eigh(S[a]); es.append(v_[:,np.argmin(abs(w_))])
    # fix relative phases: (S_a)_{bc} = -i eps_abc  => <e_b|S_a|e_c> = -i eps_abc
    # phase e_y so that <e_y|S_x|e_z> = -i (a=x,b=y,c=z : eps=+1)
    for (b,c,a) in ((1,2,0),):
        pass
    M=np.array(es).T  # 3x3 columns e_a
    # adjust phases
    def el(a,b,c): return M[:,b].conj()@S[a]@M[:,c]
    # target <e_y|S_x|e_z> = -i
    ph=el(0,1,2)/(-1j); M[:,2]=M[:,2]*np.conj(ph/abs(ph))**-1 if False else M[:,2]/(ph/abs(ph))
    ph=el(1,2,0)/(-1j); M[:,0]=M[:,0]/(ph/abs(ph))
    ph=el(2,0,1)/(-1j); M[:,1]=M[:,1]/(ph/abs(ph))
    S2=[[[M[:,b].conj()@S[a]@M[:,c] for c in range(3)] for b in range(3)] for a in range(3)]
    eps=np.zeros((3,3,3)); eps[0,1,2]=eps[1,2,0]=eps[2,0,1]=1; eps[0,2,1]=eps[2,1,0]=eps[1,0,2]=-1
    err=max(abs(np.array(S2[a])-(-1j*eps[a])).max() for a in range(3))
    P_=Vm@M; P_=np.sign(P_.real)/np.sqrt(8)+0j
    return P_, err
