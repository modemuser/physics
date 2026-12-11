"""run 1676: what makes an entangled light pair; CHSH on lattice states. Run from anywhere; writes results.json here."""
import sys, json; sys.path.insert(0,'<local-path>')
from lib1659 import *
from scipy.optimize import minimize
OUT='<local-path>'
T2i=np.linalg.inv(T2)
Jc={'L':JL,'R':JR,'Lb':[-np.conj(j) for j in JL],'Rb':[-np.conj(j) for j in JR]}
swap={'L':'R','R':'L','Lb':'Rb','Rb':'Lb'}
def Pmat(name): return T2 if name in('L','Lb') else T2i      # L->R and Lb->Rb by T2, back by T2^-1 (involution)
def band(name,p,flav=None):
    """positive-energy eigenspace (eigenphase -theta) of the tick of this type at momentum p; 2-dim on a cube axis, 1-dim off axis (theta band)"""
    V,J,Q=chi(name,p); th=theta(p)
    M=V-np.exp(-1j*th)*np.eye(8); u,s,vh=np.linalg.svd(M); B=vh.conj().T[:,s<1e-9]; return B
# ---------------------------------------------------------------- Task 1: invariant subspace on a cube axis, 4 walkers, 256 dim
def task1(K):
    pz=np.array([0,0,K/2.0]); types=['L','R','Lb','Rb']
    # basis per (type,sign): + side arbitrary orthonormal null-space basis; - side defined as the P image (so P maps flavour label to itself)
    Bs={}
    for t in types: Bs[(t,+1)]=band(t,pz)
    for t in types: Bs[(swap[t],-1)]=Pmat(t)@Bs[(t,+1)]
    # check that these are positive-energy bands at -p
    err=max(np.abs(chi(t,-pz)[0]@Bs[(t,-1)]-np.exp(-1j*theta(pz))*Bs[(t,-1)]).max() for t in types)
    # per slot: 4-dim space (type in particle/antiparticle pair) x flavour(2): slots A1(L/R,+),A2(Lb/Rb,+),B1(L/R,-),B2(Lb/Rb,-)
    slots=[('p',+1),('a',+1),('p',-1),('a',-1)]
    tp={'p':['L','R'],'a':['Lb','Rb']}
    def jz_slot(kind,sg):
        d=np.zeros((4,4),complex)
        for i,t in enumerate(tp[kind]):
            B=Bs[(t,sg)]; Jz=B.conj().T@Jc[t][2]@B; d[2*i:2*i+2,2*i:2*i+2]=Jz
        return d
    def P_slot(kind,sg):   # maps slot (kind,sg) 4-dim -> slot (kind,-sg) 4-dim
        d=np.zeros((4,4),complex)
        for i,t in enumerate(tp[kind]):
            Bi=Bs[(t,sg)]; j=1-i; Bo=Bs[(tp[kind][j],-sg)]
            d[2*j:2*j+2,2*i:2*i+2]=Bo.conj().T@Pmat(t)@Bi
        return d
    I4=np.eye(4)
    def kron4(a,b,c,d): return np.kron(np.kron(a,b),np.kron(c,d))
    Jz=sum(kron4(*[jz_slot(*s) if i==j else I4 for i,s in enumerate(slots)]) for j in range(4))
    Ps=[P_slot(*s) for s in slots]
    Pbig=kron4(*Ps)   # slot-wise images, still in old slot positions; now permute slots (A1<->B1, A2<->B2)
    perm=np.zeros((256,256))
    for idx in np.ndindex(4,4,4,4):
        new=(idx[2],idx[3],idx[0],idx[1]); perm[np.ravel_multi_index(new,(4,)*4),np.ravel_multi_index(idx,(4,)*4)]=1
    P=perm@Pbig
    unit=np.abs(P.conj().T@P-np.eye(256)).max(); inv=np.abs(P@P-np.eye(256)).max()
    comm=np.abs(P@Jz+Jz@P).max()   # parity flips Jz? (helicity flips) -> P Jz = - Jz P expected for the J_z about a fixed axis? see below
    comm2=np.abs(P@Jz-Jz@P).max()
    # type labels of basis states
    ttype=[(i//2) for i in range(4)]
    def tupleidx(idx): return np.ravel_multi_index(idx,(4,)*4)
    sect=np.zeros(256,bool); phot=np.zeros(256,bool)
    for idx in np.ndindex(4,4,4,4):
        ty=[i//2 for i in idx]   # 0 -> L or Lb ;1 -> R or Rb
        # photon sector: (A1,A2) in {(L,Rb),(R,Lb)} i.e. types (0 for p,1 for a) or (1,0); same for B
        ok= (ty[0],ty[1]) in [(0,1),(1,0)] and (ty[2],ty[3]) in [(0,1),(1,0)]
        phot[tupleidx(idx)]=ok
    def dimsub(mask,Jzval):
        idxs=np.where(mask)[0]; Jm=Jz[np.ix_(idxs,idxs)]
        w,v=np.linalg.eigh((Jm+Jm.conj().T)/2); sel=v[:,abs(w-Jzval)<1e-6]
        return idxs,sel
    out={'bands_err':float(err),'P_unitary_err':float(unit),'P2_minus_1':float(inv),'||PJz+JzP||':float(comm),'||PJz-JzP||':float(comm2)}
    # J_z eigenvalue content
    wfull=np.round(np.linalg.eigvalsh((Jz+Jz.conj().T)/2),6)
    out['Jz_total_values_full']={str(v):int(c) for v,c in zip(*np.unique(wfull,return_counts=True))}
    # full space, Jz=0
    idxs=np.arange(256); w,v=np.linalg.eigh((Jz+Jz.conj().T)/2); S0=v[:,abs(w)<1e-6]
    out['full_Jz0_dim']=S0.shape[1]
    # P acts on Jz sectors: P maps Jz -> -Jz (parity flips helicity but momentum too); within Jz=0 restrict
    PS=S0.conj().T@P@S0; leak=np.abs(P@S0-S0@PS).max()
    ev=np.linalg.eigvals(PS); out['full_Jz0_P_leak']=float(leak)
    out['full_Jz0_P_even_dim']=int((abs(ev-1)<1e-6).sum()); out['full_Jz0_P_odd_dim']=int((abs(ev+1)<1e-6).sum())
    # photon sector
    ii,sel=dimsub(phot,0.0); out['photon_sector_dim']=int(phot.sum()); out['photon_Jz0_dim']=sel.shape[1]
    Pp=P[np.ix_(ii,ii)]; PS2=sel.conj().T@Pp@sel
    ev2=np.linalg.eigvals(PS2); out['photon_Jz0_P_even']=int((abs(ev2-1)<1e-6).sum()); out['photon_Jz0_P_odd']=int((abs(ev2+1)<1e-6).sum())
    # flavour fixed (index 0 in every slot): states |type_A1 f0, ...>: basis idx with flavour bit 0 in all slots
    fl0=[i for i in ii if all((x%2)==0 for x in np.unravel_index(i,(4,)*4))]
    fl0=np.array(fl0); Jm=Jz[np.ix_(fl0,fl0)]; w,v=np.linalg.eigh((Jm+Jm.conj().T)/2); s=v[:,abs(w)<1e-6]
    PP=P[np.ix_(fl0,fl0)]
    # P maps flavour-0 to flavour-0 ? check
    leakf=np.abs(P[:,fl0]).sum()-np.abs(P[np.ix_(fl0,fl0)]).sum()
    out['flavour0_photon_Jz0_dim']=int(s.shape[1]); out['flavour0_P_leak']=float(abs(leakf))
    PSf=s.conj().T@PP@s; evf,vf=np.linalg.eig(PSf); out['flavour0_P_eigs']=[complex(x).__repr__() for x in evf]
    # eigenstates in helicity labels
    states=[]
    for k in range(len(evf)):
        vec=s@vf[:,k]; vec=vec/np.linalg.norm(vec)
        comp={}
        for j,i in enumerate(fl0):
            if abs(vec[j])>1e-9:
                idx=np.unravel_index(i,(4,)*4); comp[str([ 'LR'[x//2] if n in 'pP' else ('Lb','Rb')[x//2] for x,n in zip(idx,'paPA')])]=complex(vec[j]).__repr__()
        states.append(comp)
    out['flavour0_P_eigenstates']=states
    return out
if __name__=='__main__':
    res={}
    for K in [0.05,0.2,0.5]:
        r=task1(K); res['task1_K=%g'%K]=r
        print(K,json.dumps(r,indent=0)[:2500])
    json.dump(res,open(OUT+'results_t1.json','w'),indent=1)
