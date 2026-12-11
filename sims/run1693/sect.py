import sys; sys.path.insert(0,'<local-path>')
from lib93 import *
def sectors(Ufun,nk=4,h=1e-6,tol=1e-6):
    """first-order generators in the eigenspaces of U(0): U(k)~eps(1+i k_a H_a); returns list of dict"""
    U0=Ufun(np.zeros(nk)); n=U0.shape[0]
    w,V=np.linalg.eig(U0)
    # U0 unitary: use Schur/eigh on Hermitian combination to get orthonormal eigenspaces
    # group eigenvalues
    out=[]
    ph0=np.angle(w); used=np.zeros(n,bool)
    dU=[]
    for a in range(nk):
        e=np.zeros(nk); e[a]=h; dU.append((Ufun(e)-Ufun(-e))/(2*h))
    # orthonormal basis of each eigenspace via nullspace of (U0-eps)
    for eps in (1.0,-1.0,1j,-1j):
        M=U0-eps*np.eye(n); u,sv,vh=np.linalg.svd(M)
        P=vh[sv<1e-8].conj().T if (sv<1e-8).any() else None
        if P is None: continue
        H=[]
        for a in range(nk):
            Ha=-1j*np.conj(eps)*P.conj().T@dU[a]@P   # U0^{-1} dU = i H
            H.append((Ha+Ha.conj().T)/2)
            # check hermiticity of Ha  (leakage to other sectors is second-order and ignored: first-order degenerate PT)
        out.append(dict(eps=eps,P=P,H=H,dim=P.shape[1]))
    return out
def comm(a,b): return a@b-b@a
def describe(sec,c=None):
    H=sec['H']; d=sec['dim']; r={'eps':complex(sec['eps']).real,'dim':d}
    Hs=sum(h@h for h in H[:4]); r['sum G_a^2 eig']=np.round(np.linalg.eigvalsh(Hs),4).tolist()
    # speeds along z (axis 2), k4 = 0 and along y4 (axis3)
    for name,ax in (('z',2),('y4',3),('x',0)):
        r['G_%s eig'%name]=np.round(np.linalg.eigvalsh(H[ax]),4).tolist()
    # anticommutator test
    ac=max(np.abs(H[a]@H[b]+H[b]@H[a]-(0 if a!=b else 2*H[a]@H[a])).max() for a in range(4) for b in range(a))
    r['max|{G_a,G_b}| a!=b']=round(float(ac),5)
    # su(2) fit in axes 0,1,2: [G_x,G_y]= i beta G_z
    cxy=comm(H[0],H[1]); 
    gz=H[2]; beta=(np.trace(-1j*cxy@gz.conj().T)/np.trace(gz@gz)) if np.abs(gz).max()>1e-9 else 0
    res=np.abs(cxy-1j*beta*gz).max()
    r['su2 fit beta,resid']=(np.round(beta,4).real if np.ndim(beta)==0 else beta,round(float(res),5))
    return r

def spin3(sec,ax=(0,1,2),verbose=True):
    """rotation generators of the three space axes in a sector, from K_a = -i eps_abc [G_b,G_c]/2 ; fit scale kappa with [J_x,J_y]=iJ_z; report resid, J^2 spectrum, and helicities along z"""
    H=sec['H']; x,y,z=[H[i] for i in ax]
    Kz=-1j*comm(x,y); Kx=-1j*comm(y,z); Ky=-1j*comm(z,x)
    K=[Kx,Ky,Kz]
    # [K_x,K_y]= i*gamma*K_z ? fit gamma;  J=K/gamma ... but K may be quadratic in G (Clifford: K ~ G.G not G): check
    cxy=comm(Kx,Ky); 
    nz=np.trace(Kz.conj().T@Kz).real
    gam=(np.trace(-1j*cxy@Kz.conj().T)/nz).real if nz>1e-12 else 0
    res=float(np.abs(cxy-1j*gam*Kz).max()) if nz>1e-12 else None
    out={'K_norm':round(nz,5),'gamma':round(gam,5),'resid':None if res is None else round(res,5)}
    if nz>1e-12 and gam!=0:
        J=[k/gam for k in K]
        j2=sum(j@j for j in J); out['J2 eig']=np.round(np.linalg.eigvalsh(j2),4).tolist()
        # helicity along z: simultaneous eigen of G_z and J_z
        comm_zz=float(np.abs(comm(z,J[2])).max()); out['[G_z,J_z]']=round(comm_zz,6)
        # joint diagonalisation: eigen of G_z + eta*J_z (generic eta)
        w,V=np.linalg.eigh(z+0.0137*(J[2]+J[2].conj().T)/2)
        out['(G_z, J_z) pairs']=sorted([(round(float((V[:,i].conj()@z@V[:,i]).real),4),round(float((V[:,i].conj()@J[2]@V[:,i]).real),4)) for i in range(V.shape[1])])
    return out

def covariant_rotations(sec,tol=1e-8):
    """for each plane (a,b) of the 4 axes: is there J with [J,G_c] = i*(rotation of the vector G by a unit angle in plane ab)?  returns dict plane->(resid, J or None)"""
    H=sec['H']; n=sec['dim']; res={}
    for a in range(4):
        for b in range(a+1,4):
            # infinitesimal rotation in plane ab: delta G_a = -G_b ... choose: [J,G_a]= i G_b , [J,G_b] = -i G_a, others 0
            rhs=[np.zeros((n,n),complex) for _ in range(4)]
            rhs[a]=1j*H[b]; rhs[b]=-1j*H[a]
            rows=[];vec=[]
            I=np.eye(n)
            for c in range(4):
                # [J,G]=J G - G J : vec(J G)=(G^T (x) 1) vec(J) (column-major)
                rows.append(np.kron(H[c].T,I)-np.kron(I,H[c])); vec.append(rhs[c].flatten('F'))
            M=np.vstack(rows); v=np.concatenate(vec)
            sol,_,_,_=np.linalg.lstsq(M,v,rcond=None)
            r=np.linalg.norm(M@sol-v)
            J=sol.reshape(n,n,order='F'); 
            # null space (J defined up to commutant of G's): fix by projecting out; check hermiticity of the minimal-norm solution
            res[(a,b)]=(float(r),J)
    return res
def rot_report(sec):
    cr=covariant_rotations(sec); out={}
    names='xyz4'
    for (a,b),(r,J) in cr.items():
        out[names[a]+names[b]]=round(r,6)
    return out,cr

def rot_generators(sec):
    cr=covariant_rotations(sec); J={}
    for key,(r,Jm) in cr.items():
        if r<1e-6: J[key]=(Jm+Jm.conj().T)/2
    return J
def helicity_table(sec,verbose=False):
    """spin content under the 3D rotations (planes xy,yz,zx -> indexes (0,1),(1,2),(0,2)) and helicity along z at k4=0"""
    J=rot_generators(sec); H=sec['H']
    out={}
    if not all(k in J for k in [(0,1),(1,2),(0,2)]): out['rot3']='not all covariant'; out['planes']=sorted(J.keys()); 
    # joint helicity for planes available: J_xy with G_z
    if (0,1) in J:
        Jz=J[(0,1)]; z=H[2]
        out['[G_z,J_xy]']=round(float(np.abs(comm(z,Jz)).max()),6)
        w,V=np.linalg.eigh(z+0.0137*Jz)
        pairs=sorted([(round(float((V[:,i].conj()@z@V[:,i]).real/np.sqrt(0.2)),3),round(float((V[:,i].conj()@Jz@V[:,i]).real),3)) for i in range(V.shape[1])])
        out['(G_z/c, J_xy) of the band states']=pairs
        out['J_xy eig']=np.round(np.linalg.eigvalsh(Jz),3).tolist()
    if all(k in J for k in [(0,1),(1,2),(0,2)]):
        Jx,Jy,Jzz=J[(1,2)],J[(0,2)],J[(0,1)]
        # orient so that [Jx,Jy]=i Jz
        c=comm(Jx,Jy); s_=np.trace(-1j*c@Jzz.conj().T).real/np.trace(Jzz@Jzz.conj().T).real
        out['[Jx,Jy]=i*s*Jz  s=']=round(float(s_),4); out['su2 resid']=round(float(np.abs(c-1j*s_*Jzz).max()),6)
        if abs(s_)>1e-6:
            sc=1/s_; j2=(Jx@Jx+Jy@Jy+Jzz@Jzz)*sc*sc*(1 if True else 1)
            out['J2 eig (scaled so s=1)']=np.round(np.linalg.eigvalsh(j2),3).tolist()
    return out
