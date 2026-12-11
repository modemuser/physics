import numpy as np, itertools
from scipy.linalg import expm
np.set_printoptions(precision=5, suppress=True, linewidth=170)
I2=np.eye(2); X=np.array([[0,1],[1,0]],complex); Y=np.array([[0,-1j],[1j,0]]); Z=np.diag([1,-1]).astype(complex)
k2=np.kron
# five anticommuting 4x4 Hermitian involutions (Cl(5) irrep)
G5=[k2(X,I2),k2(Y,I2),k2(Z,X),k2(Z,Y),k2(Z,Z)]
# simplex, as run 1687: frame (x,y,z ; y4)
eps=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
s=np.array([[e/2 for e in E]+[-1/(2*np.sqrt(5))] for E in eps]+[[0,0,0,2/np.sqrt(5)]])
SS=s@s.T
assert np.allclose(SS,np.eye(5)-0.2*np.ones((5,5)))
assert np.allclose(s.T@s,np.eye(4))
# Gamma_i = (g5 + sum_A s_i^A gamma_A)/sqrt5 ... v_i = (1/sqrt5, s_i)
Gam=[ (G5[4]/np.sqrt(5)+sum(s[i,A]*G5[A] for A in range(4))) for i in range(5)]
for i in range(5):
    for j in range(5):
        assert np.allclose(Gam[i]@Gam[j]+Gam[j]@Gam[i],2*(i==j)*np.eye(4))
def swapdir(n): return np.kron(np.array([[0,1],[1,0]]),np.eye(n))
def coin(m):  # S = (2/10)J_{10} (x) 1_m - 1 ; internal order (dir, link, spin)
    n=5*m
    J=np.kron(np.ones((10,10)),np.eye(m))
    return (2/10)*J-np.eye(2*n)
def build_tick(Af,m,mode='T2'):
    n=5*m; S=coin(m); Rev=swapdir(n)
    def U(k):
        k=np.asarray(k,float)
        A=Af(k)
        B={'T2':lambda:Af(-k).conj().T,'T1':lambda:A.conj().T,'mirror':lambda:Af(-k),'same':lambda:A}[mode]()
        Z0=np.zeros((n,n),complex)
        return Rev@np.block([[A,Z0],[Z0,B]])@S
    return U,S
def ph(U): return np.angle(np.linalg.eigvals(U))
def omnet(k): return np.arccos(np.mean(np.cos(s@np.asarray(k))))
def mind(a,b):
    a=np.exp(1j*np.asarray(a));b=np.exp(1j*np.asarray(b));return max(min(abs(x-b)) for x in a)
def speeds(U,dirs,k0=1e-3):
    out=[]
    for d in dirs:
        d=np.array(d,float); d/=np.linalg.norm(d)
        p=ph(U(k0*d)); q=np.minimum(np.abs(p),np.pi-np.abs(p))
        out.append(np.sort(q/k0))
    return np.array(out)
D4=[(1,0,0,0),(0,0,1,0),(0,0,0,1),(1,1,0,0),(1,1,1,0),(1,2,3,0),(1,2,3,4),(1,-1,2,-3),(0,1,2,3),(1,1,1,1),(2,-1,0,1)]
def analyse(U,m,rng,label=''):
    n=10*m; r={'dim':n}
    ks=[rng.uniform(-1.5,1.5,4) for _ in range(5)]
    r['unitary']=float(max(np.abs(U(k).conj().T@U(k)-np.eye(n)).max() for k in ks))
    S=coin(m)
    r['T2_err']=float(max(np.abs(S@U(-k)@S@U(k)-np.eye(n)).max() for k in ks))
    r['T1_err']=float(max(np.abs(S@U(k)@S@U(k)-np.eye(n)).max() for k in ks))
    r['pair_err']=float(max(max(min(abs(np.linalg.eigvals(U(k))-np.exp(1j*sg*omnet(k)))) for sg in(1,-1)) for k in ks))
    r['even_err']=float(max(mind(ph(U(k)),ph(U(-k))) for k in ks))
    sp=speeds(U,D4)
    r['n_flat(<0.02)']=int((sp[0]<0.02).sum())
    # linear bands: speed >0.02 in all directions
    r['n_moving_dir0']=int((sp[0]>=0.02).sum())
    r['speed_sets']=[np.unique(np.round(row[row>=0.02],3)).tolist() for row in sp[:3]]
    mv=[row[row>=0.02] for row in sp]
    if len(set(len(x) for x in mv))==1 and len(mv[0])>0:
        M=np.array(mv); r['iso_spread']=float((M.max(0)-M.min(0)).max()); r['speed_mean_sorted']=np.round(M.mean(0),4).tolist()
    return r

# so(5) generators: vector rep M_AB (real antisymmetric 5x5), spinor rep sigma_AB = (i/4)[g_A,g_B]... index 0..3 = axes a, 4 = 'u' (the uniform / time-like link direction)
def Mvec(A,B):
    M=np.zeros((5,5)); M[A,B]=1; M[B,A]=-1; return M   # rotation in plane (A,B)
def sspin(A,B):  # anti-Hermitian spinor generator, [s_AB, s_CD] same algebra as Mvec (check below)
    return 0.5*G5[A]@G5[B]
# check homomorphism: [M_AB,M_BC] = M_AC (up to sign convention), same for spin
def uidx_vector_basis():
    """basis change from link basis (i=0..4) to 'u + 4 vector' basis: index 4 = u=(1,..,1)/sqrt5, 0..3 = unit vectors e_A with components e_A.s_i * ... """
    Bm=np.zeros((5,5))
    for A in range(4): Bm[:,A]=s[:,A]/np.linalg.norm(s[:,A])   # columns: coordinate A of the simplex vertices (orthonormal columns: s^T s=1_4 -> norm 1)
    Bm[:,4]=1/np.sqrt(5)
    assert np.allclose(Bm.T@Bm,np.eye(5)), Bm.T@Bm
    return Bm
BM=uidx_vector_basis()
