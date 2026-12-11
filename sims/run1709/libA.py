import numpy as np, itertools
np.set_printoptions(precision=5, suppress=True, linewidth=170)
r5 = np.sqrt(5.0)
eps = [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
S = np.array([list(np.array(e)/2.0)+[-1/(2*r5)] for e in eps] + [[0,0,0,2/r5]])   # s_i in R^4 (x3; y)
C = 1/r5     # walk's light speed per tick (4D isotropic, run 1687)
def check_geom():
    G = S@S.T
    return np.abs(G-(np.eye(5)*(4/5)+(1-np.eye(5))*(-1/5))).max(), np.abs(S.sum(0)).max(), np.abs(S.T@S-np.eye(4)).max()
# ten links
LAB = [(i,1) for i in range(5)]+[(i,-1) for i in range(5)]
V10 = np.array([sg*S[i] for i,sg in LAB])
REV10 = np.kron(np.array([[0,1],[1,0]]),np.eye(5))
S10 = 2/10*np.ones((10,10))-np.eye(10)
def U1(k):
    k=np.asarray(k,float); return REV10@np.diag(np.exp(1j*V10@k))@S10
def w1(k): return np.arccos(np.mean(np.cos(S@np.asarray(k,float))))
# pairs
PAIRS = [(i,j) for i in range(5) for j in range(i+1,5)]
def rot_gen(n):
    """4x4 real antisymmetric generator of rotation about 3D unit axis n (index 3 inert)"""
    n=np.array(n,float); n=n/np.linalg.norm(n)
    A=np.zeros((4,4)); 
    A[0,1]=-n[2]; A[1,0]=n[2]; A[0,2]=n[1]; A[2,0]=-n[1]; A[1,2]=-n[0]; A[2,1]=n[0]
    return A
def Jtensor(n):
    A=rot_gen(n); a=-1j*A      # hermitian, eigenvalues 0,+-1
    I=np.eye(4); return np.kron(a,I)+np.kron(I,a)   # acts on vec(T), T 4x4
def helicity_cluster(Tlist, n, tol=1e-9):
    """Tlist: tensors (16-vectors) of the cluster states. returns (rank, eigenvalues of J on span, invariance residual, tensor weight)"""
    M=np.array(Tlist).T   # 16 x d
    u,s,vh=np.linalg.svd(M,full_matrices=False)
    r=int((s>tol*max(1,s.max())).sum()) if s.size else 0
    if r==0: return 0,[],0.0
    Q=u[:,:r]; J=Jtensor(n)
    Jr=Q.conj().T@J@Q
    res=np.linalg.norm(J@Q-Q@Jr)
    ev=np.sort(np.linalg.eigvalsh((Jr+Jr.conj().T)/2))
    return r,np.round(ev,4).tolist(),float(res)
def cluster(ph, tolK):
    """group indices of sorted unwrapped-to-(-pi,pi] phases by closeness"""
    idx=np.argsort(ph); groups=[]; cur=[idx[0]]
    for a,b in zip(idx[:-1],idx[1:]):
        if ph[b]-ph[a]<tolK: cur.append(b)
        else: groups.append(cur); cur=[b]
    groups.append(cur)
    # merge wrap-around at +-pi
    if len(groups)>1 and (ph[groups[0][0]]+2*np.pi-ph[groups[-1][-1]])<tolK:
        groups[0]=groups[-1]+groups[0]; groups.pop()
    return groups

def helicity_weights(Tlist, n):
    """weights of the cluster's tensors on helicity m=-2..2 about axis n, and their total norm"""
    J=Jtensor(n); ev,Vv=np.linalg.eigh(J)
    out=np.zeros(5); tot=0.0
    for T in Tlist:
        c=Vv.conj().T@T; tot+=np.vdot(T,T).real
        for m in range(-2,3): out[m+2]+=np.sum(np.abs(c[np.abs(ev-m)<1e-9])**2)
    return (out/tot if tot>1e-30 else out), tot/len(Tlist)
