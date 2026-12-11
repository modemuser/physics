import sys; sys.path.insert(0,'<local-path>')
from net import *
import itertools
eps = np.zeros((3,3,3))
for a,b_,c in itertools.permutations(range(3)):
    eps[a,b_,c] = np.linalg.det(np.eye(3)[[a,b_,c]])
def dU(Ufun,a,h=1e-6):
    kp=np.zeros(3); kp[a]=h
    return (Ufun(kp)-Ufun(-kp))/(2*h)
def groups(U0,tol=1e-7):
    w,V=np.linalg.eig(U0)
    # unitary: use schur for orthonormal vectors
    import scipy.linalg as sl
    T,Z=sl.schur(U0,output='complex')
    ph=np.angle(np.diag(T)); 
    order=np.argsort(ph); ph=ph[order]; Z=Z[:,order]
    gs=[];cur=[0]
    for i in range(1,8):
        d=abs(np.exp(1j*ph[i])-np.exp(1j*ph[cur[0]]))
        if d<tol: cur.append(i)
        else: gs.append(cur);cur=[i]
    gs.append(cur)
    # merge wrap-around
    if len(gs)>1 and abs(np.exp(1j*ph[gs[-1][0]])-np.exp(1j*ph[gs[0][0]]))<tol:
        gs[0]=gs[-1]+gs[0]; gs=gs[:-1]
    return [(float(np.angle(np.mean(np.exp(1j*ph[g])))),Z[:,g]) for g in gs]
def effective(Ufun):
    U0=Ufun(np.zeros(3)); out=[]
    dUs=[dU(Ufun,a) for a in range(3)]
    for phase,V in groups(U0):
        B=np.array([V.conj().T@(-1j*U0.conj().T@dUs[a])@V for a in range(3)])  # (3,m,m)
        out.append((phase,V,B))
    return U0,out
def Jblock(V,B):
    """B_a as 8x8 operator in Q basis; return J-J 6x6 per a"""
    full=np.array([V@B[a]@V.conj().T for a in range(3)])
    q=np.array([Q.T@full[a]@Q for a in range(3)])   # (3,8,8)
    return q
def curl_measure(q):
    """q: (3,8,8). J block: rows 2..7. X,Y in {f,b}. returns dict with sym and antisym norms and curl coefficient"""
    res={}
    for X,xs in (('f',2),('b',5)):
        for Y,ys in (('f',2),('b',5)):
            blk=q[:,xs:xs+3,ys:ys+3]     # [a,b,c]
            anti=(blk-np.transpose(blk,(0,2,1)))/2
            sym=(blk+np.transpose(blk,(0,2,1)))/2
            lam=np.einsum('abc,abc->',eps,anti)/6
            res[X+Y]=dict(sym=float(np.abs(sym).max()),anti=float(np.abs(anti).max()),
                          curl_lam=complex(lam), resid=float(np.abs(anti-lam*eps).max()))
    return res
def speeds(Ufun,ndir=12,seed=0,eps_=1e-5):
    """exact: eigenphases at small k vs k=0, returned as list per direction of (phase0, delta/|k|) sorted"""
    rng=np.random.default_rng(seed); out=[]
    U0=Ufun(np.zeros(3)); ph0=np.angle(np.linalg.eigvals(U0))
    for _ in range(ndir):
        n=rng.normal(size=3); n/=np.linalg.norm(n)
        U=Ufun(eps_*n); 
        e=np.linalg.eigvals(U)
        out.append(sorted(np.round(np.angle(e),9)))
    return out
