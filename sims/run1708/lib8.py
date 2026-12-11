"""run 1708: builders of V* (E12, 8x8 real) and the 16-state ticks of run 1693 (W axes-Clifford, C2R five links)."""
import numpy as np, itertools, sys
from scipy.linalg import expm
sys.path.insert(0,'<local-path>')
import lib93 as L93
# quaternion left turns on R^4 (as Physics/SpaceTime/CombinedTick.lean)
Lx=np.array([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]],float)
Ly=np.array([[0,0,-1,0],[0,0,0,1],[1,0,0,0],[0,-1,0,0]],float)
Lz=np.array([[0,0,0,-1],[0,0,-1,0],[0,1,0,0],[1,0,0,0]],float)
L3=[Lx,Ly,Lz]
Rv=np.kron(np.array([[0,1],[1,0]]),np.eye(4))
S8=np.ones((8,8))/4-np.eye(8)
def Astar(k):
    M=np.eye(4)
    for a in range(3): M=expm(-0.5*k[a]*L3[a])@M      # F_z F_y F_x
    return M
def Vstar(k):
    k=np.asarray(k,float); A=Astar(k); B=Astar(-k).T
    D=np.zeros((8,8)); D[:4,:4]=A; D[4:,4:]=B
    return Rv@D@S8
# 16-state ticks, as run 1693 ticks93.py
def real(Mc): return np.block([[Mc.real,-Mc.imag],[Mc.imag,Mc.real]])
LR=[real(1j*g) for g in L93.G5]; s5=L93.s
Li=[sum(v*LR[A] for A,v in enumerate(np.r_[s5[i],1/np.sqrt(5)])) for i in range(5)]
def tick_gen(Af,n,u):
    w=np.concatenate([u,u])/np.sqrt(2); S=2*np.outer(w,w)-np.eye(2*n); Rev=np.kron(np.array([[0,1],[1,0]]),np.eye(n))
    def U(k):
        k=np.asarray(k,float); A=Af(k); B=Af(-k).T
        Z0=np.zeros((n,n)); return Rev@np.block([[A,Z0],[Z0,B]])@S
    return U,S
def Wax(lam=0.5):
    def A(k):
        M=np.eye(8)
        for a in range(4): M=expm(-lam*k[a]*LR[a])@M
        return M
    return A
def C2R(alpha=1/np.sqrt(5)):
    def A(k):
        M=np.eye(8)
        for i in range(5): M=expm(-alpha*(s5[i]@k)*Li[i])@M
        return M
    return A
def chirality0_u(seed=0):
    rng=np.random.default_rng(seed)
    Om=LR[0]@LR[1]@LR[2]@LR[3]; w,V=np.linalg.eigh(Om)
    P=V[:,w>0]; Q=V[:,w<0]
    a=rng.normal(size=4); a/=np.linalg.norm(a); b=rng.normal(size=4); b/=np.linalg.norm(b)
    u=(P@a+Q@b)/np.sqrt(2); return u/np.linalg.norm(u)
def hyperoct(d):
    out=[]
    for p in itertools.permutations(range(d)):
        for sg in itertools.product([1,-1],repeat=d):
            M=np.zeros((d,d))
            for i in range(d): M[i,p[i]]=sg[i]
            out.append(M)
    return out
def spec_dist(V1,V2):
    a=np.linalg.eigvals(V1); b=np.linalg.eigvals(V2)
    return max(min(abs(x-b)) for x in a)
def twisted_null(Uf,R,q,eps,typ,ks,tol=1e-9):
    """real nullspace of J V(k) - eps V'(R k+q) J ; typ 'V' or 'T' (V' = V^T = V^-1)"""
    n=Uf(ks[0]).shape[0]; rows=[]
    I=np.eye(n)
    for k in ks:
        V=Uf(k); Vp=Uf(R@k+q)
        if typ=='T': Vp=Vp.T
        # vec(J V - eps Vp J) row-major: J V -> kron(I, V^T); Vp J -> kron(Vp, I)
        rows.append(np.kron(I,V.T)-eps*np.kron(Vp,I))
    M=np.vstack(rows); u,s,vh=np.linalg.svd(M,full_matrices=True)
    r=(s>tol*max(1,s[0])).sum(); N=vh[r:]
    return [x.reshape(n,n) for x in N]
