# run 1748 B0: stability of the lattice Einstein-form operator L (C3): h'' = Lam h_ij - D_i D_k h_kj - D_j D_k h_ki + D_i D_j h_kk, Lam = 2(M-1), D = central difference. Eigenvalues of L at random k in the Brillouin zone (grid units).
import numpy as np
rng=np.random.default_rng(1)
idx=[(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]
def Lmat(k):
    F=np.prod(np.cos(k)); lam=2*(F-1); s=np.array([np.sin(k[0])*np.cos(k[1])*np.cos(k[2]),np.cos(k[0])*np.sin(k[1])*np.cos(k[2]),np.cos(k[0])*np.cos(k[1])*np.sin(k[2])])
    # symmetric-tensor space with orthonormal basis: diag e_aa, offdiag (e_ab+e_ba)/sqrt2
    B=[]
    for a,b in idx:
        T=np.zeros((3,3)); 
        if a==b: T[a,a]=1
        else: T[a,b]=T[b,a]=1/np.sqrt(2)
        B.append(T)
    L=np.zeros((6,6))
    for j,T in enumerate(B):
        # -D_i D_k h_kj: symbol: -(i s_i)(i s_k) h_kj = + s_i s_k h_kj ; Lam -> lam
        div=T@s            # s_k h_kj
        out=lam*T+(-1)*(-1)*( np.outer(s,div)+np.outer(div,s) )*(-1)  # placeholder, fixed below
        out=lam*T+ (np.outer(s,div)+np.outer(div,s))*(-1)*(-1) *(-1)*(-1)
        out=lam*T+(np.outer(s,div)+np.outer(div,s))*1.0 - np.outer(s,s)*np.trace(T)*1.0
        # sign: D_i D_k -> -s_i s_k ; so -D_iD_k h_kj -> +s_i s_k h_kj ; +D_iD_j h_kk -> -s_i s_j tr
        for i,Ti in enumerate(B): L[i,j]=(Ti*out).sum()
    return L
ev=[]
for _ in range(4000):
    k=rng.uniform(-np.pi,np.pi,3); ev.append(np.sort(np.linalg.eigvals(Lmat(k)).real))
ev=np.array(ev); print('min/max eigenvalue of L:',ev.min(),ev.max(),' stable if (2+L) in [-2,2] i.e. L in [-4,0]:',ev.min()>-4 and ev.max()<=1e-9)
# small k: eigenvalues vs -k^2
k=np.array([0.2,0.1,0.15]); print(np.sort(np.linalg.eigvals(Lmat(k)).real), -k@k)
# is L symmetric under the DeWitt pairing G(u,h) = u:h - (1/2) tr u tr h ?  (continuum symbol, and the lattice one)
t=np.array([1,1,1,0,0,0.]); G=np.eye(6)-0.5*np.outer(t,t)
for k in (np.array([0.2,0.1,0.15]),np.array([0.9,0.5,-1.1])):
    L=Lmat(k); print('asym of G L:',np.abs(G@L-(G@L).T).max())
