import sys; sys.path.insert(0,"<local-path>")
from common import *
import numpy as np
Pi=np.array([[c30(i-j)/15 for j in range(15)] for i in range(15)],float)
S=np.zeros((15,15))
for j in range(15):
    if j<10: S[j+5,j]=1
    else: S[j-10,j]=-1
zs=[np.exp(1j*np.pi/3),np.exp(-1j*np.pi/3),-1]
Hs=[]
for z in zs:
    # eigenvector blocks: S v = z v, v=(x, z x? ...) solve: S(e_j-block) shifts block a -> a+1 ; block 2 -> -block 0 
    # v=(x, z x, z^2 x): (Sv)_1 = x block0 =  z^-1 * (z x) ... choose v=(x, z^-1... ) fix numerically
    W=None
    for cand in ([1,z,z*z],[1,1/z,1/z**2]):
        Wc=np.vstack([c*np.eye(5) for c in cand])/np.sqrt(3)
        if np.allclose(S@Wc,z*Wc): W=Wc
    assert W is not None
    Hs.append(W.conj().T@Pi@W)
print([np.linalg.matrix_rank(H,tol=1e-9) for H in Hs])
X=Pi[:5,:5]
print("X - (H+ + H- + H_-1)/3 max:",np.abs(X-(Hs[0]+Hs[1]+Hs[2])/3).max())
print("projections? ",[np.allclose(H@H,H) for H in Hs])
Hp=Hs[0]; 
# intersection dim of ranges of H+, H-: eig of Hp+Hm
ev=np.linalg.eigvalsh((Hs[0]+Hs[1]).real if np.allclose((Hs[0]+Hs[1]).imag,0) else (Hs[0]+Hs[1]))
print("eig(H+ + H-):",np.round(ev,6),"; 5x that:",np.round(5*ev,6))
