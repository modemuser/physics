"""run 1721: numerical statements before the Lean file Physics/SpaceTime/ComplexTick.lean."""
import sys; sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>')
import numpy as np
from lib14 import *
rng=np.random.default_rng(1); mx=lambda *a: max(abs(x).max() for x in a)
u=np.ones(4)/2; w=np.r_[u,u]/np.sqrt(2)
# 1 obstruction: random J commuting with S8 -> J w = (w^T J w) w
S=2*np.outer(w,w)-np.eye(8)
# solve commutant of S
M=np.kron(np.eye(8),S.T)-np.kron(S,np.eye(8)); _,s,vh=np.linalg.svd(M); N=vh[(s>1e-10).sum():]
J=sum(rng.normal()*x.reshape(8,8) for x in N); print('commutant dim',len(N),'Jw-(wJw)w',abs(J@w-(w@J@w)*w).max())
# 2 right turns
print('R_a^2=-1',[abs(Rr[a]@Rr[a]+np.eye(4)).max() for a in range(3)])
k=rng.normal(size=3); R8=lambda n: np.kron(np.eye(2),Rn(n))
print('[R_a,F_b]',max(abs(Rr[a]@(np.cos(.5)*np.eye(4)-np.sin(.5)*L3[b])-(np.cos(.5)*np.eye(4)-np.sin(.5)*L3[b])@Rr[a]).max() for a in range(3) for b in range(3)))
print('[R8,Rev],[R8,D]',abs(R8([1,2,3])@Rv-Rv@R8([1,2,3])).max(),abs(R8([1,2,3])@blockD(k)-blockD(k)@R8([1,2,3])).max())
# 3 complex tick in the repo frame (coin vector uniform) with direction n_orig = x, y, z, generic
for n in ([1,0,0],[0,1,0],[0,0,1],[1,2,3]):
    Sn=coin(n); V=tick(k,Sn); print('n',n,'[R,V]',abs(R8(n)@V-V@R8(n)).max(),'orth',abs(V@V.T-np.eye(8)).max(),'S^2',abs(Sn@Sn-np.eye(8)).max())
# frame 1: coin vector e0, direction y
e0=np.array([1.,0,0,0]); Sf=coin([0,1,0],u=e0); V=tick(k,Sf); print('frame1 y [R,V]',abs(R8([0,1,0])@V-V@R8([0,1,0])).max())
# 4 rank ends
Psym=(np.eye(8)+Rv)/2
Sq=coin(quat=True); print('quat S=Rev',abs(Sq-Rv).max(),'V=diag(B,A)',abs(tick(k,Sq)-np.block([[np.zeros((4,4)),np.zeros((4,4))],[np.zeros((4,4)),np.zeros((4,4))]])-0).max() if False else abs(Rv@blockD(k)@Rv-np.block([[blockD(k)[4:,4:],np.zeros((4,4))],[np.zeros((4,4)),blockD(k)[:4,:4]]])).max())
Sc=coin(None); P=(Sc+np.eye(8))/2; print('Rev S8 = 1-2P-: ',abs(Rv@Sc-(np.eye(8)-2*(Psym-P))).max())
P2=(coin([1,0,0])+np.eye(8))/2; print('Rev S2 = 1-2P-:',abs(Rv@coin([1,0,0])-(np.eye(8)-2*(Psym-P2))).max(), 'rank P_-',np.linalg.matrix_rank(Psym-P2))
# sum of four right-turn lines = Psym
v=np.r_[u,u]*np.sqrt(2)/np.sqrt(2)*1; 
Pq=sum(np.outer(np.kron(np.eye(2),X)@w,np.kron(np.eye(2),X)@w) for X in [np.eye(4)]+Rr); print('sum of 4 lines = Psym',abs(Pq-Psym).max())
# 5 char poly
c=np.cos(k/2); s=np.sin(k/2)
