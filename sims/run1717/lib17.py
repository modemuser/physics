"""run 1717: the fixed order of the thirds and the complex tick. Builders.
O frame: coin vector u=(1,1,1,1)/2, triplet direction n_a = e_a (right product). hop = left products L_a on R^4 = H.
Version I : T_I = V'_{n3} V'_{n2} V'_{n1}, V'_n = Rev D(k) S'_n (full D = diag(A,B) inside each).
Version II: one tick, thirds j=1,2,3: hop G_{a_j}(k) = 1 (x) F_{a_j}(k_{a_j}) on both blocks, then meeting S'_{n_j}; Rev at the end:
            T_II = Rev S'_{n3} G_{a3} S'_{n2} G_{a2} S'_{n1} G_{a1}   (hop first, then its meeting, as in the notes)."""
import sys
import numpy as np
sys.path.insert(0,'<local-path>')
sys.path.insert(0,'<local-path>')
from lib14 import *   # Lx.., Rr, Rn, U0, blockD, coin, tick, phases, Rv
from scipy.linalg import expm
I8=np.eye(8)
E=np.eye(4)
def Fa(a,th):  # F_a = cos(th/2) - sin(th/2) L_a on R^4
    return np.cos(th/2)*E-np.sin(th/2)*L3[a]
def G(a,k): return np.kron(np.eye(2),Fa(a,k[a]))
def Sa(a,u=U0): return coin(np.eye(3)[a],u=u)
def V1(a,k,u=U0): return tick(k,Sa(a,u))        # V'_a
def TI(k,order=(0,1,2),u=U0):
    """product, order=(a1,a2,a3): first a1 acts first: T = V'_{a3} V'_{a2} V'_{a1}"""
    M=I8
    for a in order: M=V1(a,k,u)@M
    return M
def TII(k,hops=(0,1,2),delta=0,u=U0,leave=None):
    """third j: hop a_j then meeting leaving out n_j = a_j+delta (mod 3) unless leave given (list of directions)"""
    M=I8
    for j,a in enumerate(hops):
        n=(a+delta)%3 if leave is None else leave[j]
        M=Sa(n,u)@G(a,k)@M
    return Rv@M
def sph(khat,eps): return eps*np.asarray(khat)/np.linalg.norm(khat)
def randdirs(n,seed=0):
    r=np.random.default_rng(seed); v=r.normal(size=(n,3)); return v/np.linalg.norm(v,axis=1)[:,None]
def pos_phases(T):
    ph=np.angle(np.linalg.eigvals(T)); return np.sort(ph)
sigma=[1,2,0]   # x->y->z->x
q=(E+L3[0]+L3[1]+L3[2])/2        # left mult by (1+i+j+k)/2
qbar=(E-Rr[0]-Rr[1]-Rr[2])/2     # right mult by conj q
Phi=np.kron(np.eye(2),q@qbar)
def perm_k(k): # k'_{sigma a}=k_a
    kp=np.zeros(3)
    for a in range(3): kp[sigma[a]]=k[a]
    return kp

def Gb(a,b,k):
    """hop of third: forward block F_a(k_a), backward block F_b(k_b)"""
    Z=np.zeros((4,4)); return np.block([[Fa(a,k[a]),Z],[Z,Fa(b,k[b])]])
def TIIb(k,hops=(0,1,2),delta=0,label='fwd',u=U0):
    """IIb: forward block hops in order `hops`, backward block in the reversed order (so with S=1 the hop part is diag(A,B) of V*);
    meeting after third j leaves out n_j = (label hop)+delta mod 3; label 'fwd' uses the forward block's hop a_j, 'bwd' the backward block's."""
    M=I8; bh=tuple(reversed(hops))
    for j in range(3):
        a=hops[j] if label=='fwd' else bh[j]
        n=(a+delta)%3
        M=Sa(n,u)@Gb(hops[j],bh[j],k)@M
    return Rv@M
