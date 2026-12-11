import sys
sys.path.insert(0,'<local-path>')
from lib17 import *
import numpy as np
def theta(j,k,hops,d):
    a=hops[j]; return Sa((a+d)%3)@G(a,k)
def Pstep(k,hops,d,s=+1):
    """family step under sigma^s (s=+1: x->y->z; s=-1 inverse). returns P~ with P~ T(k)=T(sigma^s k) P~.
    xyz hops: rotation needs theta_1 ; general rule derived in notes."""
    sg=sigma if s==1 else [2,0,1]; Ph=Phi if s==1 else Phi.T
    kp=np.zeros(3)
    for a in range(3): kp[sg[a]]=k[a]
    # sigma^s h is a rotation of h (cyclic hops). find r with sigma^s h = rotation, use theta of first/last
    h=tuple(hops); sh=tuple(sg[a] for a in h)
    # T_{sh}(kp) = Rev th_{sh3} th_{sh2} th_{sh1}; relate to T_h(kp)=Rev th_3 th_2 th_1
    seqh=[theta(j,kp,h,d) for j in range(3)]
    # sh is h rotated left by r: sh[j]=h[(j+r)%3]
    for r in range(3):
        if all(sh[j]==h[(j+r)%3] for j in range(3)): break
    else: raise
    # T_{sh}=Rev * th_{r+2} ... th_{r+1} th_r (indices mod 3); T_h = Rev th_2 th_1 th_0
    M=np.eye(8)
    for j in range(3): M=seqh[(j+r)%3]@M      # product acting first index r
    # M = Rv-free tick-body of sh ; body of h: B=seqh[2]@seqh[1]@seqh[0]
    B=seqh[2]@seqh[1]@seqh[0]
    # want C with C B C^-1 = M  (C = product of first r thetas): M = (th_{r-1}..th_0) ... 
    C=np.eye(8)
    for j in range(r): C=seqh[j]@C
    # M = C B C^-1 ? check: B=th2 th1 th0; r=1: M=th0 th2 th1 = th0 B th0^-1 yes
    # Phi T_h(k) Phi^-1 = T_{sh}(kp) = Rev C B C^-1 -> (C^-1 Phi) T(k) = T(kp) (C^-1 Phi)
    return Rv@np.linalg.inv(C)@Ph, kp
def Tt(k,hops,d): return TII(k,hops,d)
