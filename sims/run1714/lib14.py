"""run 1714: complex-coin ticks V'_n = Rev D(k) (2P_n - 1), P_n projector on span{w, R_n w}."""
import sys, json
import numpy as np
sys.path.insert(0,'<local-path>')
from lib8 import Lx,Ly,Lz,L3,Rv,S8,Astar,Vstar
Q=lambda p,q: np.array([p[0]*q[0]-p[1]*q[1]-p[2]*q[2]-p[3]*q[3], p[0]*q[1]+p[1]*q[0]+p[2]*q[3]-p[3]*q[2], p[0]*q[2]-p[1]*q[3]+p[2]*q[0]+p[3]*q[1], p[0]*q[3]+p[1]*q[2]-p[2]*q[1]+p[3]*q[0]])
E4=np.eye(4)
Rr=[np.array([Q(E4[i],E4[a+1]) for i in range(4)]).T for a in range(3)]   # right mult by e_a
def Rn(n):
    n=np.asarray(n,float); n=n/np.linalg.norm(n); return sum(n[a]*Rr[a] for a in range(3))
U0=np.ones(4)/2
def blockD(k):
    A=Astar(k); B=Astar(-np.asarray(k,float)).T
    D=np.zeros((8,8)); D[:4,:4]=A; D[4:,4:]=B; return D
def coin(n=None,u=U0,quat=False):
    """S' = 2P-1. n=None: real line (V*). n=vector: complex line. quat=True: quaternionic line."""
    w=np.r_[u,u]/np.sqrt(2); vecs=[w]
    if quat:
        for a in range(3): vecs.append(np.kron(np.eye(2),Rr[a])@w)
    elif n is not None: vecs.append(np.kron(np.eye(2),Rn(n))@w)
    P=sum(np.outer(v,v) for v in vecs); return 2*P-np.eye(8)
def tick(k,S):
    return Rv@blockD(np.asarray(k,float))@S
def phases(V): return np.sort(np.angle(np.linalg.eigvals(V)))
def cplx(n):
    """complex structure J=R_n on both blocks and basis Bc (8x4) with J Bc = i Bc"""
    J=np.kron(np.eye(2),Rn(n)); w,Vv=np.linalg.eig(J); idx=[i for i in range(8) if w[i].imag>0.5]
    Bc=Vv[:,idx]; 
    # orthonormalise
    Qm,_=np.linalg.qr(Bc); return J,Qm
def Vc(k,S,n):
    J,Bc=cplx(n); V=tick(k,S); return Bc.conj().T@V@Bc
def CS(k):
    c=np.cos(np.asarray(k,float)/2); s=np.sin(np.asarray(k,float)/2); return c.prod(), s.prod()
