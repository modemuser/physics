import sys, numpy as np, itertools
sys.path.insert(0,'<local-path>')
from lib54 import *
np.set_printoptions(precision=5,suppress=True,linewidth=170)
def Astar(k): return F(2,k[2])@F(1,k[1])@F(0,k[0])     # F_z F_y F_x
def Arev(k): return F(0,k[0])@F(1,k[1])@F(2,k[2])      # F_x F_y F_z
TZ=np.diag([1,1,1,1,-1,-1,-1,-1]).astype(complex)
def ph(nu): return np.diag(np.r_[np.exp(-1j*nu)*np.ones(4),np.exp(1j*nu)*np.ones(4)])
def Vnu(k,nu):
    k=np.asarray(k,float); return Rev@blk(Astar(k),Arev(k))@ph(nu)@S8
def Nnu(k,nu):
    k=np.asarray(k,float); return Rev@D(k)@ph(nu)@S8
def Vnu_b(k,nu,tp=0):  # alt: phase after Rev / before S8 placement variants
    k=np.asarray(k,float); return Rev@ph(nu)@blk(Astar(k),Arev(k))@S8
def ev(M): return np.sort(np.angle(np.linalg.eigvals(M)))
h4=np.ones(4)/2
Pth=np.outer(h4,h4).astype(complex)
def Sth(t,Pt=None):
    Pt=Pth if Pt is None else Pt
    return np.exp(-1j*t)*Pt-np.exp(1j*t)*(np.eye(4)-Pt)
def VS(k,t,place='both_same',Pt=None):
    k=np.asarray(k,float); A=Astar(k); B=Arev(k); S=Sth(t,Pt); Sd=S.conj().T
    M={'both_same':blk(S@A,S@B),'f_only':blk(S@A,B.astype(complex)),'f_S_b_Sdag':blk(S@A,Sd@B),'both_after':blk(A@S,B@S),'both_conj':blk(S@A,Sd@B)}[place]
    return Rev@M@S8
uu=np.ones(8)/np.sqrt(8); Pu8=np.outer(uu,uu).astype(complex)
def S8th(t): return np.exp(-1j*t)*Pu8-np.exp(1j*t)*(np.eye(8)-Pu8)
def Vth(k,t):
    k=np.asarray(k,float); return Rev@blk(Astar(k),Arev(k))@S8th(t)
def Nth(k,t):
    k=np.asarray(k,float); return Rev@D(k)@S8th(t)
