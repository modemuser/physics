import sys; sys.path.insert(0,'<local-path>')
from lib import *
import numpy as np
def AR(k): return F(2,k[2],R)@F(1,k[1],R)@F(0,k[0],R)
def VL(k):
    k=np.asarray(k,float); return Rev@blk(Astar(k),Arev(k))@S8
def VR(k):
    k=np.asarray(k,float); A=AR(k); B=AR(-k).conj().T; return Rev@blk(A,B)@S8
rng=np.random.default_rng(3)
ks=[rng.uniform(-2.5,2.5,3) for _ in range(5)]
# spectra same?
print('spec', max(cmpset(ev(VL(k)),ev(VR(k))) for k in ks))
# generators on +1 cluster
def gens(Vf,sign=1,h=1e-6):
    V0=Vf(np.zeros(3)); w,v=np.linalg.eig(V0)
    idx=[i for i in range(8) if abs(w[i]-sign)<1e-8]
    # orthonormalise
    Q,_=np.linalg.qr(v[:,idx]); G=[]
    for a in range(3):
        e=np.zeros(3); e[a]=h
        dV=(Vf(e)-Vf(-e))/(2*h)
        G.append(Q.conj().T@dV@Q/1j)
    return Q,G
for name,Vf in (('L',VL),('R',VR)):
    for sign in (1,-1):
        Q,G=gens(Vf,sign)
        G=[(g+g.conj().T)/2 for g in G]
        cas=sum(g@g for g in G); print(name,sign,'dim',len(G[0]),'casimir eig',np.round(np.linalg.eigvalsh(cas),4))
        if sign==1:
            w,v=np.linalg.eigh(cas); sub=v[:,w>0.5]
            al=[2*sub.conj().T@g@sub for g in G]
            print(' anticomm', max(np.abs(al[a]@al[b]+al[b]@al[a]-2*(a==b)*np.eye(4)).max() for a in range(3) for b in range(3)))
            print(' axayaz diag', np.round(np.diag(al[0]@al[1]@al[2]),4), 'offdiag', np.abs(al[0]@al[1]@al[2]-np.diag(np.diag(al[0]@al[1]@al[2]))).max())
