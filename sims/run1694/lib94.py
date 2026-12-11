"""run1694 library: E8 roots, copies, E9 days (exact integers)."""
import sys, itertools, json
sys.path.insert(0,'<local-path>')
import numpy as np
from tower import e8
R=e8.ROOTS; IDX=e8.INDEX
CA=np.array(e8.CARTAN,dtype=object)
DEL=(2,3,4,6,5,4,3,2,1)
def cartan9():
    C=np.zeros((9,9),dtype=object)
    for i in range(8):
        for j in range(8): C[i,j]=e8.CARTAN[i][j]
    C[8,8]=2; C[7,8]=C[8,7]=-1
    return C
C9=cartan9()
def reflm(k,C=C9):   # matrix of mirror of node k (1-based) on simple-root coordinates
    n=C.shape[0]; M=np.eye(n,dtype=object)
    for j in range(n): M[k-1,j]-=C[k-1,j]
    return M
EDGES9=[(1,3),(3,4),(4,2),(4,5),(5,6),(6,7),(7,8),(8,9)]
def topo_word(bits):
    """orientation bit per edge: bit 0 -> first node of the edge applied first. returns word (apply first->last)."""
    succ={i:[] for i in range(1,10)}; indeg={i:0 for i in range(1,10)}
    for (a,b),t in zip(EDGES9,bits):
        u,v=(a,b) if t==0 else (b,a)
        succ[u].append(v); indeg[v]+=1
    w=[]; ready=sorted(i for i in indeg if indeg[i]==0)
    while ready:
        u=ready.pop(0); w.append(u)
        for v in succ[u]:
            indeg[v]-=1
            if indeg[v]==0: ready.append(v)
    return w
def turn_of_word(w):
    T=np.eye(9,dtype=object)
    for k in w: T=reflm(k).dot(T)
    return T
def mpow(T,k):
    out=np.eye(9,dtype=object); base=T
    while k:
        if k&1: out=out.dot(base)
        base=base.dot(base); k>>=1
    return out
def day_b(T):
    """T^30 x = x - (x.b) delta: returns pair[j]=alpha_j.b (j=1..9) or None"""
    D=mpow(T,30)-np.eye(9,dtype=object)
    pair=[]
    for j in range(9):
        col=D[:,j]
        ks=[ -col[i]//DEL[i] for i in range(9)]
        if any(col[i]!=-ks[0]*DEL[i] for i in range(9)): return None
        pair.append(ks[0])
    return pair
def pairing_of_root(e,pair):  # e.b for E8 coefficient vector e: sum e_j pair_j
    return sum(e[j]*pair[j] for j in range(8))
# copies
def trip(v): return (v[5],v[6],v[7])
COPY={1:(1,0,0),2:(1,1,0),3:(1,1,1),4:(-3,-2,-1)}
def copy_roots(c):
    t=COPY[c]; return [v for v in R if trip(v)==t]
# E8 mirror matrices (8x8)
def refl8(k): return reflm(k,np.array(e8.CARTAN,dtype=object))
def word_perm_matrix(word):
    M=np.eye(8,dtype=object)
    for k in word: M=refl8(k).dot(M)
    return M
P24=word_perm_matrix([1,2,3,4,5,7,8])
def mat_apply(M,v): return tuple(int(x) for x in M.dot(np.array(v,dtype=object)))
