import sys; sys.path.insert(0,'<local-path>')
from lib94 import *
import sympy as sp, json
from collections import Counter
def lin_part(T):
    L=np.zeros((8,8),dtype=object)
    for j in range(8):
        u=T[:,j]
        for i in range(8): L[i,j]=u[i]-u[8]*DEL[i]
    return L
def mp8(M,k):
    out=np.eye(8,dtype=object)
    for _ in range(k): out=M.dot(out)
    return out
roots=R
def plane_roots(L10):
    # roots moved by L10 -> the A2 plane = image of (L10-1); list roots in it
    D=sp.Matrix((L10-np.eye(8,dtype=object)).tolist())
    cs=D.columnspace()
    S=sp.Matrix.hstack(*cs)
    out=[]
    for r in roots:
        v=sp.Matrix(r)
        if sp.Matrix.hstack(S,v).rank()==S.rank(): out.append(r)
    return S.rank(),out
Gram=sp.Matrix(e8.CARTAN)
res=Counter()
examples={}
for code in range(256):
    bits=[(code>>i)&1 for i in range(8)]
    w=topo_word(bits); T=turn_of_word(w); L=lin_part(T)
    L10=mp8(L,10)
    rk,pr=plane_roots(L10)
    # express plane roots in simple-root coordinates: which nodes? 
    key=tuple(sorted(set(j+1 for r in pr for j in range(8) if r[j]!=0)))
    res[(rk,len(pr),key)]+=1
    if (rk,len(pr),key) not in examples: examples[(rk,len(pr),key)]=(code,w,pr)
for k,v in res.items(): print(k,v)
# hub-out
bits=[]; dist={4:0,3:1,2:1,5:1,1:2,6:2,7:3,8:4,9:5}
for a,b in EDGES9: bits.append(0 if dist[a]<dist[b] else 1)
T=turn_of_word(topo_word(bits)); L=lin_part(T); L10=mp8(L,10)
print("hub-out plane", plane_roots(L10))
