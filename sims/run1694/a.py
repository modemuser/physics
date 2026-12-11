import sys; sys.path.insert(0,'<local-path>')
from lib94 import *
import json
from collections import Counter
OUT={}
A78=word_perm_matrix([7,8]); P=A78.dot(A78)   # P = (turn of 24)^8 : copy1->2->3->1
Pinv=A78
dl8=np.array(DEL[:8],dtype=object)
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
res=[]
for code in range(256):
    bits=[(code>>i)&1 for i in range(8)]
    w=topo_word(bits); T=turn_of_word(w); pair=day_b(T)
    assert pair is not None
    L=lin_part(T)
    # order of L
    k=1; Mk=L
    while not (Mk==np.eye(8,dtype=object)).all():
        Mk=L.dot(Mk); k+=1
    hits=[]
    Mk=np.eye(8,dtype=object)
    for p in range(1,k+1):
        Mk=L.dot(Mk)
        if (Mk==P).all(): hits.append(('P',p))
        if (Mk==Pinv).all(): hits.append(('Pinv',p))
    # fixed-space dimension of L^10 (rank of L^10 - 1)
    L10=mp8(L,10)
    import sympy as sp
    fd=8-sp.Matrix((L10-np.eye(8,dtype=object)).tolist()).rank()
    b_a7=pair[6]; b_a8=pair[7]
    res.append(dict(code=code,word=w,order_L=k,hits=hits,fix_L10=fd,pair=pair,a7b=b_a7,a8b=b_a8,bb=None))
print(Counter(r['order_L'] for r in res)); print(Counter(r['fix_L10'] for r in res))
print("any L^k = P or Pinv:",[ (r['code'],r['hits']) for r in res if r['hits']][:10], sum(1 for r in res if r['hits']))
print("(a7.b,a8.b) distribution:",Counter((r['a7b'],r['a8b']) for r in res).most_common(12))
OUT['orders']=Counter(r['order_L'] for r in res); OUT['fix']=Counter(r['fix_L10'] for r in res)
OUT['n_hits']=sum(1 for r in res if r['hits'])
OUT['a7b_a8b']={str(k):v for k,v in Counter((r['a7b'],r['a8b']) for r in res).items()}
json.dump({k:(dict(v) if isinstance(v,Counter) else v) for k,v in OUT.items()},open('<local-path>','w'),default=str,indent=1)
