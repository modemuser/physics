import numpy as np, itertools
from collections import deque
edges=[(1,3),(3,4),(4,2),(4,5),(5,6),(6,7),(7,8)]
C=np.zeros((8,8),dtype=int)
for i in range(8): C[i][i]=2
for a,b in edges: C[a-1][b-1]=C[b-1][a-1]=-1
def Rm(i):
    M=np.eye(8,dtype=int)
    for b in range(8): M[i][b]-=C[i][b]
    return M
R=[Rm(i) for i in range(8)]
def P(idx):
    M=np.eye(8,dtype=int)
    for i in idx: M=M@R[i]
    return M
bip=P([1,2,4,6])@P([0,3,5,7])
tgt=P([3,1,2,0,4,5,6,7])
key=lambda M: M.tobytes()
seen={key(bip):[]}
q=deque([bip])
while q:
    c=q.popleft()
    if (c==tgt).all(): break
    for i in range(8):
        n=R[i]@c@R[i]
        k=key(n)
        if k not in seen:
            seen[k]=[i]+seen[key(c.copy())] if False else None
            seen[k]=[i]+ seen[key(c)]
            q.append(n)
g=seen[key(tgt)]
print('g as product s_g0 s_g1 ...:',g)
G=P(g); Gi=P(g[::-1])
print((G@bip==tgt@G).all(), (G@Gi==np.eye(8,dtype=int)).all(), (Gi@G==np.eye(8,dtype=int)).all())
