import sys; sys.path.insert(0,'<local-path>'); sys.path.insert(0,'<local-path>')
from lib70 import *
import sympy, json, random
n=12
G12=np.zeros((n,n),dtype=np.int64)
for i in range(n): G12[i,i]=2
for i in range(10): G12[i,i+1]=G12[i+1,i]=-1
G12[2,11]=G12[11,2]=-1
nv=[np.array(v) for v in ([2,4,6,5,4,3,2,1,0,0,0,3],[2,4,6,5,4,3,2,1,1,0,0,3],[2,4,6,5,4,3,2,1,1,1,0,3],[2,4,6,5,4,3,2,1,1,1,1,3])]
mp={1:0,2:11,3:1,4:2,5:3,6:4,7:5,8:6}
def emb(r):
    v=np.zeros(12,dtype=np.int64)
    for k in range(8): v[mp[k+1]]=r[k]
    return v
# tower node labels per E12 index
NODE_NAME={0:'t1',1:'t3',2:'t4(hub)',3:'t5',4:'t6',5:'t7',6:'t8',7:'alpha=n1-theta',8:'n2-n1',9:'n3-n2',10:'n4-n3',11:'t2'}
ip12=lambda u,v:int(np.array(u)@G12@np.array(v))
def refl12(k,v):
    v=np.array(v); c=int((G12@v)[k]); w=v.copy(); w[k]-=c; return w
# decomposition basis: columns nv[0..3], emb(simple_j) j=0..7
Bmat=sympy.Matrix(12,12,lambda i,j: int(nv[j][i]) if j<4 else int(emb(simple[j-4])[i]))
Binv=Bmat.inv()
def decomp(v):
    x=Binv*sympy.Matrix([int(t) for t in v])
    c=tuple(int(t) for t in x[:4]); e=tuple(int(t) for t in x[4:])
    return c,e   # link coefficients, E8 simple-root coordinates (tower order)
