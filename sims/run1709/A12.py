# E12 slice: the six pairs among links 1..4 (A1+E+T2) and the net's Sym^2, K in 3D
import sys
sys.path.insert(0,'<local-path>')
from lib88 import Unet, order
from libA import *
from A import analyse, show, tens
S3=np.array([list(np.array(e)/2.0)+[0.0] for e in eps])   # 4 links, y=0
P6=[(i,j) for i in range(4) for j in range(i+1,4)]
def six(Gname,rev=False):
    hop=np.array([S3[i]+S3[j] for i,j in P6])
    Tm=np.array([tens(S3[i],S3[j]) for i,j in P6])
    u=np.ones(6)/np.sqrt(6)
    # A1 = uniform; E+T2 = rest.  also reflect-about-uniform (Grover) and its negative
    G={'(2/6)J-1':2*np.outer(u,u)-np.eye(6),'1-(2/6)J':np.eye(6)-2*np.outer(u,u)}[Gname]
    if not rev: return (lambda K: np.diag(np.exp(1j*hop@np.asarray(K)))@G), Tm, 'E12 six pairs (hop s_i+s_j, ticks of one), '+Gname
    labs=[(p,sg) for sg in (1,-1) for p in range(6)]
    hop2=np.array([sg*hop[p] for p,sg in labs]); Tm2=np.array([Tm[p] for p,sg in labs])
    Rv=np.kron(np.array([[0,1],[1,0]]),np.eye(6))
    G2=np.kron(np.eye(2),G) if True else None
    G12=2*np.outer(np.ones(12),np.ones(12))/12-np.eye(12)
    return (lambda K: Rv@np.diag(np.exp(1j*hop2@np.asarray(K)))@G12), Tm2, 'E12 six pairs x sigma (12), Rev, (2/12)J-1'
def net_sym2():
    n=8
    V8=np.array([list(np.array(t)/2.0)+[0.0] for t in order])
    B=[]
    for i in range(n):
        for j in range(i,n):
            v=np.zeros(n*n)
            if i==j: v[i*n+i]=1
            else: v[i*n+j]=v[j*n+i]=1/np.sqrt(2)
            B.append(v)
    B=np.array(B).T
    KV=np.array([np.outer(a,b).ravel() for a in V8 for b in V8])
    Tm=B.T@KV
    return (lambda K: B.T@np.kron(Unet(np.asarray(K)[:3]/2),Unet(np.asarray(K)[:3]/2))@B), Tm, 'E12 net (8 links) Sym^2 at K/2 each'
K=0.02
dirs={'z':np.array([0,0,1,0.]),'111':np.array([1,1,1,0.])/3**.5,'gen3':np.array([.3,-.5,.7,0])/np.linalg.norm([.3,-.5,.7])}
for Uf,Tm,name in [six('(2/6)J-1'),six('1-(2/6)J'),six('(2/6)J-1',True),net_sym2()]:
    print('==',name)
    for dn,d in dirs.items():
        n3=d[:3].copy()
        out=analyse(Uf,Tm,name,K,n3,lambda K,d=d:K*d)
        # E12 light speed c3 = 1/2 per tick for the net; for pairs print v in units of 1/2 too (analyse uses C=1/sqrt5)
        show([dict(o,speed=o['speed']*C/0.5) for o in out],'direction %s  (v in units of 1/2 = E12 light speed)'%dn)
