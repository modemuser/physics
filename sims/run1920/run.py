# Run 1920. Above the hinge, exactly: the complement of E8 in E_n for n = 9..14. Mathematics of the series (no ticks).
import sympy as sp, itertools, os
out=[]
def comp(n):  # basis: delta, a10, ..., a_n ; delta null, delta.a10 = -1, chain a10 - a11 - ... - a_n
    r=n-9+1; G=sp.zeros(r,r)
    for i in range(1,r): G[i,i]=2
    for i in range(r-1): G[i,i+1]=G[i+1,i]=-1
    return G
for n in range(9,15):
    G=comp(n); import numpy as np; ev=list(np.linalg.eigvalsh(np.array(G.tolist(),dtype=float)))
    sig=(sum(1 for e in ev if e>1e-12), sum(1 for e in ev if e<-1e-12))
    out.append((n,'rank',G.shape[0],'det',G.det() if n>9 else 0,'signature (+,-)',sig))
    if n>=10:
        # U = <delta, delta' = a10 + delta>; rest: e1 = a11 - delta, e_j = a_(10+j)
        r=G.shape[0]; B=sp.zeros(r,r)
        B[0,0]=1; B[1,0]=1; B[1,1]=1
        if r>2: B[2,2]=1; B[2,0]=-1
        for j in range(3,r): B[j,j]=1
        H=B*G*B.T; out.append((n,'in basis (delta, delta_prime, e1, ...):',H.tolist(),'change of basis det',B.det()))
        # null vectors k delta + m delta' + a: norm -2km + |a|^2 ; links: delta, delta', delta + delta' + a with a.a' = 1
        m=r-2
        if m>=1:
            A=H[2:,2:]
            roots=[v for v in itertools.product(range(-1,2),repeat=m) if (sp.Matrix([v])*A*sp.Matrix([v]).T)[0]==2]
            best=0;ex=None
            for k in range(len(roots),0,-1):
                found=False
                for S in itertools.combinations(roots,k):
                    if all((sp.Matrix([a])*A*sp.Matrix([b]).T)[0]==1 for a,b in itertools.combinations(S,2)):
                        best=k;ex=S;found=True;break
                if found: break
            out.append((n,'roots of the A part',len(roots),'largest set of roots with mutual product 1',best,ex,'null links with mutual product -1:',2+best))
        else: out.append((n,'null links with mutual product -1:',2))
here=os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(here,'out.txt'),'w') as f:
    for o in out: f.write(str(o)+'\n'); print(o)
