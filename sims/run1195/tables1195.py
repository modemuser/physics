# Two tables on n lines. Line k has direction m_k; table s (plus, minus) has amounts f, b on it:
# chi = (f + b; (f - b) m). Cross meetings M[k,l] = meeting(plus on line k, minus on line l).
# How many are free in the 4n amounts? And their parts even and odd under swapping the tables.
import numpy as np, itertools
rng=np.random.default_rng(1195)
def chis(A,M):                      # A[s,k,0]=f, A[s,k,1]=b
    t=A[:,:,0]+A[:,:,1]; x=(A[:,:,0]-A[:,:,1])[:,:,None]*M[None,:,:]
    return t,x
def cross(A,M):
    t,x=chis(A,M); return t[0][:,None]*t[1][None,:]-x[0]@x[1].T          # n by n
def rank_of(fun,M,budget_one=False):
    n=len(M); A=rng.uniform(0.2,0.8,(2,n,2))
    if budget_one: A[:,:,1]=0.5-A[:,:,0]*0.5; A[:,:,0]*=0.5; A[:,:,1]=0.5-A[:,:,0]
    h=1e-6; cols=[]
    for s in range(2):
        for k in range(n):
            dirs=[(1,-1)] if budget_one else [(1,0),(0,1)]
            for d in dirs:
                B=A.copy(); B[s,k,0]+=h*d[0]; B[s,k,1]+=h*d[1]; C=A.copy(); C[s,k,0]-=h*d[0]; C[s,k,1]-=h*d[1]
                cols.append((fun(B,M)-fun(C,M))/(2*h))
    J=np.array(cols).T; sv=np.linalg.svd(J,compute_uv=False); return int(np.sum(sv>1e-7*sv[0]))
allm=lambda A,M: cross(A,M).ravel()
even=lambda A,M: (lambda C:(C+C.T)[np.triu_indices(len(C))])(cross(A,M))
odd=lambda A,M: (lambda C:(C-C.T)[np.triu_indices(len(C),1)])(cross(A,M))
def unit(v): v=np.array(v,float); return v/np.linalg.norm(v)
print("two tables on n lines in general directions (amounts 4n, cross meetings n^2):")
for n in range(1,8):
    M=np.array([unit(rng.normal(size=3)) for _ in range(n)])
    ro=rank_of(odd,M) if n>1 else 0
    print("  n = %d: %2d amounts, %2d cross meetings; free %2d  (even part: %2d entries, free %2d; odd part: %2d entries, free %2d); with budget one for every chi (%2d amounts): free %2d"
          %(n,4*n,n*n,rank_of(allm,M),n*(n+1)//2,rank_of(even,M),n*(n-1)//2,ro,2*n,rank_of(allm,M,True)))
M=np.array([unit(d) for d in [(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)]])
print("the lattice's four lines: 16 amounts, 16 cross meetings; free %d (even %d of 10, odd %d of 6)"%(rank_of(allm,M),rank_of(even,M),rank_of(odd,M)))
M=np.array([unit(d) for d in [(1,0,0),(0,1,0),(0,0,1)]])
print("three lines along the axes: 12 amounts, 9 cross meetings; free %d (even %d of 6, odd %d of 3)"%(rank_of(allm,M),rank_of(even,M),rank_of(odd,M)))
