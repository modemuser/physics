# How many of the links among n chi are free? Each chi is (t; x) with x in three directions.
# A link is (t_a - t_b)^2 - |x_a - x_b|^2. Rank of the slopes of all links in the chi's numbers.
import numpy as np, itertools
rng=np.random.default_rng(1193)
def links(P):                       # P[a] = (t, x1, x2, x3)
    return np.array([(P[a,0]-P[b,0])**2-np.sum((P[a,1:]-P[b,1:])**2) for a,b in itertools.combinations(range(len(P)),2)])
def rank(n, free_t):
    P=rng.normal(size=(n,4)); 
    if not free_t: P[:,0]=0.5
    cols=[(a,c) for a in range(n) for c in (range(4) if free_t else range(1,4))]
    J=np.zeros((n*(n-1)//2,len(cols))); h=1e-6
    for k,(a,c) in enumerate(cols):
        Q=P.copy(); Q[a,c]+=h; R=P.copy(); R[a,c]-=h; J[:,k]=(links(Q)-links(R))/(2*h)
    s=np.linalg.svd(J,compute_uv=False); return int(np.sum(s>1e-6*s[0])), len(s)
for n in (2,3,4,5,6):
    r_eq,_=rank(n,False); r_t,_=rank(n,True)
    print("n = %d chi: %2d links; free with one budget for all: %2d; free with budgets of their own: %2d"%(n,n*(n-1)//2,r_eq,r_t))
