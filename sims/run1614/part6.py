import sys; sys.path.insert(0,'sims/run1614')
from run import *
for N in (12,13):
    C,T = turn(N)
    Mm = Matrix.hstack(*nullints(C[:8,:]))
    S = Mm
    for it in range(40):
        # S_{k+1} = {v in S: T v in S}
        K = Matrix.hstack(S, -(T*S))   # S a = T S b ... want T S c in span S
        # solve: T S c = S d  -> [T S | -S] [c;d]=0
        ns = Matrix.hstack(T*S, -S).nullspace()
        k = S.shape[1]
        if not ns: S = zeros(N,0); break
        cs = Matrix.hstack(*[n[:k,:] for n in ns])
        Snew = S*cs
        r = Snew.rank()
        Snew = Matrix.hstack(*Snew.columnspace()) if r else zeros(N,0)
        if r == S.rank(): S = Snew; break
        S = Snew
    print("N",N,"largest T-invariant (forward) subspace of M, dim", S.shape[1])
    if N==13:
        w1=Matrix([0,-1,0,0,1,0,-1,0,1,0,-1,0,1]); print(" (x+1) vector E8 pairings:", list(C[:8,:]*w1))
