import sys; sys.path.insert(0,'sims/run1614')
from run import *
import itertools
def nullvecs(N, rng=3):
    C, T = turn(N)
    M = nullints(C[:8,:]); Mm = Matrix.hstack(*M)
    # reduce to a unimodular-ish basis: rref nullspace is saturated? check via Smith later
    d = Mm.shape[1]
    Gm = Mm.T*C*Mm
    res = []
    for c in itertools.product(range(-rng, rng+1), repeat=d):
        if not any(c): continue
        cv = Matrix(c)
        if (cv.T*Gm*cv)[0] == 0:
            res.append(c)
    return C, T, Mm, Gm, res
for N in (12, 13):
    C, T, Mm, Gm, nulls = nullvecs(N, 2 if N==13 else 3)
    d = Mm.shape[1]
    print("N",N,"dim M",d,"Gram", Gm.tolist(),"det",Gm.det(), "sig", sig_num(Gm))
    # does T preserve M?
    TM = T*Mm
    print(" rank [M|TM] =", Matrix.hstack(Mm,TM).rank(), "(dim M =",d,")")
    # primitive null vectors up to sign; find sets with pairwise -1
    from math import gcd
    from functools import reduce
    prim = []
    for c in nulls:
        g = reduce(gcd, [abs(x) for x in c])
        if g==1: prim.append(Matrix(c))
    print(" #primitive null (coeff range) ", len(prim))
    # clique of d vectors with pairwise product -1
    def ip(a,b): return (a.T*Gm*b)[0]
    # prefer those with pairwise -1; find cliques
    best=None
    idx = list(range(len(prim)))
    def extend(cl, cand):
        global best
        if len(cl)==d:
            best=list(cl); return True
        for i in cand:
            if all(ip(prim[i],prim[j])==-1 for j in cl):
                if extend(cl+[i],[k for k in cand if k>i]): return True
        return False
    ok = extend([], idx)
    print(" clique of size d with pairwise -1:", ok)
    if ok:
        Nn = Matrix.hstack(*[prim[i] for i in best])
        Nfull = Mm*Nn  # in simple-root coords
        print(" null links in root coords:"); 
        for j in range(d): print("  ", list(Nfull[:,j]))
        print(" Gram of links:", (Nfull.T*C*Nfull).tolist(), "det", (Nfull.T*C*Nfull).det())
        print(" index of link span in M:", abs(Nn.det()) if Nn.shape[0]==Nn.shape[1] else None)
        # T images
        TN = T*Nfull
        print(" T applied to links, root coords:")
        for j in range(d): print("  ", list(TN[:,j]), " norm", (TN[:,j].T*C*TN[:,j])[0])
        # is TN in M? coordinates rank
        print(" T n_j in M⊗Q? rank", Matrix.hstack(Nfull,TN).rank())
        # pairing of T n_j with E8 roots
        print(" E8 pairings of T n_j (rows=E8 node):"); sp.pprint((C[:8,:]*TN))
        wv = sum((Nfull[:,j] for j in range(d)), zeros(N,1))
        print(" w=sum n:", list(wv), " w.w=", (wv.T*C*wv)[0])
