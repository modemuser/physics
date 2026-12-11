import sys, json
sys.path.insert(0, "<local-path>")
from lib import *
Cm8 = sp.Matrix(C8)
e = lambda i: sp.Matrix([1 if k==i-1 else 0 for k in range(8)])
TH = sp.Matrix(list(e8.THETA))
Xa = sp.Matrix.hstack(e(7), e(8), -TH)    # A3 simple roots chain e7 - e8 - (-theta)
CA = Xa.T*Cm8*Xa
print("A3 Gram", CA)
# weights of the 4 of A3: barycentres of copies
MATTER = [r for r in RO if COPY.get(r) in LAB]
ci = lambda r: LAB.index(COPY[r])
bar = [sum((sp.Matrix(list(r)) for r in MATTER if ci(r)==c), sp.zeros(8,1))/16 for c in range(4)]
print("t_c pairings with A3 roots (Dynkin labels):", [[ (bar[c].T*Cm8*Xa[:,i])[0,0] for i in range(3)] for c in range(4)])
ZERO = {9:5, 13:6, 18:7, 25:8, 38:9}
out = {}
for N,h in RUNGS:
    P = pocket(N,h); S = Smatrix(P)
    SA = Xa.T*S*Xa
    rel = CA.inv()*SA
    ev = rel.eigenvects()
    print("N",N,"zero node",ZERO[N])
    print("  charpoly rel", sp.factor(rel.charpoly().as_expr()))
    for val,mult,vecs in ev:
        print("   eig", sp.nsimplify(val), float(val), mult, [list(v.T) for v in vecs])
    M = sp.Matrix([[ (bar[a].T*S*bar[b])[0,0] for b in range(4)] for a in range(4)])
    print("  S(t_a,t_b)=", M.tolist())
    # null space of S in E8 (zero directions)
    ns = S.nullspace()
    print("  null space of S dim", len(ns), [list(v.T) for v in ns])
    out[N] = {"S_t": [[str(x) for x in row] for row in M.tolist()], "relchar": str(sp.factor(rel.charpoly().as_expr())),
              "null_dim": len(ns), "null": [[str(x) for x in v] for v in ns]}
json.dump(out, open("<local-path>","w"), indent=1)
