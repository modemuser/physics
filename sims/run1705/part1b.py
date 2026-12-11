import sys, json
sys.path.insert(0, "<local-path>")
from lib import *
Cm8 = sp.Matrix(C8)
MATTER = [r for r in RO if COPY.get(r) in LAB]
ci = lambda r: LAB.index(COPY[r])
e = lambda i: sp.Matrix([1 if k==i-1 else 0 for k in range(8)])
def pair(r, v): return (sp.Matrix(list(r)).T*Cm8*v)[0,0]
n1,n2,n3 = e(1),e(2),e(3)
def feats(r):
    c = (pair(r,n1), pair(r,n3))
    c2 = sp.Rational(2,3)*(c[0]**2 - c[0]*c[1] + c[1]**2)   # colour norm^2 (A2 weight)
    T3 = sp.Rational(pair(r,n2),2)
    Y = sp.Rational(r[4]) - sp.Rational(5,6)*r[3]          # hyper_A
    r4 = r[3]
    oh = [int(ci(r)==k) for k in range(4)]
    return c2, T3**2, Y, Y**2, r4, r4**2
out = {}
for N,h in RUNGS:
    P = pocket(N,h); S = Smatrix(P)
    q = sp.Matrix([qform(S,r) for r in MATTER])
    res = {}
    for name, cols in [("copy + c2 + T3^2 + Y + Y^2", lambda r: [int(ci(r)==k) for k in range(4)] + list(feats(r)[:4])),
                       ("copy + c2 + T3^2 + r4 + r4^2", lambda r: [int(ci(r)==k) for k in range(4)] + [feats(r)[0], feats(r)[1], feats(r)[4], feats(r)[5]]),
                       ("copy + c2 + T3^2 + Y + Y^2 + r4^2 + (c2*T3^2)", lambda r: [int(ci(r)==k) for k in range(4)] + list(feats(r)[:4]) + [feats(r)[5], feats(r)[0]*feats(r)[1]])]:
        A = sp.Matrix([cols(r) for r in MATTER])
        # exact least squares via normal equations (rank deficient -> use pinv via lstsq on rationals)
        M = A.T*A
        try:
            coef = (M.pinv()*A.T*q)
        except Exception as ex:
            coef = None
        resid = (A*coef - q) if coef is not None else None
        res[name] = {"rank": A.rank(), "resid_sq": str((resid.T*resid)[0,0]) if resid is not None else None, "coef": [str(x) for x in coef] if coef is not None else None}
    out[N] = res
    print(N, {k: (v["rank"], v["resid_sq"]) for k,v in res.items()})
json.dump(out, open("<local-path>","w"), indent=1)
