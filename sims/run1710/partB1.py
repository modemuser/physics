import sys; sys.path.insert(0, "<local-path>")
from lib import *
import sympy as sp
Cm = sp.Matrix(C8.tolist())
e = lambda i: sp.Matrix([1 if k == i-1 else 0 for k in range(8)])
TH = sp.Matrix(list(e8.THETA))
X = sp.Matrix.hstack(e(7), e(8), -TH)
CA = X.T*Cm*X; CAi = CA.inv()
print("CA", CA.tolist(), "CA^-1", CAi.tolist())
# weights in A3 root coordinates: t_a = x_a with Dynkin labels L_a: x = CA^{-1} L
L = [sp.Matrix(l) for l in [(-1,0,0),(1,-1,0),(0,1,-1),(0,0,1)]]
Xw = sp.Matrix.hstack(*[CAi*l for l in L])       # 3x4
print("weights in root coords", Xw.T.tolist())
# check against barycentres
MATTER_ = MATTER
for c in range(4):
    rs = [r for r in MATTER_ if copy_of(r)==c]
    b = sum((sp.Matrix(list(r)) for r in rs), sp.zeros(8,1))/16
    assert b == X*Xw[:,c], (c, b.T, (X*Xw[:,c]).T)
print("barycentres = A3 weights: OK")
out = {}
for N in RUNGS:
    S = sp.Matrix([[sp.Rational(str(x)) for x in row] for row in Sfr(N)])
    SA = X.T*S*X
    St = Xw.T*SA*Xw
    # time component: <t_a, theta> with E8 form; reading c_a = (t_a, theta)
    print("N", N, "\n  SA =", SA.tolist(), "\n  S_t =", St.tolist(), "\n  row sums", list(St*sp.ones(4,1)), "\n  CAi*SA charpoly", sp.factor((CAi*SA).charpoly().as_expr()), " det SA", SA.det(), "rank", SA.rank())
    out[N] = dict(SA=[[str(x) for x in r] for r in SA.tolist()], St=[[str(x) for x in r] for r in St.tolist()])
time_c = [(sp.Matrix(list(sum((sp.Matrix(list(r)) for r in MATTER if copy_of(r)==c), sp.zeros(8,1))/16)).T*Cm*TH)[0] for c in range(4)]
print("<t_a, theta> =", time_c)
json.dump(out, open("partB1.json","w"), indent=1)
