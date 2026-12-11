import sys; sys.path.insert(0, "<local-path>")
from lib import *
import sympy as sp
Cm = sp.Matrix(C8.tolist())
e = lambda i: sp.Matrix([1 if k == i-1 else 0 for k in range(8)])
TH = sp.Matrix(list(e8.THETA)); X = sp.Matrix.hstack(e(7), e(8), -TH)
CAi = (X.T*Cm*X).inv()
Dm = sp.Matrix([[-1,1,0,0],[0,-1,1,0],[0,0,-1,1]])   # D_{i,a} = d_{a,i+1} - d_{a,i}
out = {}
Sd = {str(N): sp.Matrix([[sp.Rational(str(x)) for x in row] for row in Sfr(N)]) for N in RUNGS}
D = json.load(open("partD_S.json"))
for k in ("S8","S18","S10"): Sd["E61:"+k] = sp.Matrix([[sp.Rational(x) for x in r] for r in D[k]])
B1 = json.load(open("partB1.json"))
for N, S in Sd.items():
    SA = X.T*S*X; R = CAi*SA*CAi
    St = Dm.T*R*Dm
    if N in B1: assert St == sp.Matrix([[sp.Rational(x) for x in r] for r in B1[N]["St"]])
    omega = [CAi[:, i] for i in range(3)]       # fundamental weights in root coords of A3
    # R_ij = S(omega_i, omega_j); also norms of fundamental weights (E8 form): CAi
    print(N, "R = S(omega_i,omega_j) =", R.tolist(), " S_t = D^T R D check ok")
    out[N] = [[str(x) for x in r] for r in R.tolist()]
json.dump(out, open("partB2.json", "w"), indent=1)
