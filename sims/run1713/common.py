import sys, json, itertools
sys.path.insert(0, "<local-path>")
from lib import *   # run1711 lib (read only)
import numpy as np
Tm8 = sp.Matrix.hstack(*T)        # 8x4 barycentres
def copymat(Sf): return Tm8.T * Sf * Tm8
SX = {n: copymat(S[n]) for n in RUNGS}
u = sp.Matrix([1,1,1,-3])
SX["par"] = copymat(par_sum(S[18], S[25]))
assert SX["par"] == sp.Rational(3,176)*u*u.T, SX["par"]
d = json.load(open("<local-path>"))
SX["E61"] = sp.Matrix([[sp.Rational(x) for x in row] for row in d["V8+V18"]["St"]])
def sref(a):
    a = vec(a); return sp.eye(8) - a*(a.T*C)
Pc = sp.Matrix(3,3,lambda i,j: 1 if i==(j+1)%3 else 0)   # P e_j = e_{j+1}
Pc4 = sp.diag(Pc, 1)
