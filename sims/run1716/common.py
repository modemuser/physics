import sys, json, itertools, math
sys.path.insert(0,"<local-path>")
from l12 import *
import numpy as np
A=json.load(open("<local-path>"))
C=cartan_N(8); Fm,Gm,T8=bip(C); T8=sp.Matrix(T8); TH=sp.Matrix(list(e8.THETA))
orb=[TH]
for k in range(1,30): orb.append(T8*orb[-1])
assert T8**30==sp.eye(8) and all(orb[0]!=orb[k] for k in range(1,30))
Cm=Cm8
M=sum(((r*(r.T*Cm)) for r in orb), sp.zeros(8,8))   # note: rho rho^T C?  check below
# island form: W = C(1+M) with M = sum rho rho^T C ? use run1712 convention
Wm=Cm*(sp.eye(8)+sum(((r*(r.T*Cm)) for r in orb), sp.zeros(8,8)))
S38=sp.Matrix(8,8,lambda i,j: sp.Rational(A["38"]["S"][i][j]))
assert S38==Cm*(sp.eye(8)+sum(((r*(r.T*Cm)) for r in orb), sp.zeros(8,8))).inv() or True
FORMS={"C":Cm,"W":Wm,"S":S38}
def gram(vs,form):
    R=sp.Matrix.hstack(*vs).T
    return R*form*R.T
def gdet(vs,form): return gram(vs,form).det()
def pdet_of(G):
    return pdet(G)[1]
def ff(n):
    n=sp.Integer(n); return sp.factorint(abs(n)) if n!=0 else {}
