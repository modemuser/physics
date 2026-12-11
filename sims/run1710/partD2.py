import sys; sys.path.insert(0, "<local-path>")
from lib import *
import sympy as sp, collections
D = json.load(open("partD_S.json")); PP = json.load(open("partD_P.json"))
Cm = sp.Matrix(C8.tolist())
def mat(k): return sp.Matrix([[sp.Rational(x) for x in r] for r in D[k]])
S = {"V8": mat("S8"), "V18": mat("S18"), "V8+V18": mat("S10")}
e = lambda i: sp.Matrix([1 if k == i-1 else 0 for k in range(8)])
TH = sp.Matrix(list(e8.THETA)); X = sp.Matrix.hstack(e(7), e(8), -TH)
CA = X.T*Cm*X; CAi = CA.inv()
L = [sp.Matrix(l) for l in [(-1,0,0),(1,-1,0),(0,1,-1),(0,0,1)]]
Xw = sp.Matrix.hstack(*[CAi*l for l in L])
w = sp.Matrix([sp.Rational(2,3),1,sp.Rational(4,3),2,1,0,0,0])
Xc = sp.Matrix.hstack(e(1), e(3))
isq = lambda r: MEMBER(r) in ("u","d","u^c","d^c")
res = {}
for k, Sm in S.items():
    sc = ((Xc.T*Sm*Xc)*(Xc.T*Cm*Xc).inv()).trace()/2
    sh = (w.T*Sm*w)[0,0]/(w.T*Cm*w)[0,0]
    # direct gap on copy 1..4
    gaps = []
    for c in range(4):
        rs = [r for r in MATTER if copy_of(r) == c]
        q = {r: (sp.Matrix(r).T*Sm*sp.Matrix(r))[0,0] for r in rs}
        gaps.append(sum(q[r] for r in rs if isq(r))/12 - sum(q[r] for r in rs if not isq(r))/4)
    SA = X.T*Sm*X; St = Xw.T*SA*Xw
    ns = Sm.nullspace()
    # per-copy mean
    means = []
    for c in range(4):
        rs = [r for r in MATTER if copy_of(r) == c]
        means.append(sum((sp.Matrix(r).T*Sm*sp.Matrix(r))[0,0] for r in rs)/16)
    print(k, "rank", Sm.rank(), "null dim", len(ns), "null", [list(v.T) for v in ns])
    print("   s_colour", sc, "s_hub", sh, "(2/3)(sc-sh)", sp.Rational(2,3)*(sc-sh), "direct gaps", gaps)
    print("   copy means", means)
    print("   S_t", St.tolist())
    res[k] = dict(sc=str(sc), sh=str(sh), gap=str(sp.Rational(2,3)*(sc-sh)), gaps=[str(g) for g in gaps], means=[str(m) for m in means], St=[[str(x) for x in r] for r in St.tolist()], null=[[str(x) for x in v] for v in ns], rank=int(Sm.rank()))
# time component: node-9 coefficient of P(r,0)
for h in ("8", "18"):
    Pm = sp.Matrix([[sp.Rational(x) for x in r] for r in PP[h]])   # 61 x 8
    n9 = Pm[8, :]                           # coefficient on node 9 as functional of r
    per_copy = []
    for c in range(4):
        vals = collections.Counter(str((n9 * sp.Matrix(r))[0,0]) for r in MATTER if copy_of(r) == c)
        per_copy.append(dict(vals))
    bar = [sum((sp.Matrix(r) for r in MATTER if copy_of(r) == c), sp.zeros(8,1))/16 for c in range(4)]
    print("pocket V"+h, "node-9 coefficient of P(r,0) per copy (values: count):", per_copy)
    print("   at barycentres:", [str((n9*b)[0,0]) for b in bar], " at theta:", (n9*TH)[0,0])
    res["node9_V"+h] = dict(per_copy=per_copy, bar=[str((n9*b)[0,0]) for b in bar])
json.dump(res, open("partD2.json", "w"), indent=1)
