import sys, json
sys.path.insert(0, "<local-path>")
from lib import *
Cm8 = sp.Matrix(C8)
MATTER = [r for r in RO if COPY.get(r) in LAB]
assert len(MATTER) == 64
def ci(r): return LAB.index(COPY[r])
def isq(r): return MEMBER(r) in ("u","d","u^c","d^c")
Rm = lambda rs: sp.Matrix([list(r) for r in rs]).T   # 8 x n
def second(rs):
    A = Rm(rs); return A*A.T/len(rs)
def bary(rs):
    A = Rm(rs); return A*sp.ones(len(rs),1)/len(rs)
res = {}
for c in range(4):
    qs = [r for r in MATTER if ci(r)==c and isq(r)]; ls = [r for r in MATTER if ci(r)==c and not isq(r)]
    print("copy",c+1,len(qs),len(ls),"bary q",list(bary(qs).T),"bary l",list(bary(ls).T))
# Delta second moment (same in all copies?) 
Ds = []
for c in range(4):
    qs = [r for r in MATTER if ci(r)==c and isq(r)]; ls = [r for r in MATTER if ci(r)==c and not isq(r)]
    Ds.append(second(qs)-second(ls))
print("Delta equal across copies?", [Ds[0]==D for D in Ds])
Dl = Ds[0]
def proj_form(X):  # X: 8 x k columns spanning subspace, returns X (X^T C X)^-1 X^T
    return X*(X.T*Cm8*X).inv()*X.T
e = lambda i: sp.Matrix([1 if k==i-1 else 0 for k in range(8)])
Xc = sp.Matrix.hstack(e(1), e(3))
Cinv = Cm8.inv()
# B-L vector from bl3 functional within span(e1..e5)
X5 = sp.Matrix.hstack(*[e(i) for i in range(1,6)])
C5 = X5.T*Cm8*X5
u = X5*C5.inv()*sp.Matrix([0,0,0,-2,3])
print("u_BL root coords", list(u.T))
a, b = sp.symbols("a b")
Pc = proj_form(Xc); Pu = proj_form(u)
eqs = [ (Dl - a*Pc - b*Pu)[i,j] for i in range(8) for j in range(i,8)]
sol = sp.solve(eqs, [a,b], dict=True)
print("Delta = a Pc + b Pu :", sol)
print("tr Delta", sum(Dl[i,j]*Cm8[i,j] for i in range(8) for j in range(8)))
Op = Dl*Cm8
print("charpoly Delta C:", sp.factor(Op.charpoly().as_expr()))
for val, mult, vecs in Op.eigenvects():
    print("eig", val, mult)
    for v in vecs:
        print("   ", list(v.T), " norm", (v.T*Cm8*v)[0,0])
