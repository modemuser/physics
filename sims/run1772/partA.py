# A: project the Z^4 net onto (T, x) using the Lean's s_i; check the 8 space steps and the fibre
import itertools, sympy as sp
s = [sp.Matrix([sp.Rational(1,2)]*3), sp.Matrix([sp.Rational(1,2),-sp.Rational(1,2),-sp.Rational(1,2)]),
     sp.Matrix([-sp.Rational(1,2),sp.Rational(1,2),-sp.Rational(1,2)]), sp.Matrix([-sp.Rational(1,2),-sp.Rational(1,2),sp.Rational(1,2)])]
print("sum s_i^a s_i^b =", sum((si*si.T for si in s), sp.zeros(3)))
steps=[]
for i in range(4):
    for b in (1,-1):
        steps.append((b, tuple(b*c for c in s[i])))
for t,x in steps: print("T step",t," space step",x," product of 2x signs", sp.prod([2*c for c in x]))
# distinct space steps = 8 sign vectors?
print("distinct:", len(set(x for _,x in steps)))
# space lattice reached and kernel
M = sp.Matrix([[1,1,1,1]] + [[s[i][k] for i in range(4)] for k in range(3)])
print("det of (T,x) map:", M.det(), " kernel of space map:", sp.Matrix([[s[i][k] for i in range(4)] for k in range(3)]).nullspace())
# doubled coordinates reached: all same parity?
pts=set()
import random
for w in itertools.product(range(-3,4),repeat=4):
    x=[sum(w[i]*s[i][k] for i in range(4)) for k in range(3)]
    d=tuple(int(2*c) for c in x); pts.add(d)
print("all same parity:", all(len(set(c%2 for c in d))==1 for d in pts))
# symbol: (1/4) sum_i cos(q.s_i) = cos(q1/2)cos(q2/2)cos(q3/2)
q=sp.symbols('q1:4',real=True)
expr=sum(sp.cos(sum(q[k]*s[i][k] for k in range(3))) for i in range(4))/4
print("symbol identity:", sp.simplify(sp.expand_trig(expr) - sp.cos(q[0]/2)*sp.cos(q[1]/2)*sp.cos(q[2]/2)))
