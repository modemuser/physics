"""Run 1775 follow-up: E12 places/wavefronts across links; b in named Cartan directions."""
import sys; sys.argv=['x']
exec(open('probe.py').read().split("# =====================================================================================\nsay(\"\\n=== Part B/D")[0])
from fractions import Fraction as Fr
import sympy as sp
# s_10 (index 9) on links
s = lambda v: refl(C12, 9, v)
say("s_10 n_1 == n_2:", s(nlink[0]) == nlink[1], " s_10 n_3:", s(nlink[2]) == nlink[2])
# stack root of link 1 at frame n: alpha + n delta_1 = alpha - n n_1 ; light root on link 2: n_2 + e
bad = 0; perp = 0
for a in roots:
    for e in roots[::3]:
        for n in range(-3, 4):
            v = add(tuple(a)+(0,)*4, scal(-n, nlink[0])); p = add(nlink[1], tuple(e)+(0,)*4)
            val = form(C12, v, p)
            if val != pair8(a, e) + n: bad += 1
            if val == 0: perp += 1
say("<alpha - n n_1, n_2 + e> = alpha.e + n : failures", bad)
# per place on link 2 the 240 stack-1 roots at right angles (n = -alpha.e) -- one per alpha
say("so the link-2 light root n_2 + e is at right angles to exactly the 240 roots alpha at frame n = -alpha.e of link 1's stack")
# b in named Cartan directions: SO(10) x SU(4) split: T3L, T3R, B-L, colour (2T3c, H8c), A3 coroots
Tvec = (3,6,8,15,10,6,3,1)
def T2(v): return 2*v[1] - v[3]                         # 2 T3L  (weakVec)
def T3R2(v): return 2*v[4] - v[3] - v[5]
def BL3(v): return -2*v[3] + 3*v[5]                     # 3(B-L)
def c1(v): return 2*v[0] - v[2]                         # GaugeAnomalies c1 = pair with node 1? check below
def H8(v): return None
# use colour from the wires: pairing with node 1 and node 3 roots
def col1(v): return pair8(unit(8,0), v)
def col3(v): return pair8(unit(8,2), v)
def a7(v): return pair8(unit(8,6), v)
def a8(v): return pair8(unit(8,7), v)
def a0(v): return pair8(scal(-1,theta), v)
fns = [('2T3L',T2),('2T3R',T3R2),('3(B-L)',BL3),('col<a1>',col1),('col<a3>',col3),('A3<a7>',a7),('A3<a8>',a8),('A3<a0>',a0)]
A = sp.Matrix([[fn(a) for _, fn in fns] for a in roots]); y = sp.Matrix([pair8(Tvec, a) for a in roots])
print("rank", A.rank())
sol = (A.T*A).LUsolve(A.T*y); print("f =", " + ".join(f"({sp.nsimplify(c)})*{n}" for (n,_), c in zip(fns, sol)))
print("exact:", all(x == 0 for x in A*sol - y))
# colour part: is col1/col3 a colour direction? check: weak, B-L, T3R, A3 vanish on colour roots
# A3 roots and D5 roots
d5 = [a for a in roots if a[5]==0 and a[6]==0 and a[7]==0]
a3r = [a for a in roots if all(pair8(a, unit(8,i))==0 for i in range(5))]
print("D5 roots", len(d5), " A3 roots (orthogonal to nodes 1..5)", len(a3r))
print("f on A3 roots:", sorted(pair8(Tvec,a) for a in a3r))
print("f on D5 roots: values", sorted(set(pair8(Tvec,a) for a in d5)))
# projection of b on D5 and A3 spans: |b_D5|^2, |b_A3|^2 via sum over roots of each (sum (a.u)^2 = 2h |u_proj|^2)
sD5 = sum(Fr(pair8(Tvec,a))**2 for a in d5); sA3 = sum(Fr(pair8(Tvec,a))**2 for a in a3r)
print("|b_D5|^2 =", sD5/(2*8), " |b_A3|^2 =", sA3/(2*4), " sum =", sD5/16 + sA3/8)
# frequency of 'frames a day' within the copies: f on each 16 by A3 label
from collections import defaultdict
g = defaultdict(list)
for a in roots: g[(a7(a),a8(a),a0(a))].append(pair8(Tvec,a))
for k,v in sorted(g.items()):
    if len(v)==16: print("A3 weight", k, "f values", sorted(v), "mean", Fr(sum(v),16))
