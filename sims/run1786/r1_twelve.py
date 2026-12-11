"""Run 1786, reading 1: the sets of twelve among the Higgs-shaped roots; natural states and operators on them (exact)."""
import sys, itertools
sys.path.insert(0, '<local-path>')
from base import *            # E8 roots, pair8, higgs, NEUTRAL, RPLUS, RMINUS, Tvec, SIDE_ROOT ...
from common import C8
import sympy as sp
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)
f = lambda v: pair8(Tvec, v)

def gram(vs): return sp.Matrix([[pair8(a, b) for b in vs] for a in vs])
def describe(name, vs):
    G = gram(vs); ev = G.eigenvals()
    say(f"{name}: {len(vs)} roots; Gram rank {G.rank()}; eigenvalues {dict(ev)}; pairings {sorted(set(G[i,j] for i in range(len(vs)) for j in range(len(vs)) if i!=j))}")
    return G

say("=== the 24 Higgs-shaped roots and their sets of twelve ===")
H24 = list(higgs); NEU = list(NEUTRAL); CHG = [v for v in H24 if Q3(v) != 0]
describe("all 24", H24); G12 = describe("12 neutral", NEU); describe("12 charged", CHG)
# A3 test: the 12 neutral roots closed under reflections in each other, 12 roots of rank 3
S = set(NEU)
closed = all(tuple(x - pair8(a, b)*y for x, y in zip(b, a)) in S for a in NEU for b in NEU)
say("12 neutral closed under their own reflections (a root system):", closed, "; rank", G12.rank())
for nm, vs in (("12 neutral", NEU), ("12 charged", CHG), ("6 r+", [RPLUS[p] for p in sorted(RPLUS)])):
    G = gram(vs)
    for val, mult, vecs in G.eigenvects():
        if val != 0:
            say(f"  {nm}: eigenvalue {val} (x{mult}); eigenvectors {[list(v.T) for v in vecs]}")
Rsum = tuple(sum(RPLUS[p][i] for p in RPLUS) for i in range(8))
say("sum of the six r+ =", Rsum, "; norm", pair8(Rsum, Rsum), "; f =", pair8(Tvec, Rsum), "; T3, Y, Q (x2, x6, x3):", T2(Rsum), Y6(Rsum), Q3(Rsum))
say("the leading Gram eigenvector of the 12 neutral roots, normalised: +-1/sqrt12 on every root (r+ : +, r- : -)")
# decomposition: u = (sum of the six r+)/6, |u| = 1; t = r+ - u
Cm = sp.Matrix(C8)
ip = lambda x, y: (sp.Matrix(x).T*Cm*sp.Matrix(y))[0]
u = sp.Matrix(Rsum)/6
say("u = (sum r+)/6: <u,u> =", ip(u, u), "; <r+, u> for every r+:", sorted(set(ip(RPLUS[p], u) for p in RPLUS)))
T = {p: sp.Matrix(RPLUS[p]) - u for p in RPLUS}
say("t_jk = r+_jk - u: Gram of the six t (order", sorted(T), "):", [[ip(T[p], T[q]) for q in sorted(T)] for p in sorted(T)])
say("so t_ab = -t_cd for complementary pairs, and the three partitions {12|34}, {13|24}, {14|23} give three orthonormal axes:")
say("  r+_jk = u +- e_a: the six r+ are the vertices of an octahedron (three axes) lifted by the unit vector u (norm 1 + 1 = 2)")
for ax, (p, q) in enumerate([((1,2),(3,4)), ((1,3),(2,4)), ((1,4),(2,3))]):
    say(f"  axis {ax+1}: e = t_{p} = -t_{q}; <e, b> = {ip(T[p], sp.Matrix(Tvec))}; f(r+_{p}) = {f(RPLUS[p])}, f(r+_{q}) = {f(RPLUS[q])}")
say("  <u, b> =", ip(u, sp.Matrix(Tvec)), ": f(r+_jk) = -1 + <+-e_a, b>, b's part in the three axes = (2, 1, 0), norm 5; along u: -1")
say("\n=== natural normalised states and operators on the twelve neutral roots ===")
n = 12
psi = sp.Matrix([1]*n)/sp.sqrt(n)
say("uniform state: amplitude on each root =", psi[0], "(= 1/sqrt12 exactly)")
P = G12/8      # projector onto the span (since G^2 = 8 G)
say("G^2 = 8 G:", sp.simplify(G12*G12 - 8*G12) == sp.zeros(n, n), "; projector P = G/8: diagonal", P[0, 0], "off-diagonal values", sorted(set(P[i,j] for i in range(n) for j in range(n) if i != j)))
Gn = G12/sp.sqrt((G12*G12).trace())
say("Gram normalised to unit Frobenius norm: diagonal", sp.nsimplify(Gn[0,0]), "=", sp.N(Gn[0,0]))
Adj = sp.Matrix(n, n, lambda i, j: 1 if abs(G12[i, j]) == 1 else 0)
evA = Adj.eigenvals(); say("adjacency (pairing +-1) eigenvalues:", dict(evA), "; degree", sum(Adj.row(0)))
SAdj = sp.Matrix(n, n, lambda i, j: G12[i, j] if abs(G12[i, j]) == 1 else 0)
say("signed adjacency eigenvalues:", dict(SAdj.eigenvals()))
# the uniform state is not in the span (sum r = 0): <psi| P |psi>
say("<psi|P|psi> =", sp.simplify((psi.T*P*psi)[0]), "(sum of the twelve roots is", tuple(sum(r[i] for r in NEU) for i in range(8)), ")")
# operator f-hat = diag(f) : <psi|f|psi>, <psi|f^2|psi>, normalised f-hat
fv = sp.Matrix([f(r) for r in NEU])
say("<f> =", sum(fv)/n, "; <f^2> =", sp.Rational(sum(x**2 for x in fv), n), "; rms f =", sp.sqrt(sp.Rational(sum(x**2 for x in fv), n)))
say("normalised f-vector (f/|f|) components:", sorted(set(sp.nsimplify(x/sp.sqrt(sum(y**2 for y in fv))) for x in fv)))
say("  per frame: 1/|f| =", 1/sp.sqrt(sum(y**2 for y in fv)), "=", sp.N(1/sp.sqrt(sum(y**2 for y in fv))))
# the six joining roots (up sides r+_12, r+_13, r+_23 ; down sides r-_34, r-_24, r-_14)
UP = [RPLUS[(1,2)], RPLUS[(1,3)], RPLUS[(2,3)]]; DN = [RMINUS[(3,4)], RMINUS[(2,4)], RMINUS[(1,4)]]
say("up joining roots f:", [f(r) for r in UP], "; down:", [f(r) for r in DN])
fu = sp.Matrix([f(r) for r in UP + DN])
say("over the six joining roots: sum f^2 =", sum(x**2 for x in fu), "; 1/|f| =", 1/sp.sqrt(sum(x**2 for x in fu)))
say("Gram of the six joining roots:", gram(UP + DN).tolist(), "eigen", dict(gram(UP + DN).eigenvals()))

say("\n=== other twelves ===")
pairs = sorted(RPLUS)
say("6 pairs x 2 signs = the 12 neutral (as above). 4 copies x 3 sides: the triangle of copies {a,b,c} has sides = 3 pairs;")
for omit in (1, 2, 3, 4):
    tri = [p for p in pairs if omit not in p]
    say(f"  triangle without copy {omit}: sides {tri}; up roots f {[f(RPLUS[p]) for p in tri]}; down roots (complement) f {[f(RMINUS[comp(p)]) for p in tri]}")
say("  the 12 (triangle, side) incidences hit each of the 6 pairs twice: the uniform state on them is the uniform state on the 6 pairs with weight 2/sqrt12 = 1/sqrt3 per pair")
say("\n=== the same construction on one pair and on one triangle ===")
say("uniform on a pair {+r, -r}: amplitude 1/sqrt2 =", 1/sp.sqrt(2), "; on the three sides: 1/sqrt3; on the four copies: 1/2; on the 24: 1/sqrt24")
say("(The hop's balanced mixing s = 1/sqrt2 of CRY-664 is the uniform amplitude on two alternatives; the construction gives 1/sqrt N for any N.)")
open('<local-path>', 'w').write("\n".join(out) + "\n")
