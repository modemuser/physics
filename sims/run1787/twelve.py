"""Run 1787 part D (exact): the four copies as four vectors tau_j with r+_{jk} = tau_j + tau_k; the day on them;
E12's four links n_j and their spatial tetrahedron; what is the same and what is not."""
import sys
sys.path.insert(0, '<local-path>')
from fractions import Fraction as Fr
import sympy as sp
from base import *
from common import C8
out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)
def ip(v, w): return sum(Fr(v[i])*C8[i][j]*Fr(w[j]) for i in range(8) for j in range(8) if C8[i][j])
def lin(*terms): return tuple(sum(Fr(c)*Fr(v[i]) for c, v in terms) for i in range(8))
R = {p: RPLUS[p] for p in RPLUS}           # r+ on pairs of places (1..4)
def r(j, k): return R[tuple(sorted((j, k)))]
tau = {}
for j in (1, 2, 3, 4):
    k, l, m = [x for x in (1, 2, 3, 4) if x != j]
    t1 = lin((Fr(1, 2), r(j, k)), (Fr(1, 2), r(j, l)), (Fr(-1, 2), r(k, l)))
    t2 = lin((Fr(1, 2), r(j, k)), (Fr(1, 2), r(j, m)), (Fr(-1, 2), r(k, m)))
    t3 = lin((Fr(1, 2), r(j, l)), (Fr(1, 2), r(j, m)), (Fr(-1, 2), r(l, m)))
    assert t1 == t2 == t3, j
    tau[j] = t1
say("tau_j (root coordinates):", {j: tuple(str(x) for x in v) for j, v in tau.items()})
say("Gram <tau_i, tau_j>:", [[ip(tau[i], tau[j]) for j in (1, 2, 3, 4)] for i in (1, 2, 3, 4)])
say("r+_{jk} = tau_j + tau_k for all six pairs:", all(lin((1, tau[j]), (1, tau[k])) == tuple(Fr(x) for x in r(j, k)) for j in (1, 2, 3, 4) for k in (1, 2, 3, 4) if j < k))
u = lin(*[(Fr(1, 2), tau[j]) for j in (1, 2, 3, 4)])
say("u = (1/2) sum tau:", tuple(str(x) for x in u), " <u,u> =", ip(u, u), "; <tau_j, u> =", [ip(tau[j], u) for j in (1, 2, 3, 4)])
t = {j: lin((1, tau[j]), (Fr(-1, 2), u)) for j in tau}
say("t_j = tau_j - u/2: Gram", [[ip(t[i], t[j]) for j in (1, 2, 3, 4)] for i in (1, 2, 3, 4)], "; sum t =", tuple(str(x) for x in lin(*[(1, t[j]) for j in t])))
say("pair sums t_j + t_k (the octahedron): Gram over the six:",
    [[ip(lin((1, t[a]), (1, t[b])), lin((1, t[c]), (1, t[d]))) for (c, d) in [(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]] for (a, b) in [(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]])
# weights? tau in the weight lattice = pairings with all roots integral (E8 unimodular: weight lattice = root lattice)
say("tau_j in the E8 lattice (integer root coordinates):", {j: all(x.denominator == 1 for x in tau[j]) for j in tau},
    "; pairings of tau_1 with the 240 roots, values:", sorted(set(ip(tau[1], v) for v in roots)))
say("u in the lattice:", all(x.denominator == 1 for x in u), "; pairings of u with roots:", sorted(set(ip(u, v) for v in roots)))
b = tuple(Fr(x) for x in Tvec)
say("the day on the copies: <b, tau_j> =", [ip(b, tau[j]) for j in (1, 2, 3, 4)], "; <b, u> =", ip(b, u), "; <b, t_j> =", [ip(b, t[j]) for j in t])
Pb2 = sum(ip(b, tau[j])**2 for j in tau)
say("|P b|^2 on span(tau) =", Pb2, "; |b|^2 =", ip(b, b), "; ratio", Pb2/ip(b, b))
say("check f(r+_jk) = <b,tau_j> + <b,tau_k>:", {f"{j}{k}": (ip(b, r(j, k)), ip(b, tau[j]) + ip(b, tau[k])) for j in (1, 2, 3, 4) for k in (1, 2, 3, 4) if j < k})
# what tau_j is: pairings with the members of each copy
for j in (1, 2, 3, 4):
    vals = {}
    for c in (1, 2, 3, 4):
        vals[c] = sorted(set(ip(tau[j], v) for v in Mp if copy_of(v) == c))
    say(f"  <tau_{j}, members of copy c> (sets):", vals)
say("  <tau_j, carrier roots>:", sorted(set((ip(tau[1], v)) for v in CARRIERS)))
# Sum over roots of <alpha, x>^2 = 2h |x|^2 identity, rms
say("\nsum_alpha f^2 =", sum(ip(b, v)**2 for v in roots), "= 2 h |b|^2 with h = 30:", 2*30*ip(b, b), "; rms(f)/|b| = sqrt(2/rank) = 1/2")
say("(10,6) roots:", sum(1 for v in roots if abs(v[5]) == 2 or v in Hset), "(counted as 'triplet' + Higgs-shaped)")
# E12 side (sympy, exact): Gram of the four links 0 diag, -1 off; w = sum n
n = sp.symbols('n1:5')
G = sp.Matrix(4, 4, lambda i, j: 0 if i == j else -1)
w = sp.ones(4, 1)
say("\nE12 links: w.w =", (w.T*G*w)[0], "= sum_{i != j} n_i.n_j over", 4*3, "ordered pairs; <n_j, w> =", list(G*w))
# split n_j = alpha * what + s_j, what = w/sqrt12 (timelike, what.what = -1): alpha = -<n_j, what> = 3/sqrt12 = sqrt3/2
al = sp.Rational(3)/sp.sqrt(12)
say("time part of each link alpha = -<n_j, w>/sqrt12 =", sp.nsimplify(al), "; spatial |s_j|^2 = alpha^2 =", sp.nsimplify(al**2),
    "; s_i.s_j = n_i.n_j + alpha^2 =", -1 + sp.nsimplify(al**2))
say("E8 copies: axis part of tau_j along u = 1/2 (Euclidean), spatial t_j: |t|^2 = 3/4, t_i.t_j = -1/4: the SAME tetrahedron as E12's s_j")
say("pair sums: E8 tau_j + tau_k = r+_jk, norm +2 (u part 1, space part norm 1); E12 n_j + n_k, norm", (sp.Matrix([1, 1, 0, 0]).T*G*sp.Matrix([1, 1, 0, 0]))[0],
    "(time part sqrt3, space part norm 1)")
open('<local-path>', 'w').write("\n".join(out) + "\n")
