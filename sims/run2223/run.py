"""Run 2223: does P3 (the event of two) force shares to be sizes squared?  Exact sympy and exact Z[zeta8, 1/2].

A  outcome weights of the event (complex and quaternion); BOT-244: plain squares vs sizes squared
B  the powers the event keeps
C  one chi (two lines): what passes g(x) + g(1-x) = 1
D  the pair (two chi, four lines, P3's own setting): every simplex point is an event output; polynomial g forced to x
E  the reached field Z[zeta8, 1/2]: the Galois twist passes, non-additive g fail; the surviving family
"""
from fractions import Fraction as Fr
import itertools, sys
import sympy as sp

out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)

# ---------------------------------------------------------------- A
say("== A. Outcome weights of P3's event")
a1, a2, b1, b2 = sp.symbols("a1 a2 b1 b2", real=True)            # complex amplitudes, one line each
A1, A2, B1, B2 = sp.symbols("A1 A2 B1 B2")
za, zb = a1 + sp.I*a2, b1 + sp.I*b2                     # one line of chi a, the same line of chi b (real parts symbols)
s_, d_ = (za + zb)/sp.sqrt(2), (za - zb)/sp.sqrt(2)
sz = lambda z: sp.expand(z*sp.conjugate(z))
ws, wd = sz(s_), sz(d_)
cross = sp.expand(sp.re(sp.expand(za*sp.conjugate(zb))))
say("|s|^2 - (|a|^2+|b|^2)/2 - Re(a conj b) =", sp.simplify(ws - (sz(za)+sz(zb))/2 - cross))
say("|d|^2 - (|a|^2+|b|^2)/2 + Re(a conj b) =", sp.simplify(wd - (sz(za)+sz(zb))/2 + cross))
say("parallelogram |s|^2+|d|^2-|a|^2-|b|^2 =", sp.simplify(ws + wd - sz(za) - sz(zb)))
say("|s|^2 =", ws, "; total degree in the real coordinates:", sp.Poly(ws, a1, a2, b1, b2).total_degree())

# quaternions: q = t + x i + y j + z k
Q = sp.Quaternion
qa = Q(*sp.symbols("ta xa ya za_", real=True)); qb = Q(*sp.symbols("tb xb yb zb", real=True))
n2 = lambda q: sp.expand(q.a**2 + q.b**2 + q.c**2 + q.d**2)
conjq = lambda q: Q(q.a, -q.b, -q.c, -q.d)
re_ = lambda q: sp.expand(q.a)
qs, qd = (qa + qb), (qa - qb)       # the 1/sqrt2 put back below as factor 1/2 on sizes
eq1 = sp.expand(n2(qs)/2 - (n2(qa)+n2(qb))/2 - re_(qa*conjq(qb)))
eq2 = sp.expand(n2(qs)/2 - (n2(qa)+n2(qb))/2 - re_(qa*qb))
say("quaternion: |q_s|^2 = (|qa|^2+|qb|^2)/2 + Re(qa conj qb): residual", eq1, "(QUA-099's cross term)")
say("            with the plain Re(qa qb) instead: residual nonzero:", eq2 != 0)
plain = lambda q: re_(q*q)
say("the event keeps sum of plain squares Re(q^2) too: residual",
    sp.expand(plain(qs)/2 + plain(qd)/2 - plain(qa) - plain(qb)))
say("  and sum of sizes squared: residual", sp.expand(n2(qs)/2 + n2(qd)/2 - n2(qa) - n2(qb)))
x, y = sp.symbols("x y", real=True)
z = x + sp.I*y
say("single-wire quarter turn z -> i z: Re(z^2) ->", sp.expand(sp.re(sp.expand((sp.I*z)**2))), "; |z|^2 ->",
    sp.expand((sp.I*z)*sp.conjugate(sp.I*z)))
p, q_, r = sp.symbols("p q r")
form = p*x**2 + q_*x*y + r*y**2
qt = sp.expand(form.subs({x: -y, y: x}, simultaneous=True) - form)
sol = sp.solve(sp.Poly(qt, x, y).coeffs(), [p, q_, r], dict=True)
say("real quadratic forms on one line kept by the quarter turn:", sol, "-> only p(x^2+y^2), the size squared")
say("plain square x^2 - y^2 at z = i/2 + 0:", (x**2 - y**2).subs({x: 0, y: sp.Rational(1, 2)}), "(below nothing: P4 excludes)")
say("plain squares of a unit chi (1/sqrt2, i/sqrt2) sum to", sp.simplify((1/sp.sqrt(2))**2 + (sp.I/sp.sqrt(2))**2), "(not one)")

# ---------------------------------------------------------------- B
say("\n== B. Powers kept by the event (two lines, (1,0) -> (1,1)/sqrt2)")
pp = sp.symbols("p", positive=True)
lhs = 2*(1/sp.sqrt(2))**pp
say("sum |out|^p = 2^(1-p/2); equals sum |in|^p = 1 iff p in", sp.solve(sp.Eq(lhs, 1), pp))

# ---------------------------------------------------------------- C
say("\n== C. One chi, two lines: P3's event maps the two-line simplex to itself; g(x)+g(1-x)=1 is all")
X = sp.symbols("X")
c = sp.symbols("c")
gc = X + c*X*(1-X)*(1-2*X)
gs = X + c*sp.sin(2*sp.pi*X)
say("g_c = x + c x(1-x)(1-2x): g(x)+g(1-x)-1 =", sp.simplify(gc + gc.subs(X, 1-X) - 1), "; g(0) =", gc.subs(X, 0))
say("g = x + c sin 2 pi x:     g(x)+g(1-x)-1 =", sp.simplify(gs + gs.subs(X, 1-X) - 1))
# the event on one chi: sizes (x,1-x) -> (1/2 + sqrt(x(1-x)) cos phi, ...): both sum to one, any g with the symmetry passes
ph = sp.symbols("phi", real=True)
xo = sp.Rational(1, 2) + sp.sqrt(X*(1-X))*sp.cos(ph)
say("after the event (phase phi between halves): g_c(x')+g_c(1-x')-1 =", sp.simplify(gc.subs(X, xo) + gc.subs(X, 1-xo) - 1))
# positivity range of g_c: g_c in [0,1] on [0,1] for c in [-1, 1]  (check derivative at 0 and a fine grid)
ok = all(0 <= gc.subs({c: cc, X: Fr(k, 200)}) <= 1 for cc in (-1, -Fr(1, 2), Fr(1, 2), 1) for k in range(201))
say("g_c in [0,1] on a grid of 201 points for c in {-1,-1/2,1/2,1}:", ok, "; at c = -1.01 g'(0) =", sp.diff(gc, X).subs({X: 0, c: -1.01}))
# polynomial solution space of the two-line equation, degree <= 8 in x (<= 16 in chi)
cs = sp.symbols("c0:9")
gp = sum(cs[k]*X**k for k in range(9))
eqs = sp.Poly(sp.expand(gp + gp.subs(X, 1-X) - 1), X).coeffs()
s2 = sp.solve(eqs, cs, dict=True)[0]
free2 = [v for v in cs if v not in s2]
say("two lines, polynomial g of degree <= 8: solution space has", len(free2), "free coefficients:", free2)

# ---------------------------------------------------------------- D
say("\n== D. The pair: two chi, four lines, one normalisation")
def pair_from_sizes(xs):
    """unit chi a, b with event outputs s = (a+b)/sqrt2, d = (a-b)/sqrt2 whose four line sizes are xs (sum 1).
    Pair state (a, b)/sqrt2 in C^4; output (s, d)/sqrt2 ... we use the normalised pair: |s|^2+|d|^2 = 2 for unit a, b,
    line sizes x_i = |out_i|^2 / 2."""
    s = [sp.sqrt(2*xs[0]), sp.sqrt(2*xs[1])]
    d = [sp.I*sp.sqrt(2*xs[2]), sp.I*sp.sqrt(2*xs[3])]          # i makes <s,d> purely imaginary
    a = [sp.simplify((s[k] + d[k])/sp.sqrt(2)) for k in range(2)]
    b = [sp.simplify((s[k] - d[k])/sp.sqrt(2)) for k in range(2)]
    return a, b
for xs in [(Fr(1, 2), Fr(1, 4), Fr(1, 4), 0), (Fr(1, 3), Fr(1, 3), Fr(1, 6), Fr(1, 6)), (Fr(1, 10), Fr(2, 5), Fr(3, 10), Fr(1, 5))]:
    xs = [sp.Rational(v.numerator, v.denominator) for v in xs]
    a, b = pair_from_sizes(xs)
    na = sp.simplify(sum(sz(v) for v in a)); nb = sp.simplify(sum(sz(v) for v in b))
    s = [(a[k]+b[k])/sp.sqrt(2) for k in range(2)]; d = [(a[k]-b[k])/sp.sqrt(2) for k in range(2)]
    got = [sp.simplify(sz(v)/2) for v in s + d]
    say(f"sizes {xs}: |a|^2 = {na}, |b|^2 = {nb}, output line sizes {got};",
        "|s|^2 =", sp.simplify(sum(sz(v) for v in s)), "(in general not 1: the outputs share one normalisation)")
    say("    sum g_c over the four lines - 1 =", sp.factor(sp.simplify(sum(gc.subs(X, v) for v in xs) - 1)),
        "; sum (x + c sin 2 pi x) - 1 =", sp.simplify(sum(gs.subs(X, v) for v in xs) - 1))
# polynomial g on the 4-simplex
x1, x2, x3 = sp.symbols("x1 x2 x3")
x4 = 1 - x1 - x2 - x3
tot = sp.expand(sum(gp.subs(X, v) for v in (x1, x2, x3, x4)) - 1)
s4 = sp.solve(sp.Poly(tot, x1, x2, x3).coeffs(), cs, dict=True)
say("four lines, polynomial g of degree <= 8 (<= 16 in chi):", s4, "-> g = c1 x + (1 - c1)/4: every non-linear term killed, the constant fixed below")
x3only = sp.expand(sum(gp.subs(X, v) for v in (x1, x2, 1 - x1 - x2)) - 1)
both = sp.solve(sp.Poly(tot, x1, x2, x3).coeffs() + eqs, cs, dict=True)
say("four lines with the same g as on one chi (g(x)+g(1-x)=1), or with g(0)=0:", both, "-> g = x")
say("three lines suffice too (non-linear terms):", sp.solve(sp.Poly(x3only, x1, x2).coeffs(), cs, dict=True))
# Cauchy by hand, checked as identities: from sum_4 g = 1: g(0)=0 and g(x)+g(y) = g(x+y)
G = sp.Function("g")
say("by hand: (1,0,0,0),(1/2,1/2,0,0) and g(x)+g(1-x)=1 give g(0)=0; (x,y,1-x-y,0) vs (x+y,1-x-y,0,0) give g(x)+g(y)=g(x+y)")

# ---------------------------------------------------------------- E
say("\n== E. The reached field Z[zeta8, 1/2]: amplitudes as 4 rationals over 1, z, z^2, z^3 (z^4 = -1)")
def mul(u, v):
    r = [Fr(0)]*4
    for i in range(4):
        for j in range(4):
            k = i + j; sgn = 1
            if k >= 4: k -= 4; sgn = -1
            r[k] += sgn*u[i]*v[j]
    return tuple(r)
def add(u, v): return tuple(p + q for p, q in zip(u, v))
def sub(u, v): return tuple(p - q for p, q in zip(u, v))
def conj(u):  # z^-k = -z^(4-k)
    return (u[0], -u[3], -u[2], -u[1])
def tau(u):   # z -> z^3: z^2 -> z^6 = -z^2, z^3 -> z^9 = z
    return (u[0], u[3], -u[2], u[1])
INV_SQRT2 = (Fr(0), Fr(1, 2), Fr(0), Fr(-1, 2))           # (z - z^3)/2 = 1/sqrt2
ZETA = (Fr(0), Fr(1), Fr(0), Fr(0))
def to_q2(u):   # real element of Q(zeta8): a + b z + 0 z^2 - b z^3  ->  a + b sqrt2
    assert u[2] == 0 and u[3] == -u[1], u
    return (u[0], u[1])
def size2(u): return to_q2(mul(u, conj(u)))
def sigma(w): return (w[0], -w[1])
def val(w): return float(w[0]) + float(w[1])*2**0.5
ONE, ZERO = (Fr(1), Fr(0), Fr(0), Fr(0)), (Fr(0),)*4
def H(st, i, j):
    st = list(st); u, v = st[i], st[j]
    st[i], st[j] = mul(add(u, v), INV_SQRT2), mul(sub(u, v), INV_SQRT2)
    return tuple(st)
def T(st, i):
    st = list(st); st[i] = mul(st[i], ZETA); return tuple(st)
gates = [lambda s, i=i, j=j: H(s, i, j) for i, j in itertools.combinations(range(4), 2)] + [lambda s, i=i: T(s, i) for i in range(4)]
start = (ONE, ZERO, ZERO, ZERO)
seen = {start}; frontier = [start]
for depth in range(6):
    nxt = []
    for st in frontier:
        for g in gates:
            n = g(st)
            if n not in seen:
                seen.add(n); nxt.append(n)
    frontier = nxt
say("reached pair states (H on any two of four lines, eighth turn on any line, depth 6):", len(seen))
fails_norm = fails_pos = twisted = 0
gc_fail = 0
gq = lambda w, cc: (lambda v: v + cc*v*(1-v)*(1-2*v))(val(w))
wset = set()
for st in seen:
    ws_ = [size2(u) for u in st]
    tot_b = (sum(w[0] for w in ws_), sum(w[1] for w in ws_))
    tot_s = (sum(sigma(w)[0] for w in ws_), sum(sigma(w)[1] for w in ws_))
    if tot_b != (1, 0) or tot_s != (1, 0): fails_norm += 1
    if any(val(sigma(w)) < -1e-12 for w in ws_): fails_pos += 1
    if any(w[1] != 0 for w in ws_): twisted += 1
    if abs(sum(gq(w, 0.5) for w in ws_) - 1) > 1e-9: gc_fail += 1
    wset.update(ws_)
say(f"Born sum = 1 and twisted sum = 1 on every state: failures {fails_norm}; sigma(w) >= 0: failures {fails_pos};"
    f" states with an irrational weight (twist differs from Born): {twisted}")
say(f"g_c (c = 1/2) summed over the four lines differs from 1 on {gc_fail} of {len(seen)} reached states")
# the additive family on Z[sqrt2,1/2]: g(a + b sqrt2) = a + k b ; positivity on reached weights bounds k
ks = [w for w in wset if w[1] != 0]
lo = max((-w[0]/w[1] for w in ks if w[1] > 0), default=None)
hi = min((-w[0]/w[1] for w in ks if w[1] < 0), default=None)
say("additive g(a + b sqrt2) = a + k b, nonnegative on all reached weights: k in [", float(lo), ",", float(hi),
    "] (id: k = sqrt2 = 1.41421, sigma: k = -sqrt2)")
say("i.e. g = t x + (1-t) sigma(x), t = (1 + k/sqrt2)/2; t in [0,1] up to the reached set's extent")
# a reached state where sigma and Born differ most
best = max(wset, key=lambda w: abs(val(w) - val(sigma(w))))
say("largest gap on a reached weight: w =", f"{best[0]} + {best[1]} sqrt2 = {val(best):.6f}; sigma(w) = {val(sigma(best)):.6f}")
open(__file__.replace("run.py", "out.txt"), "w").write("\n".join(out) + "\n")
