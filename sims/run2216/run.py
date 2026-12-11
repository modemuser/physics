"""Run 2216: Born's premise Z4 (monotonicity / continuity) for weights not reached exactly.

A. The dyadic sandwich on the continuum of states (sympy, exact).
B. The Galois twist on the reached set: Z[zeta8, 1/2] (exact integer class, as run 2212) and the icosians (Q(sqrt5)).
C. Spread of (w, sigma w) on the reached set; the allowed mixtures p_t; continuity at one point.
D. Growing tapes for (3+sqrt5)/8 and 3/8 + sqrt2/4: substitutions and whole-number rules on the tick count.
"""
import itertools, math, sys
from fractions import Fraction as Fr
import sympy as sp

OUT = []
def say(*a):
    s = " ".join(str(x) for x in a)
    print(s); OUT.append(s)

s5, s2 = sp.sqrt(5), sp.sqrt(2)
X1 = (3 + s5)/8            # icosian weight
X2 = sp.Rational(3, 8) + s2/4   # P3's overlapping halves

# ---------------------------------------------------------------- A
say("== A. The dyadic sandwich on the continuum (exact)")
# general unitarity of the Householder turn inside a cell, symbolic
k_ = sp.symbols('k', positive=True)
a1, a2 = sp.symbols('s1 s2', positive=True)        # sqrt r, sqrt r'' ; a1^2 + a2^2 = 2^-k
c = sp.symbols('c', positive=True)                 # 2^{k/2}
psi_n = sp.Matrix([c*a1, 0, 0, c*a2])              # internal state of the mixed cell in A(x)F: |00>,|01>,|10>,|11>
e00 = sp.Matrix([1, 0, 0, 0])
rel = {a2**2: 1/c**2 - a1**2}
def red(e):
    e = sp.expand(e)
    e = e.subs(a2**2, 1/c**2 - a1**2)
    return sp.simplify(e)
v = e00 - psi_n
R = sp.eye(4) - 2*v*v.T/(v.T*v)[0]
say("psi_n normalised:", red((psi_n.T*psi_n)[0]) == 1)
say("R psi_n = |00>:", all(red(t) == 0 for t in (R*psi_n - e00)), "  R|00> = psi_n:",
    all(red(t) == 0 for t in (R*e00 - psi_n)), "  R^T R = 1:", all(red(t) == 0 for t in (R.T*R - sp.eye(4))))

def sandwich(x, k):
    M = 2**k
    n = int(sp.floor(x*M))
    r = sp.nsimplify(x - sp.Rational(n, M))
    rr = sp.Rational(1, M) - r
    assert (r > 0) and (rr > 0)
    sq = sp.sqrt(sp.Rational(1, M))
    psi = {}
    for j in range(M):
        if j < n: psi[(0, 0, j, j)] = sq
        elif j == n:
            psi[(0, 0, j, j)] = sp.sqrt(r); psi[(1, 1, j, j)] = sp.sqrt(rr)
        else: psi[(1, 0, j, j)] = sq
    norm = sp.nsimplify(sp.expand(sum(t**2 for t in psi.values())))
    rho00 = sp.expand(sum(t**2 for (a, f, cc, e), t in psi.items() if a == 0))
    rho11 = sp.expand(sum(t**2 for (a, f, cc, e), t in psi.items() if a == 1))
    rho01 = sp.expand(sum(t*psi.get((1, f, cc, e), 0) for (a, f, cc, e), t in psi.items() if a == 0))
    cells = [sp.expand(sum(t**2 for (a, f, cc, e), t in psi.items() if cc == j)) for j in range(M)]
    # the cell swap (0 n) with V_0 = V_n = Householder R (actual values), undone by swapping e_0 and e_n
    pn = sp.Matrix([sp.sqrt(M)*sp.sqrt(r), 0, 0, sp.sqrt(M)*sp.sqrt(rr)])
    vv = e00 - pn
    RR = sp.eye(4) - 2*vv*vv.T/sp.expand((vv.T*vv)[0])
    idx = [(0, 0), (0, 1), (1, 0), (1, 1)]
    def U(state, i, j, Rm):
        out = {}
        for (a, f, cc, e), t in state.items():
            if cc in (i, j):
                vin = sp.Matrix([1 if (a, f) == q else 0 for q in idx])
                vout = Rm*vin
                c2 = j if cc == i else i
                for q, comp in zip(idx, vout):
                    if comp != 0:
                        key = (q[0], q[1], c2, e)
                        out[key] = out.get(key, 0) + t*comp
            else:
                out[(a, f, cc, e)] = out.get((a, f, cc, e), 0) + t
        return out
    def Pi(state, i, j):
        sw = {i: j, j: i}
        return {(a, f, cc, sw.get(e, e)): t for (a, f, cc, e), t in state.items()}
    lhs = U(psi, 0, n, RR); rhs = Pi(psi, 0, n)
    keys = set(lhs) | set(rhs)
    ok = all(sp.simplify(sp.radsimp(lhs.get(q, 0) - rhs.get(q, 0))) == 0 for q in keys)
    ok2 = True
    if n + 1 < M:   # swap the mixed cell with a pure A=1 cell: Householder between |10> and psi_n
        e10 = sp.Matrix([0, 0, 1, 0]); w_ = e10 - pn
        R2 = sp.eye(4) - 2*w_*w_.T/sp.expand((w_.T*w_)[0])
        lhs2 = U(psi, n + 1, n, R2); rhs2 = Pi(psi, n + 1, n)
        ok2 = all(sp.simplify(sp.radsimp(lhs2.get(q, 0) - rhs2.get(q, 0))) == 0 for q in set(lhs2) | set(rhs2))
    sig = None
    if x.has(s2): sig = x.subs(s2, -s2) - sp.Rational(n, M)
    if x.has(s5): sig = x.subs(s5, -s5) - sp.Rational(n, M)
    return dict(n=n, M=M, norm=norm, rho=(sp.nsimplify(rho00 - x) == 0, sp.nsimplify(rho11 - (1 - x)) == 0, rho01 == 0),
                cells=all(sp.nsimplify(cl - sp.Rational(1, M)) == 0 for cl in cells), Uok=ok, Uok2=ok2,
                lo=sp.Rational(n, M), hi=sp.Rational(n + 1, M), sig_r=sig)

for name, x in [("(3+sqrt5)/8", X1), ("3/8 + sqrt2/4", X2)]:
    say(f"x = {name} = {float(x):.10f}")
    for k in range(1, 5):
        d = sandwich(x, k)
        say(f"  k={k}: n={d['n']}, norm={d['norm']}, rho_A = diag(x,1-x) [{d['rho'][0]},{d['rho'][1]}], off-diag 0 {d['rho'][2]},"
            f" all {d['M']} cells weight 2^-k {d['cells']}, swap (0 n) undone on E {d['Uok']}, swap (n+1 n) undone {d['Uok2']};"
            f"  {d['lo']} <= p <= {d['hi']};  sigma(r) = {sp.nsimplify(d['sig_r'])} = {float(d['sig_r']):+.4f}"
            f" -> auxiliary state {'NOT ' if d['sig_r'] < 0 else ''}in the conjugation-positive set")
say("BY HAND: p(A=0) = sum_j p(A=0,C=j) (Z3, counting); p(A=0,C=j) = p(C=j) = 2^-k for j<n (zero weight, zero count;"
    " cell swap Z1 + Z0L); 0 <= p(A=0,C=n) <= p(C=n) = 2^-k (positivity of a share). So n/2^k <= p <= (n+1)/2^k, all k: p = x.")

# ---------------------------------------------------------------- B
say("\n== B. The Galois twist on the states the events reach: Z[zeta8, 1/2]")
class Z8:
    __slots__ = ("c", "k")
    def __init__(s, c, k=0):
        c = list(c)
        while k > 0 and all(t % 2 == 0 for t in c):
            c = [t//2 for t in c]; k -= 1
        s.c = tuple(c); s.k = k
    def __add__(s, o):
        k = max(s.k, o.k)
        return Z8([a*2**(k - s.k) + b*2**(k - o.k) for a, b in zip(s.c, o.c)], k)
    def __neg__(s): return Z8([-t for t in s.c], s.k)
    def __sub__(s, o): return s + (-o)
    def __mul__(s, o):
        r = [0]*4
        for i, a in enumerate(s.c):
            for j, b in enumerate(o.c):
                if a and b:
                    e = i + j; sg = -1 if e >= 4 else 1
                    r[e % 4] += sg*a*b
        return Z8(r, s.k + o.k)
    def conj(s):
        c0, c1, c2, c3 = s.c
        return Z8([c0, -c3, -c2, -c1], s.k)
    def tau(s):   # zeta -> zeta^3: 1 -> 1, z -> z^3, z^2 -> -z^2, z^3 -> z^9 = z
        c0, c1, c2, c3 = s.c
        return Z8([c0, c3, -c2, c1], s.k)
    def __eq__(s, o): return s.c == o.c and s.k == o.k
    def __hash__(s): return hash((s.c, s.k))
    def val(s):
        z = complex(math.cos(math.pi/4), math.sin(math.pi/4))
        return sum(t*z**i for i, t in enumerate(s.c))/2**s.k
ZERO = Z8([0, 0, 0, 0]); ONE = Z8([1, 0, 0, 0]); ZZ = Z8([0, 1, 0, 0]); II = Z8([0, 0, 1, 0])
INVS2 = Z8([0, 1, 0, -1], 1)
def weight(a):
    n = a*a.conj(); c0, c1, c2, c3 = n.c
    assert c2 == 0 and c1 == -c3
    return (Fr(c0, 2**n.k), Fr(c1, 2**n.k))   # p + q sqrt2
def nonneg(p, q):   # p + q sqrt2 >= 0, exact
    if q >= 0: return p >= 0 or 2*q*q >= p*p
    return p >= 0 and p*p >= 2*q*q
def fl(w, sgn=1): return float(w[0]) + sgn*float(w[1])*math.sqrt(2)

# tau is a ring automorphism commuting with conjugation (checked on a sample; by hand: Galois group of Q(zeta8) is abelian)
import random
random.seed(1)
samp = [Z8([random.randint(-5, 5) for _ in range(4)], random.randint(0, 3)) for _ in range(300)]
hom = all((a*b).tau() == a.tau()*b.tau() and (a + b).tau() == a.tau() + b.tau() for a in samp[:150] for b in samp[150:170])
comm = all(a.conj().tau() == a.tau().conj() for a in samp)
say(f"tau (zeta8 -> zeta8^3) is additive and multiplicative on {150*20} sample pairs: {hom}; commutes with conj: {comm}")
say(f"tau(1/sqrt2) = -1/sqrt2: {INVS2.tau() == -INVS2};  tau(i) = -i: {II.tau() == -II};  tau(zeta) = zeta^3: {ZZ.tau() == ZZ*ZZ*ZZ}")
say("  so tau(H) = -H, tau(phase i) = phase i^3, tau(phase zeta) = phase zeta^3: tau maps the gate set into the group it generates")

def gens(N):
    G = []
    for i, j in itertools.combinations(range(N), 2):
        G.append(("H", i, j)); G.append(("SW", i, j))
    for i in range(N): G.append(("PI", i)); G.append(("P8", i))
    return G
def act(g, v):
    v = list(v)
    if g[0] == "H":
        i, j = g[1], g[2]; a, b = v[i], v[j]
        v[i] = (a + b)*INVS2; v[j] = (a - b)*INVS2
    elif g[0] == "SW":
        i, j = g[1], g[2]; v[i], v[j] = v[j], v[i]
    elif g[0] == "PI": v[g[1]] = v[g[1]]*II
    elif g[0] == "P8": v[g[1]] = v[g[1]]*ZZ
    return tuple(v)

allW = {}   # weight -> example
for N, depth in [(2, 12), (3, 7)]:
    start = tuple([ONE] + [ZERO]*(N - 1))
    seen = {start}; front = [start]; G = gens(N)
    for d in range(depth):
        nf = []
        for vv in front:
            for g in G:
                u = act(g, vv)
                if u not in seen: seen.add(u); nf.append(u)
        front = nf
    bad_eq = bad_pos = bad_sum = 0; bundle = set()
    for vv in seen:
        ws = [weight(a) for a in vv]
        wt = [weight(a.tau()) for a in vv]
        if any(t != (p, -q) for t, (p, q) in zip(wt, ws)): bad_eq += 1
        if not all(nonneg(p, q) for (p, q) in wt): bad_pos += 1
        if (sum(t[0] for t in wt), sum(t[1] for t in wt)) != (1, 0): bad_sum += 1
        for r_ in range(1, N):
            for sub in itertools.combinations(range(N), r_):
                bundle.add((sum(ws[i][0] for i in sub), sum(ws[i][1] for i in sub)))
    for w in bundle: allW.setdefault(w, N)
    rat = [w for w in bundle if w[1] == 0]
    say(f"N={N} lines, depth {depth}: {len(seen)} states; |tau z|^2 = sigma(|z|^2) fails on {bad_eq}; sigma-weights negative on"
        f" {bad_pos}; sigma-weights not summing to 1 on {bad_sum}; bundle weights {len(bundle)}, rational {len(rat)} (fixed by sigma)")
x2 = (Fr(3, 8), Fr(1, 4))
say(f"3/8 + sqrt2/4 reached: {x2 in allW};  twisted chance p_tau = 3/8 - sqrt2/4 = {fl(x2, -1):.6f} against Born {fl(x2):.6f}")
# non-monotone pairs
Ws = sorted(allW, key=fl)
ex = [(w1, w2) for w1, w2 in [((Fr(1, 2), Fr(0)), x2), ((Fr(1, 4), Fr(0)), (Fr(3, 8), Fr(-1, 4)))]]
for w1, w2 in ex:
    say(f"  w={fl(w1):.4f} vs w'={fl(w2):.4f}: Born order {fl(w1) < fl(w2)}, twisted {fl(w1, -1):.4f} vs {fl(w2, -1):.4f}"
        f" order {fl(w1, -1) < fl(w2, -1)}")
nm = sum(1 for a, b in zip(Ws, Ws[1:]) if fl(a, -1) > fl(b, -1))
say(f"  among {len(Ws)} reached weights in Born order, the twisted chance falls at {nm} of {len(Ws)-1} steps: not monotone")

say("\n-- icosians (E8's own turns), Q(sqrt5)")
def qmul(u, v): return (u[0]*v[0] + 5*u[1]*v[1], u[0]*v[1] + u[1]*v[0])
def qadd(u, v): return (u[0] + v[0], u[1] + v[1])
def qneg(u): return (-u[0], -u[1])
def qsig(u): return (u[0], -u[1])
h = (Fr(1, 2), Fr(0)); zero = (Fr(0), Fr(0)); one = (Fr(1), Fr(0))
def hmul(p, q):
    a1_, b1, c1, d1 = p; a2_, b2, c2, d2 = q; m_ = qmul
    return (qadd(qadd(m_(a1_, a2_), qneg(m_(b1, b2))), qadd(qneg(m_(c1, c2)), qneg(m_(d1, d2)))),
            qadd(qadd(m_(a1_, b2), m_(b1, a2_)), qadd(m_(c1, d2), qneg(m_(d1, c2)))),
            qadd(qadd(m_(a1_, c2), qneg(m_(b1, d2))), qadd(m_(c1, a2_), m_(d1, b2))),
            qadd(qadd(m_(a1_, d2), m_(b1, c2)), qadd(qneg(m_(c1, b2)), m_(d1, a2_))))
gI = [(h, h, h, h), (zero, h, (Fr(1, 4), Fr(1, 4)), (Fr(-1, 4), Fr(1, 4)))]
grp = {(one, zero, zero, zero)}; fr = list(grp)
while fr:
    nf = []
    for p in fr:
        for g in gI:
            q = hmul(p, g)
            if q not in grp: grp.add(q); nf.append(q)
    fr = nf
conjgrp = {tuple(qsig(t) for t in q) for q in grp}
closed = all(hmul(p, q) in conjgrp for p in list(conjgrp)[:40] for q in list(conjgrp)[:40])
def qf(u, sgn=1): return float(u[0]) + sgn*float(u[1])*math.sqrt(5)
def qnonneg(u):
    p, q = u
    if q >= 0: return p >= 0 or 5*q*q >= p*p
    return p >= 0 and p*p >= 5*q*q
bad = 0; pairs = set()
for (a, b, cc, d) in grp:
    w = qadd(qmul(a, a), qmul(b, b)); wc = qadd(qmul(cc, cc), qmul(d, d))
    ws_ = qsig(w); wcs = qsig(wc)
    if not (qnonneg(ws_) and qnonneg(wcs) and qadd(ws_, wcs) == one): bad += 1
    pairs.add(w)
say(f"group {len(grp)}; its sqrt5-conjugate is a group of {len(conjgrp)} (closed on a 40x40 sample: {closed}), shares"
    f" {len(grp & conjgrp)} elements with it; twisted weights negative or not summing to 1 on {bad} of {len(grp)}")
for w in sorted(pairs, key=qf):
    say(f"  icosian weight {qf(w):.6f} -> twisted chance {qf(w, -1):.6f}")

# ---------------------------------------------------------------- C
say("\n== C. Spread of (w, sigma w) on the reached set; mixtures p_t = t Born + (1-t) Born o tau")
near = [w for w in allW if abs(fl(w) - 0.5) < 0.05]
sv = [fl(w, -1) for w in near]
say(f"reached weights with |w - 1/2| < 0.05: {len(near)}; their sigma w range [{min(sv):.4f}, {max(sv):.4f}]")
for x0 in (0.25, 0.5, 0.75):
    near = [fl(w, -1) for w in allW if abs(fl(w) - x0) < 0.05]
    say(f"  near w = {x0}: {len(near)} weights, sigma w in [{min(near):.4f}, {max(near):.4f}]")
cells = {(int(fl(w)*10) if fl(w) < 1 else 9, int(fl(w, -1)*10) if fl(w, -1) < 1 else 9) for w in allW}
say(f"(w, sigma w) hit {len(cells)} of the 100 cells of a 0.1 grid on [0,1]^2")
tmax = min((fl(w, -1)/(fl(w, -1) - fl(w)) for w in allW if fl(w, -1) > fl(w) + 1e-12), default=None)
tmin = max((-fl(w, -1)/(fl(w) - fl(w, -1)) for w in allW if fl(w) > fl(w, -1) + 1e-12), default=None)
say(f"positivity of p_t on every reached weight allows t in [{tmin:.6f}, {tmax:.6f}] (digits); by hand the limit is [0, 1]"
    f" (|lambda| <= sqrt2 for p(a + b sqrt2) = a + b lambda)")
say("BY HAND: p_t(Psi)(k) = t |Psi_k|^2 + (1-t) |(tau Psi)_k|^2 satisfies Z0L (a function of the diagonal of rho_A, which"
    " tau maps to sigma of itself), Z1 (tau of a label-permuting turn permutes the same labels), Z3 (additive), positivity,"
    " sum 1, Born on every rational weight; it is Born only at t = 1.")

# ---------------------------------------------------------------- D
say("\n== D. Growing tapes")
phi = (1 + math.sqrt(5))/2
def subst_counts(Mx, gens_):
    a, b = 1, 0; rows = []
    for nn in range(gens_):
        rows.append((a, b))
        a, b = Mx[0][0]*a + Mx[0][1]*b, Mx[1][0]*a + Mx[1][1]*b
    return rows
mp = __import__("mpmath"); mp.mp.dps = 60
X1m = (3 + mp.sqrt(5))/8; X2m = mp.mpf(3)/8 + mp.sqrt(2)/4
for name, Mx, z_a, z_b, blk, xm, lam in [
        ("Fibonacci a->ab, b->a; marks per letter [0,0,(0 if a),1]", [[1, 1], [1, 0]], 3, 2, 4, X1m, -1/phi**2),
        ("Pell a->aab, b->a; marks per letter [0,0,0,(0 if a)x4,1]", [[2, 1], [1, 0]], 7, 3, 8, X2m, (1 - math.sqrt(2))/(1 + math.sqrt(2)))]:
    rows = subst_counts(Mx, 28)
    say(name)
    errs = []
    for nn, (a, b) in enumerate(rows):
        sh = Fr(z_a*a + z_b*b, blk*(a + b))
        err = mp.mpf(sh.numerator)/sh.denominator - xm
        disc = (z_a*a + z_b*b) - blk*(a + b)*xm
        errs.append(err)
        if nn in (1, 2, 3, 5, 10, 20, 27):
            say(f"  frame {nn:2d}: length {blk*(a+b)}, share {sh if nn < 6 else float(sh)}, share - x = {mp.nstr(err, 6)},"
                f" zeros - N x = {mp.nstr(disc, 6)}")
    rat = [float(errs[i+1]/errs[i]) for i in (20, 25)]
    say(f"  error ratio per frame {rat[0]:.8f}, {rat[1]:.8f}; lambda2/lambda1 = {lam:.8f}")
for name, D, xm, sg in [("x = (3+sqrt5)/8", 5, X1m, 1), ("sigma x = (3-sqrt5)/8", 5, (3 - mp.sqrt(5))/8, -1),
                        ("x = 3/8 + sqrt2/4", 8, X2m, 1), ("sigma x = 3/8 - sqrt2/4", 8, mp.mpf(3)/8 - mp.sqrt(2)/4, -1)]:
    # c(N) = floor((3N + sg*sqrt(D) N)/8) with whole numbers only
    def cnt(Nn):
        r_ = math.isqrt(D*Nn*Nn)
        if sg < 0:
            return (3*Nn - r_ - 1)//8          # floor((3N - s)/8) for s irrational in (r_, r_+1)
        return (3*Nn + r_)//8
    bits_ok = all(cnt(Nn) - cnt(Nn - 1) in (0, 1) for Nn in range(1, 20001))
    Nn = 10**6
    worst = max(abs(cnt(m) - m*xm) for m in range(1, 20001))
    say(f"  tick-count rule for {name}: bits in {{0,1}} for N <= 20000: {bits_ok}; share at N=10^6 = {cnt(Nn)/Nn:.7f}"
        f" (target {float(xm):.7f}); max |count - N x| for N <= 20000 = {mp.nstr(worst, 5)}")

with open(__file__.replace("run.py", "out.txt"), "w") as fh:
    fh.write("\n".join(OUT) + "\n")
