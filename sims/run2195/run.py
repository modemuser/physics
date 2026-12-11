# Run 2195: hydrogen's higher levels across pixels; Pauli's energies; Dirac's labels; Fock's sphere against the modem.
# Exact throughout (Fractions, integer counts, sympy). Small memory.
import itertools, collections, sys
from fractions import Fraction as F
import sympy as sp

def hdr(s): print("\n" + "=" * 8 + " " + s)

# ---------------------------------------------------------------- E8 roots (run 2193's frame)
roots = []
for i, j in itertools.combinations(range(8), 2):
    for si in (1, -1):
        for sj in (1, -1):
            v = [F(0)] * 8; v[i] = F(si); v[j] = F(sj); roots.append(tuple(v))
for s in itertools.product((1, -1), repeat=8):
    if s.count(-1) % 2 == 0: roots.append(tuple(F(x, 2) for x in s))
assert len(roots) == 240
rootset = set(roots)
Z = F(0)

def w4(r, a=0, b=1):  # (m_L, m_R) of the so(4) on Cartan coordinates a, b of so(16)
    return ((r[a] + r[b]) / 2, (r[a] - r[b]) / 2)

def peel(cnt, nfac):
    """decompose a weight multiset of (su2)^nfac (tuples of 2*nfac? no: tuples of nfac spins' m) into irreps"""
    cnt = collections.Counter({k: v for k, v in cnt.items() if v}); out = collections.Counter()
    while cnt:
        top = max(cnt)  # lexicographic max is a highest weight
        n = cnt[top]; out[top] += n
        for ms in itertools.product(*[[top[i] - t for t in range(int(2 * top[i]) + 1)] for i in range(nfac)]):
            cnt[ms] -= n
            if cnt[ms] < 0: raise ValueError("not a character")
            if cnt[ms] == 0: del cnt[ms]
    return out

def dimj(t):
    d = 1
    for j in t: d *= int(2 * j + 1)
    return d

def fmt(t): return "(" + ",".join(str(x) for x in t) + ")"

def adj_weights(wfun):
    return collections.Counter([wfun(r) for r in roots] + [wfun((Z,) * 8)] * 8)

# ================================================================ PART 1
hdr("PART 1a: the 12 copies of (1/2,1/2) inside one E8 (so(4) on Cartan coords 0,1)")
h = F(1, 2)
vec_w = {(h, h), (-h, -h), (h, -h), (-h, h)}
copies = collections.defaultdict(list)
for r in roots:
    if w4(r) in vec_w and all(x.denominator == 1 for x in r):
        b = [i for i in range(2, 8) if r[i] != 0]
        assert len(b) == 1
        copies[(b[0], int(r[b[0]]))].append(r)
# half-integer roots never have weight (±1/2,±1/2) with nonzero mixed? check all roots of vector weight
allvec = [r for r in roots if w4(r) in vec_w]
print("roots with a 4-vector weight:", len(allvec), " integer ones:", sum(len(v) for v in copies.values()))
halfvec = [r for r in allvec if r[0].denominator == 2]
print("half-integer roots with weights in the 4-vector set:", len(halfvec), "(these belong to (1/2,0)/(0,1/2)? check below)")
# decide: a copy of (1/2,1/2) must be a full multiplet; peel the integer ones
for key in sorted(copies):
    ws = collections.Counter(w4(r) for r in copies[key])
    assert peel(ws, 2) == collections.Counter({(h, h): 1}), key
print("copies (b, sign) -> 4 roots each, each exactly one (1/2,1/2):")
for key in sorted(copies): print("  copy e_%d sign %+d :" % key, [tuple(int(x) for x in r) for r in copies[key]])
print("number of copies:", len(copies), "; conjugate pairs (b,+)/(b,-):", len({k[0] for k in copies}))
# the half-integer roots with weight in vec_w: e.g. r0 = r1 = 1/2 -> (1/2, 0): NOT in vec_w. so should be 0
assert len(halfvec) == 0

hdr("PART 1b: the 12 copies under so(4)^4 (Cartan pairs (0,1),(2,3),(4,5),(6,7)): the 16 as four fours")
pairs = [(0, 1), (2, 3), (4, 5), (6, 7)]
def w16(r): return tuple(x for (a, b) in pairs for x in w4(r, a, b))
ws = collections.Counter(w16(r) for rs in copies.values() for r in rs)
dec = peel(ws, 8)
for t, n in sorted(dec.items()): print("  ", fmt(t), "dim", dimj(t), "x", n)
print("so the 12 copies = 3 sets of 4: each set is a 4-vector (1/2,1/2) of one of the other three fours")
# which copies go together
sets = collections.defaultdict(list)
for (b, s) in copies: sets[b // 2].append((b, s))
print("  sets:", {k: sorted(v) for k, v in sets.items()})
# whole 248 under so(4)^4
dec248 = peel(collections.Counter([w16(r) for r in roots] + [(Z,) * 8] * 8), 8)
print("whole 248 under so(4)^4 = su(2)^8:")
for t, n in sorted(dec248.items(), key=lambda x: -dimj(x[0])): print("  ", fmt(t), "dim", dimj(t), "x", n)
print("  check", sum(dimj(t) * n for t, n in dec248.items()))

hdr("PART 1c: k copies of the 4-vector, one per pixel (k distinct pixels): V^(x)k, Sym^k V, harmonic part")
V = [(h, h), (-h, -h), (h, -h), (-h, h)]
def conv(A, B):
    C = collections.Counter()
    for a, x in A.items():
        for b, y in B.items(): C[(a[0] + b[0], a[1] + b[1])] += x * y
    return C
Vc = collections.Counter(V)
P = collections.Counter({(Z, Z): 1})
for k in range(1, 6):
    P = conv(P, Vc)
    dt = peel(P, 2)
    sym = collections.Counter(tuple(sum(c[i] for c in comb) for i in range(2)) for comb in itertools.combinations_with_replacement(V, k))
    ds = peel(sym, 2)
    kk = F(k, 2)
    print(" k=%d  V^(x)k: (k/2,k/2) x%d of %d irreps, total dim %d;  Sym^k = %s;  harmonic (k/2,k/2) dim %d = (k+1)^2 = %d"
          % (k, dt[(kk, kk)], sum(dt.values()), 4 ** k,
             " + ".join(fmt(t) for t in sorted(ds, reverse=True)), dimj((kk, kk)), (k + 1) ** 2))
    assert dt[(kk, kk)] == 1 and all(t[0] == t[1] for t in ds) and set(ds.values()) == {1}
    print("        all (j,j) in V^(x)k with multiplicity:", {fmt(t): n for t, n in sorted(dt.items(), reverse=True) if t[0] == t[1]})

hdr("PART 1d: whole pixels: the (j,j) content of 248^(x)k, k = 1..5 (so(4) on coords 0,1)")
A = adj_weights(w4)
P = collections.Counter({(Z, Z): 1})
for k in range(1, 6):
    P = conv(P, A)
    d = peel(P, 2)
    jj = {fmt(t): n for t, n in sorted(d.items()) if t[0] == t[1]}
    print(" k=%d pixels: levels n = %s ; multiplicities %s" % (k, [int(2 * t[0] + 1) for t in sorted(d) if t[0] == t[1]], jj))
    print("        largest j_L in 248^(x)%d: %s ; total dim check %s" % (k, max(t[0] for t in d), sum(dimj(t) * n for t, n in d.items()) == 248 ** k))

hdr("PART 1e: the pixel's own bracket on two copies: rank (sign-free: [E_a,E_b] = +-E_{a+b} if a+b a root, +-H_a if a+b=0)")
def bracket_image(X, Y):
    Etargets = set(); Hs = []
    for a in X:
        for b in Y:
            s = tuple(x + y for x, y in zip(a, b))
            if all(x == 0 for x in s): Hs.append(a)
            elif s in rootset: Etargets.add(s)
    Hrank = sp.Matrix([list(v) for v in Hs]).rank() if Hs else 0
    imgw = collections.Counter([w4(t) for t in Etargets] + [(Z, Z)] * Hrank)
    return len(Etargets) + Hrank, imgw
for (lab, c1, c2) in [("V_(2,+) x V_(2,-)  (conjugate pair)", (2, 1), (2, -1)),
                      ("V_(2,+) x V_(3,+)", (2, 1), (3, 1)),
                      ("V_(2,+) x V_(3,-)", (2, 1), (3, -1)),
                      ("V_(2,+) x V_(5,+)  (another four)", (2, 1), (5, 1)),
                      ("V_(2,+) x V_(2,+)  (same copy)", (2, 1), (2, 1))]:
    rk, imgw = bracket_image(copies[c1], copies[c2])
    tens = conv(collections.Counter(w4(r) for r in copies[c1]), collections.Counter(w4(r) for r in copies[c2]))
    ker = tens.copy(); ker.subtract(imgw)
    print("  %-38s rank %d, image %s, kernel %s" % (lab, rk, dict((fmt(t), n) for t, n in peel(imgw, 2).items()),
                                                  dict((fmt(t), n) for t, n in peel(ker, 2).items())))
# all pairs of copies at once: total
rk_all = {}
for c1 in sorted(copies):
    for c2 in sorted(copies):
        rk_all[(c1, c2)] = bracket_image(copies[c1], copies[c2])[0]
print("  ranks over all 144 ordered pairs:", collections.Counter(rk_all.values()))

hdr("PART 1f: other so(4) inside so(16) inside E8: every real 16-dim representation of so(4), both spinor chiralities")
irreps = []
for a2 in range(0, 16):
    for b2 in range(0, 16):
        d = (a2 + 1) * (b2 + 1)
        real = (a2 + b2) % 2 == 0
        rd = d if real else 2 * d
        if rd <= 16 and (a2, b2) != (0, 0): irreps.append(((F(a2, 2), F(b2, 2)), rd, 1 if real else 2))
def wts(j):
    return [(j[0] - s, j[1] - t) for s in range(int(2 * j[0]) + 1) for t in range(int(2 * j[1]) + 1)]
results = []
def rec(i, left, chosen):
    if left == 0:
        results.append(list(chosen)); return
    if i == len(irreps):
        if left > 0: results.append(list(chosen) + [("singlets", left)])
        return
    j, rd, mult = irreps[i]
    for c in range(0, left // rd + 1):
        rec(i + 1, left - c * rd, chosen + ([(j, c * mult)] if c else []))
rec(0, 16, [])
print("  real 16-dim representations of so(4) (singlets filling the rest), nontrivial:", len(results) - 0)
summary = []
for rep in results:
    W = []
    for item in rep:
        if item[0] == "singlets": W += [(Z, Z)] * item[1]
        else: W += wts(item[0]) * item[1]
    assert len(W) == 16
    pos = sorted([w for w in W if w > (Z, Z)]); zer = [w for w in W if w == (Z, Z)]
    assert len(zer) % 2 == 0
    c = pos + [(Z, Z)] * (len(zer) // 2)
    assert len(c) == 8
    if all(x == (Z, Z) for x in c): continue
    for chir in (0, 1):
        A = collections.Counter()
        for i, jx in itertools.combinations(range(8), 2):
            for si in (1, -1):
                for sj in (1, -1):
                    A[(si * c[i][0] + sj * c[jx][0], si * c[i][1] + sj * c[jx][1])] += 1
        A[(Z, Z)] += 8
        for s in itertools.product((1, -1), repeat=8):
            if s.count(-1) % 2 == chir:
                A[(sum(s[i] * c[i][0] for i in range(8)) / 2, sum(s[i] * c[i][1] for i in range(8)) / 2)] += 1
        try: d = peel(A, 2)
        except ValueError: print("  !! not a character", rep); continue
        assert sum(dimj(t) * n for t, n in d.items()) == 248
        levels = sorted(int(2 * t[0] + 1) for t in d if t[0] == t[1])
        N = 0
        while N + 1 in levels: N += 1
        summary.append((N, max(levels) if levels else 0, rep, chir, {fmt(t): n for t, n in sorted(d.items()) if t[0] == t[1]}))
def repstr(rep): return " + ".join(("%d%s" % (it[1], fmt(it[0])) if it[0] != "singlets" else "%d(0,0)" % it[1]) for it in rep)
summary.sort(key=lambda x: (-x[0], -x[1]))
print("  embeddings examined (rep x chirality):", len(summary))
print("  distribution of N = largest n with levels 1..N all present:", collections.Counter(s[0] for s in summary))
print("  distribution of the largest level present:", collections.Counter(s[1] for s in summary))
print("  the best ten:")
for s in summary[:10]: print("   N=%d max=%d  16 = %s  chir %d  (j,j): %s" % (s[0], s[1], repstr(s[2]), s[3], s[4]))
print("  the embeddings whose largest level is 5 or more:")
for s_ in sorted(summary, key=lambda x: -x[1]):
    if s_[1] >= 5: print("   N=%d max=%d  16 = %s  chir %d  (j,j): %s" % (s_[0], s_[1], repstr(s_[2]), s_[3], s_[4]))
print("  run 2193's embedding for comparison:")
for s in summary:
    if repstr(s[2]) == "1(1/2,1/2) + 12(0,0)": print("   N=%d max=%d chir %d (j,j): %s" % (s[0], s[1], s[3], s[4]))
def canon(rep): return sorted((str(it[0]), it[1]) for it in rep)
for target in [[((h, h), 1), ((F(1), F(1)), 1), ("singlets", 3)], [((F(3, 2), F(3, 2)), 1)], [((F(1), F(1)), 1), ("singlets", 7)]]:
    for s in summary:
        if canon(s[2]) == canon(target): print("   [%s] N=%d max=%d chir %d (j,j): %s" % (repstr(target), s[0], s[1], s[3], s[4]))

# ================================================================ PART 2
hdr("PART 2a: Pauli's algebraic solution on (j,j)")
j, m, k, hb, E = sp.symbols('j m k hbar E')
sol = sp.solve(sp.Eq(2 * (j * (j + 1) + j * (j + 1)) * hb**2, -m * k**2 / (2 * E) - hb**2), E)
print("  from 2(C_L + C_R) hbar^2 = L^2 + A'^2 = -m k^2/(2E) - hbar^2 with C_L = C_R = j(j+1):  E =", sol)
print("  minus -m k^2/(2 hbar^2 (2j+1)^2):", sp.simplify(sol[0] + m * k**2 / (2 * hb**2 * (2 * j + 1)**2)))
print("  (2j+1)^2 - (1 + 4 j(j+1)) =", sp.expand((2 * j + 1)**2 - 1 - 4 * j * (j + 1)))

hdr("PART 2b: Pauli's identity (the 1/r dynamics), classical exactly and quantum exactly at Pythagorean points")
x, y, z, px, py, pz = sp.symbols('x y z p_x p_y p_z', real=True)
r = sp.sqrt(x**2 + y**2 + z**2)
R = sp.Matrix([x, y, z]); Pm = sp.Matrix([px, py, pz])
Lc = R.cross(Pm); Ac = Pm.cross(Lc) - m * k * R / r
Hc = Pm.dot(Pm) / (2 * m) - k / r
print("  classical A.A - (m^2 k^2 + 2 m H L.L) =", sp.simplify(sp.expand(Ac.dot(Ac) - m**2 * k**2 - 2 * m * Hc * Lc.dot(Lc))))
X = [x, y, z]
def p_(i, f): return -sp.I * sp.diff(f, X[i])
eps = lambda a, b, c: sp.LeviCivita(a, b, c)
def L_(i, f): return sum(eps(i, a, b) * X[a] * p_(b, f) for a in range(3) for b in range(3) if eps(i, a, b) != 0)
def pxL(i, f): return sum(eps(i, a, b) * p_(a, L_(b, f)) for a in range(3) for b in range(3) if eps(i, a, b) != 0)
def Lxp(i, f): return sum(eps(i, a, b) * L_(a, p_(b, f)) for a in range(3) for b in range(3) if eps(i, a, b) != 0)
def A_(i, f): return (pxL(i, f) - Lxp(i, f)) / 2 - m * k * X[i] / r * f
def H_(f): return sum(p_(i, p_(i, f)) for i in range(3)) / (2 * m) - k / r * f
def L2(f): return sum(L_(i, L_(i, f)) for i in range(3))
tests = [(x + 2 * y * z + z**2 + 1) * sp.exp(-r), x * y * sp.exp(-r / 2) + z, (x**2 - y * z) * sp.exp(-2 * r)]
pts = [(1, 2, 2), (2, 3, 6), (1, 4, 8), (2, 6, 9)]
for f in tests:
    lhs = sum(A_(i, A_(i, f)) for i in range(3))
    rhs = m**2 * k**2 * f + 2 * m * H_(L2(f) + f)   # hbar = 1: A^2 = m^2k^2 + 2mH(L^2 + 1)
    diff = lhs - rhs
    vals = [sp.simplify(diff.subs({x: a, y: b, z: c})) for (a, b, c) in pts]
    print("  quantum, test f =", f, ": residual at", pts, "=", vals)

hdr("PART 2c: Dirac's labels from the multiplet (J,J) (x) spin 1/2, J = (n-1)/2")
for n in range(1, 9):
    J = F(n - 1, 2)
    # diagonal SU(2) content of (J,J): l = 0..2J
    diag = peel(collections.Counter((a + b,) for a in [J - t for t in range(n)] for b in [J - t for t in range(n)]), 1)
    ls = sorted(int(t[0]) for t in diag)
    states = collections.Counter(); labels = []
    for l in ls:
        for jj in ([F(1, 2)] if l == 0 else [F(2 * l - 1, 2), F(2 * l + 1, 2)]):
            kap = -(l + 1) if jj == l + F(1, 2) else l
            states[abs(kap)] += int(2 * jj + 1); labels.append((l, jj, kap, n - abs(kap)))
    ok = sum(states.values()) == 2 * n * n and all(states[K] == (4 * K if K < n else 2 * n) for K in states)
    print("  n=%d: l = %s ; states by |kappa| %s ; total %d = 2n^2: %s" % (n, ls, dict(sorted(states.items())), sum(states.values()), ok))
    if n <= 3: print("        (l, j, kappa, n_r):", [(l, str(jj), kp, nr) for (l, jj, kp, nr) in labels])
Za, Kk, nn = sp.symbols('Zalpha K n', positive=True)
gam = sp.sqrt(Kk**2 - Za**2)
Ed = 1 / sp.sqrt(1 + Za**2 / (nn - Kk + gam)**2)
ser = sp.series(Ed, Za, 0, 7).removeO()
target = 1 - Za**2 / (2 * nn**2) - Za**4 / (2 * nn**4) * (nn / Kk - sp.Rational(3, 4))
print("  E/m series to (Za)^4 minus [1 - (Za)^2/(2n^2) - (Za)^4/(2n^4)(n/|kappa| - 3/4)]:",
      sp.simplify(sp.expand(ser - target).coeff(Za, 2)), sp.simplify(sp.expand(ser - target).coeff(Za, 4)))
print("  (Za)^6 coefficient:", sp.factor(sp.simplify(sp.expand(ser).coeff(Za, 6))))
psi = sp.asin(Za / Kk)
print("  K cos(psi) - sqrt(K^2 - Za^2) =", sp.simplify(Kk * sp.cos(psi) - gam))
print("  the (Za)^2 term depends on n only (SO(4) intact); |kappa| enters first at (Za)^4 through psi; +-kappa stay degenerate")

# ================================================================ PART 3
hdr("PART 3: Fock's stereographic sphere against the modem's Mercator projection")
p, p0, ph, chi, th = sp.symbols('p p_0 phi chi theta', positive=True)
xi4 = (p0**2 - p**2) / (p0**2 + p**2); xin = 2 * p * p0 / (p**2 + p0**2)
print("  Fock: xi4^2 + |xi|^2 - 1 =", sp.simplify(xi4**2 + xin**2 - 1))
print("  tan(chi/2) with cos chi = xi4: (1 - xi4)/|xi| =", sp.simplify((1 - xi4) / xin))
# (a) chi = colatitude: tan(chi/2) = e^{-phi}, phi = ln(p0/p)
phi_a = sp.log(p0 / p)
print("  (a) phi = ln(p0/p):  tanh(phi) - xi4 =", sp.simplify(sp.tanh(phi_a).rewrite(sp.exp) - xi4),
      "; sech(phi) - |xi| =", sp.simplify((1 / sp.cosh(phi_a)).rewrite(sp.exp) - xin))
gd = sp.atan(sp.sinh(ph))  # theta = gd(phi)
print("      theta = gd(phi): tan(pi/4 - theta/2) - e^{-phi} =",
      max(abs(sp.N((sp.tan(sp.pi / 4 - gd / 2) - sp.exp(-ph)).subs(ph, v), 30)) for v in [sp.Rational(1, 3), 1, 2, 5]),
      "(at phi = 1/3, 1, 2, 5; 30 digits)")
print("      symbolic: tan(pi/4 - gd(phi)/2) = (1 - sin th)/cos th = sech/(1 + tanh) ->",
      sp.simplify(((1 - sp.tanh(ph)) / (1 / sp.cosh(ph))).rewrite(sp.exp) - sp.exp(-ph)))
# metric: tan(chi/2) = e^{-phi}  ->  chi = 2 atan(e^{-phi}); dchi/dphi = -sin chi
chi_of = 2 * sp.atan(sp.exp(-ph))
tt = sp.exp(-ph); sinchi = 2 * tt / (1 + tt**2)   # sin(2 atan t) = 2t/(1+t^2)
print("      dchi/dphi + sin(chi) =", sp.simplify(sp.diff(chi_of, ph) + sinchi),
      "; sin chi - sech phi =", sp.simplify((sinchi - 1 / sp.cosh(ph)).rewrite(sp.exp)),
      "; check sin(2 atan t) - 2t/(1+t^2) =", sp.simplify(sp.expand_trig(sp.sin(2 * sp.atan(sp.Symbol('t', positive=True)))) - 2 * sp.Symbol('t', positive=True) / (1 + sp.Symbol('t', positive=True)**2)))
print("      so dchi^2 + sin^2chi dOmega^2 = sech^2(phi) (dphi^2 + dOmega^2): S^3 minus two poles is conformal to the cylinder R x S^2")
# (b) the brief's guess
phi_b = sp.asinh(p / p0)
print("  (b) p/p0 = sinh(phi): tan(chi/2) = p/p0 = sinh phi = tan(gd phi) -> chi = 2 theta.  Then xi4 = cos 2theta = 1 - 2u^2:",
      sp.simplify(xi4 - (1 - 2 * sp.tanh(phi_b)**2)))
# s-states: Chebyshev U_{n-1}(u)
u = sp.symbols('u')
for n in range(1, 7):
    f = sp.sin(n * chi) / sp.sin(chi)
    lap = sp.simplify(sp.diff(sp.sin(chi)**2 * sp.diff(f, chi), chi) / sp.sin(chi)**2 + (n**2 - 1) * f)
    cheb = sp.simplify(sp.expand_trig(f) - sp.chebyshevu(n - 1, sp.cos(chi)))
    print("  n=%d: S^3 Laplacian of sin(n chi)/sin chi + (n^2-1) f = %s ; minus U_{n-1}(cos chi) = %s ; U_{n-1}(u) = %s"
          % (n, lap, cheb, sp.expand(sp.chebyshevu(n - 1, u))))
print("  Fock (from memory): the S^3 harmonic of degree n-1 (eigenvalue -(n^2-1), (n^2) states) is the level n; with (a) its s-wave is U_{n-1}(u),")
print("  u = tanh(ln(p0/p)) the modem's sin(theta); p0 = sqrt(-2mE) sets where u = 0 (the equator): p0 = m Z alpha / n, put in.")
print("  momentum p/p0 = e^{-phi}: the level's momentum scale is the modem's phi = 0; p = p0 e^{-phi}")

# ================================================================ PART 4
hdr("PART 4: the net (no new computation; CRY-1569 / run 1933, a_B = 4, L = 192, units of the continuum E_1)")
net = {"1s": (1.5013, 1), "2s": (0.3190, F(1, 4)), "2p": (0.2537, F(1, 4)), "3s": (0.1316, F(1, 9)),
       "3p": (0.1123, F(1, 9)), "3d(Eg)": (0.1120, F(1, 9)), "3d(T2g)": (0.1116, F(1, 9))}
for kname, (v, t) in net.items():
    print("  %-8s net %.4f  hydrogen %s = %.4f  miss %+.1f %%%s" % (kname, v, t, float(t), 100 * (v / float(t) - 1),
          "  (box not converged)" if kname in ("3s", "3p") else ""))
print("  n = 4, 5: not computed. 4f <r> = 18 a_B = 72 links at a_B = 4; run 1933 needed L/2 >~ 2.3 <r> -> L >~ 330,")
print("  i.e. >= 9 million BCC sites and >= 30 Lanczos-resolved states: several GB, far above the 500 MB allowed.")
