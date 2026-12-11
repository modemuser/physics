"""Run 2222: the three Galois swaps of the quantum chain (i, sqrt2, sqrt5) and the observer.

Numbers of K = Q(i, sqrt2, sqrt5) are polynomials in a = sqrt2, b = sqrt5, j = i with rational coefficients, reduced
mod a^2 - 2, b^2 - 5, j^2 + 1 (as in run 2221). A Galois element (si, s2, s5) sends j -> si j, a -> s2 a, b -> s5 b.
Exact sympy; mpmath only to read signs of known non-zero algebraic numbers and for J of E8's Coxeter element.
"""
import itertools, math
import sympy as sp
import mpmath as mp

mp.mp.dps = 40
a, b, j, x = sp.symbols('a b j x')
G = [a**2 - 2, b**2 - 5, j**2 + 1]
fails = []


def check(name, cond):
    if not cond:
        fails.append(name)
    return 'ok' if cond else 'FAIL'


def red(e):
    e = sp.expand(e)
    if e == 0:
        return sp.Integer(0)
    return sp.expand(sp.reduced(e, G, a, b, j)[1])


def gal(e, g):
    si, s2, s5 = g
    return red(sp.sympify(e).subs({j: si * j, a: s2 * a, b: s5 * b}, simultaneous=True))


def mred(m):
    return m.applyfunc(red)


def mgal(m, g):
    return m.applyfunc(lambda e: gal(e, g))


def dag(m):
    return m.T.applyfunc(lambda e: gal(e, (-1, 1, 1)))


def num(e):
    return complex(sp.N(sp.sympify(e).subs({a: sp.sqrt(2), b: sp.sqrt(5), j: sp.I}), 30))


def inv(m):
    return mred(m.inv().applyfunc(lambda e: e)) if False else None


GAL = list(itertools.product([1, -1], repeat=3))
NAME = {(1, 1, 1): 'id', (-1, 1, 1): 'c', (1, -1, 1): 's2', (1, 1, -1): 's5', (-1, -1, 1): 'c.s2',
        (-1, 1, -1): 'c.s5', (1, -1, -1): 's2.s5', (-1, -1, -1): 'c.s2.s5'}

print('=' * 100)
print('A. The field and its Galois group; the eighth turn')
print('=' * 100)
mp_ = sp.minimal_polynomial(sp.I + sp.sqrt(2) + sp.sqrt(5), x)
print('  minimal polynomial of i + sqrt2 + sqrt5 has degree', sp.degree(mp_, x),
      check('A [K:Q] = 8', sp.degree(mp_, x) == 8))
z8 = (1 + j) / a     # zeta8 = (1+i)/sqrt2 ; 1/sqrt2 = a/2
z8 = red((1 + j) * a / 2)
pw = {0: sp.Integer(1)}
for k in range(1, 8):
    pw[k] = red(pw[k - 1] * z8)
print('  zeta8 = (1+i)/sqrt2;  zeta8^4 =', pw[4], check('A zeta8^4 = -1', pw[4] == -1))
table = {}
for g in GAL:
    im = gal(z8, g)
    ks = [k for k in (1, 3, 5, 7) if red(im - pw[k]) == 0]
    zc = num(im)
    table[NAME[g]] = ks[0]
    print(f'  {NAME[g]:8s} (si,s2,s5)={g}: zeta8 -> zeta8^{ks[0]}   cos {zc.real:+.4f}  sin {zc.imag:+.4f}'
          f'   [sign cos = s2 = {g[1]:+d}, sign sin = s2*si = {g[0]*g[1]:+d}]')
print('  zeta8^-1 is', [n for n, k in table.items() if k == 7], '; zeta8^3 is', [n for n, k in table.items() if k == 3],
      '; zeta8^5 is', [n for n, k in table.items() if k == 5])
print('  CRY-2030 tau (zeta8 -> zeta8^3) restricted to Q(zeta8):', check('A tau = c.s2', table['c.s2'] == 3),
      '(flips i: tau(i) = tau(zeta8)^2 = zeta8^6 = -i)')
# commutation and centrality (abelian by construction; checked on generators)
ok = all(red(gal(gal(e, g), h) - gal(gal(e, h), g)) == 0 for g in GAL for h in GAL for e in (a + 2 * b + 3 * j + a * b * j,))
print('  all 8 commute (checked on a generic element):', check('A abelian', ok))
# 2221's s2 vs 2216's tau on a real Born weight
for w in [(2 + a) / 4, sp.Rational(3, 8) + a / 4, (3 + b) / 8]:
    print(f'  Born weight {sp.simplify(w)}: s2 -> {gal(w, (1, -1, 1))}, tau=c.s2 -> {gal(w, (-1, -1, 1))}',
          check('A s2 = tau on real weights', gal(w, (1, -1, 1)) == gal(w, (-1, -1, 1))))
# Q(zeta40) -> K
print('  Q(zeta40): k in (Z/40)^* restricted to K (si = k mod 4, s2 = +1 iff k = +-1 mod 8, s5 = +1 iff k square mod 5):')
res40 = {}
for k in range(1, 40):
    if math.gcd(k, 40) != 1:
        continue
    si = 1 if k % 4 == 1 else -1
    s2 = 1 if k % 8 in (1, 7) else -1
    s5 = 1 if k % 5 in (1, 4) else -1
    res40[k] = (si, s2, s5)
ker = [k for k, g in res40.items() if g == (1, 1, 1)]
print('    kernel of the restriction:', ker, check('A kernel {1,9}', ker == [1, 9]),
      '(k = 9 fixes zeta8 and sends zeta5 -> zeta5^-1: it fixes every matrix over K, only relabels eigenvalues)')

print()
print('=' * 100)
print('B. The chain\'s structures under all 8; c inner by Y, s2 outer; c on states is a mirror')
print('=' * 100)
I2 = sp.eye(2)
H = sp.Matrix([[a / 2, a / 2], [a / 2, -a / 2]])
S = sp.Matrix([[1, 0], [0, j]])
T = sp.Matrix([[1, 0], [0, z8]])
Z = sp.Matrix([[1, 0], [0, -1]])
Y = sp.Matrix([[0, -j], [j, 0]])
phi = (1 + b) / 2
q0, q1, q2, q3 = red(phi / 2), red((b - 1) / 4), sp.Rational(1, 2), sp.Integer(0)   # 1/(2 phi) = (sqrt5-1)/4
Q = sp.Matrix([[q0 + q1 * j, q2 + q3 * j], [-q2 + q3 * j, q0 - q1 * j]])
print('  icosian unit q = phi/2 + i/(2 phi) + j/2 as SU(2): q q^dag = 1:', check('B q unitary', mred(Q * dag(Q)) == I2),
      ' det = 1:', check('B q det', red(Q.det()) == 1))
gens = {'H': H, 'S': S, 'T': T, 'q': Q}
Tp = {k: mred(T**k) for k in range(8)}
Sp_ = {k: mred(S**k) for k in range(4)}


def prop(A, B):
    """A = lambda B for a scalar lambda in K? return lambda or None"""
    for (r, s) in itertools.product(range(2), range(2)):
        if B[r, s] != 0:
            lam = A[r, s] * 1
            # lambda = A/B ; B entries are in K, invert via norm trick: check A - lam*B = 0 for lam from rational guess
            break
    # brute: test lambda among 8th roots of unity (enough for the Clifford+T group)
    for k in range(8):
        if mred(A - pw[k] * B) == sp.zeros(2, 2):
            return k
    return None


for g in GAL:
    nm = NAME[g]
    out = []
    gT = mgal(T, g)
    kT = [m for m in range(8) if prop(gT, Tp[m]) is not None]
    gS = mgal(S, g)
    kS = [m for m in range(4) if prop(gS, Sp_[m]) is not None]
    gH = mgal(H, g)
    kH = prop(gH, H)
    out.append(f'T->T^{kT}')
    out.append(f'S->S^{kS}')
    out.append(f'H->zeta8^{kH} H')
    gq = mgal(Q, g)
    uni = mred(gq * dag(gq)) == I2
    tr = red(gq.trace())
    out.append(f'q: unitary {uni}, tr {tr}')
    okg = bool(kT) and bool(kS) and kH is not None and uni
    print(f'  {nm:8s}: ' + '; '.join(out), check('B structure kept ' + nm, okg))
# c inner by Y
for nm, U in gens.items():
    cu = mgal(U, (-1, 1, 1))
    yuy = mred(Y * U * dag(Y))
    k = prop(cu, yuy)
    print(f'  conj({nm}) = zeta8^{k} * Y {nm} Y^dag', check('B c inner by Y ' + nm, k is not None))
# s2 outer: U with U S = l1 S U, U H = l2 H U, U T = l3 T Z U, all l in 8th roots
u = sp.symbols('u0:4')
U = sp.Matrix([[u[0], u[1]], [u[2], u[3]]])
TZ = mred(T * Z)
sols = 0
for k1, k2, k3 in itertools.product(range(8), repeat=3):
    eqs = list(mred(U * S - pw[k1] * S * U)) + list(mred(U * H - pw[k2] * H * U)) + list(mred(U * T - pw[k3] * TZ * U))
    # linear in u over K: write each equation's coefficient matrix and check rank numerically-exactly
    Mx = sp.Matrix([[sp.diff(e, uu) for uu in u] for e in eqs])
    Mn = Mx.applyfunc(lambda e: sp.nsimplify(sp.sympify(e).subs({a: sp.sqrt(2), b: sp.sqrt(5), j: sp.I})))
    if Mn.rank(simplify=True) < 4:
        sols += 1
print('  s2: number of phase triples admitting a non-zero U with U S U^-1 ~ S, U H U^-1 ~ H, U T U^-1 ~ T Z:', sols,
      check('B s2 outer on Clifford+T', sols == 0))

# Hopf map and c on states
x0, y0, x1, y1 = sp.symbols('x0 y0 x1 y1', real=True)
chi = sp.Matrix([x0 + j * y0, x1 + j * y1])
sx = sp.Matrix([[0, 1], [1, 0]]); sy = Y; sz = Z


def hopf(v):
    return [red((dag(v) * s * v)[0, 0]) for s in (sx, sy, sz)]


h = hopf(chi)
hc = hopf(chi.applyfunc(lambda e: gal(e, (-1, 1, 1))))
hyc = hopf(mred(Y * chi.applyfunc(lambda e: gal(e, (-1, 1, 1)))))
print('  h(chi) =', h)
print('  h(conj chi) = (h1, -h2, h3):', check('B c mirror on states', [red(hc[0] - h[0]), red(hc[1] + h[1]), red(hc[2] - h[2])] == [0, 0, 0]))
print('  h(Y conj chi) = -h(chi) (time reversal Y K: antipodal, improper):',
      check('B YK antipodal', all(red(p + qq) == 0 for p, qq in zip(hyc, h))))
# Bell: global c invariant, one-sided c = one side mirrored
A1, A2, A3, B1, B2, B3 = sp.symbols('A1 A2 A3 B1 B2 B3', real=True)
sing = sp.Matrix([0, 1, -1, 0]) * a / 2
opA = A1 * sx + A2 * sy + A3 * sz
opB = B1 * sx + B2 * sy + B3 * sz
cc = lambda m: m.applyfunc(lambda e: gal(e, (-1, 1, 1)))
E = red((dag(sing) * sp.kronecker_product(opA, opB) * sing)[0, 0])
Eg = red((dag(cc(sing)) * sp.kronecker_product(cc(opA), cc(opB)) * cc(sing))[0, 0])
E1 = red((dag(sing) * sp.kronecker_product(cc(opA), opB) * sing)[0, 0])
print('  singlet E(a,b) =', E, check('B E = -a.b', red(E + A1 * B1 + A2 * B2 + A3 * B3) == 0))
print('  global c (state and both settings conjugated): E =', Eg, check('B global c invisible', red(Eg - E) == 0),
      '; the conjugated setting a.sigma-bar = (Ma).sigma: both sides mirrored, -a.b is O(3)-invariant')
print('  c on one side only: E =', E1, check('B one-sided c = one side mirrored', red(E1 - (-A1 * B1 + A2 * B2 - A3 * B3)) == 0))

print()
print('=' * 100)
print('C. Frequency relative to a turn\'s own quarter turn = a cosine (exact identity); embedding tables')
print('=' * 100)


def companion(p):
    p = sp.Poly(p, x)
    n = p.degree()
    cs = p.all_coeffs()[::-1]
    C = sp.zeros(n, n)
    for i in range(1, n):
        C[i, i - 1] = 1
    for i in range(n):
        C[i, n - 1] = -cs[i]
    return C


for n in (8, 12, 20, 24, 40):
    w = companion(sp.cyclotomic_poly(n, x))
    m = n // 4
    wi = w.inv()
    lhs = -(w**m) * (w - wi) / 2
    rhs = ((w**(m - 1)) + wi**(m - 1)) / 2
    print(f'  n = {n:2d}: w^(n/2) = -1: {w**(n // 2) == -sp.eye(w.shape[0])};  -w^(n/4)(w - w^-1)/2 = '
          f'(w^{m - 1} + w^-{m - 1})/2: ', check(f'C identity n={n}', sp.simplify(lhs - rhs) == sp.zeros(*w.shape)))


def sgn(v):
    v = mp.mpf(v)
    assert abs(v) > mp.mpf(10) ** -30
    return 1 if v > 0 else -1


def fixed_roots(n, H):
    """which of i, sqrt2, sqrt5, sqrt3, sqrt-3, sqrt6 lie in Q(zeta_n) and are fixed by all k in H"""
    out = {}
    def chk(name, cond_in, f):
        if cond_in:
            out[name] = all(f(k) for k in H)
    chk('i', n % 4 == 0, lambda k: k % 4 == 1)
    chk('sqrt2', n % 8 == 0, lambda k: k % 8 in (1, 7))
    chk('sqrt5', n % 5 == 0, lambda k: k % 5 in (1, 4))
    chk('sqrt3', n % 12 == 0, lambda k: k % 12 in (1, 11))
    chk('sqrt-3', n % 3 == 0, lambda k: k % 3 == 1)
    chk('sqrt6', n % 24 == 0, lambda k: (k % 8 in (1, 7)) == (k % 12 in (1, 11)))
    return out


posf = {}
for n in (8, 12, 20, 24, 40):
    m = n // 4
    Hn = [k for k in range(1, n) if math.gcd(k, n) == 1 and sgn(mp.sin(2 * mp.pi * k / n) * mp.sin(2 * mp.pi * k * m / n)) > 0]
    alt = [k for k in range(1, n) if math.gcd(k, n) == 1 and sgn(mp.cos(2 * mp.pi * k * (m - 1) / n)) > 0]
    posf[n] = Hn
    print(f'  n = {n:2d}: embeddings zeta_n -> e^(2 pi i k/n) with positive frequency rel. w^(n/4): k in {Hn}'
          f'  (= cos of w^{m - 1} > 0: {check(f"C table n={n}", Hn == alt)}); fixed: {fixed_roots(n, Hn)}')
J40 = [k for k in range(1, 40) if math.gcd(k, 40) == 1 and k % 8 in posf[8] and k % 20 in posf[20]]
print('  jointly n = 8 and n = 20 in (Z/40)^*:', J40, '; restricted to K:', sorted({NAME[res40[k]] for k in J40}),
      check('C joint leaves {id, c}', sorted({NAME[res40[k]] for k in J40}) == ['c', 'id']))

# joint tables with an order-24 turn: does the rule reach sqrt3?
J120 = [k for k in range(1, 120) if math.gcd(k, 120) == 1 and k % 8 in posf[8] and k % 20 in posf[20] and k % 24 in posf[24]]
def sig(k):
    return ('i' if k % 4 == 1 else '-i', 'sqrt2' if k % 8 in (1, 7) else '-sqrt2', 'sqrt3' if k % 12 in (1, 11) else '-sqrt3',
            'sqrt5' if k % 5 in (1, 4) else '-sqrt5')
print('  jointly n = 8, 20, 24 in (Z/120)^*:', J120, '-> on Q(i, sqrt2, sqrt3, sqrt5):', sorted(set(sig(k) for k in J120)))
print('    ', check('C joint 8,20,24 leaves {id, c} on Q(i,sqrt2,sqrt3,sqrt5)', sorted(set(sig(k) for k in J120)) == [('-i', 'sqrt2', 'sqrt3', 'sqrt5'), ('i', 'sqrt2', 'sqrt3', 'sqrt5')]))
J8_12 = [k for k in range(1, 24) if math.gcd(k, 24) == 1 and k % 8 in posf[8] and k % 12 in posf[12]]
print('  jointly n = 8 and 12 only (no order-24 turn):', J8_12, '->', sorted(set(sig(k)[:3] for k in J8_12)))
# relative to a fixed rational i only (P6): the eighth turn R45 = cos + J0 sin; Galois on cos, sin; J -> si J
print('  relative to a fixed i (not the turn\'s square): eighth turn has sign(sin) = s2*si; positive for',
      [NAME[g] for g in GAL if g[2] == 1 and g[0] * g[1] == 1],
      check('C fixed i leaves tau', [NAME[g] for g in GAL if g[2] == 1 and g[0] * g[1] == 1] == ['id', 'c.s2']))
# rational eighth turn R (signed 4-cycle): -R^2 (R - R^T)/2 = (R + R^T)/2 = C, C^2 = 1/2
R = companion(x**4 + 1)
print('  R = companion(x^4+1) is a signed permutation, R R^T = 1:', check('C R orthogonal', R * R.T == sp.eye(4)))
Cm = (R + R.T) / 2
print('  -R^2 (R - R^T)/2 = (R + R^T)/2 =: C:', check('C R identity', -R**2 * (R - R.T) / 2 == Cm),
      ' C^2 = 1/2:', check('C C^2', Cm**2 == sp.eye(4) / 2), ' (C = +-sqrt2/2 on the two planes: the observer\'s plane is C > 0)')
# which odd powers of R are conjugate to R inside the signed permutations B4 (the lattice Z^4's symmetries)
B4 = []
for perm in itertools.permutations(range(4)):
    for sg in itertools.product([1, -1], repeat=4):
        P = sp.zeros(4, 4)
        for i, pi_ in enumerate(perm):
            P[pi_, i] = sg[i]
        B4.append(P)
conjk = {k: any(P * R * P.T == R**k for P in B4) for k in (3, 5, 7)}
print('  R^k conjugate to R in B4 (= Aut Z^4):', conjk, '(inner realisations of zeta8 -> zeta8^k on the rational turn)')
# icosian combined turn w = L_{q^2} R_i on H = R^4 over Q(sqrt5): w^5 = R_i, w^10 = -1, and the identity gives Re(q^8)
def Lmat(p):
    p0, p1, p2, p3 = p
    return sp.Matrix([[p0, -p1, -p2, -p3], [p1, p0, -p3, p2], [p2, p3, p0, -p1], [p3, -p2, p1, p0]])


def Rmat(p):
    p0, p1, p2, p3 = p
    return sp.Matrix([[p0, -p1, -p2, -p3], [p1, p0, p3, -p2], [p2, -p3, p0, p1], [p3, p2, -p1, p0]])


Lq = Lmat((q0, q1, q2, q3))
Ri = Rmat((0, 1, 0, 0))
print('  L_q R_i = R_i L_q:', check('C L R commute', mred(Lq * Ri - Ri * Lq) == sp.zeros(4, 4)))
Lq2 = mred(Lq * Lq)
w = mred(Lq2 * Ri)
w5 = sp.eye(4)
for _ in range(5):
    w5 = mred(w5 * w)
print('  w = L_{q^2} R_i: w^5 = R_i:', check('C w^5', w5 == Ri), ' w^10 = -1:', check('C w^10', mred(w5 * w5) == -sp.eye(4)))
w4 = sp.eye(4)
for _ in range(4):
    w4 = mred(w4 * w)
w4i = w4.T             # orthogonal
cosop = mred((w4 + w4i) / 2)
print('  (w^4 + w^-4)/2 =', cosop[0, 0], '* 1 (= Re q^8 = cos 288 = cos 72):', check('C icosian cos72', cosop == red((b - 1) / 4) * sp.eye(4)))
print('  under s5 it becomes', gal(cosop[0, 0], (1, 1, -1)), '= cos 144 < 0: the twisted turn runs backward rel. its quarter turn')

print()
print('=' * 100)
print('D. (b) and (c): the tick of E8 - order of the reflections, the bipartite involution, the tick\'s i')
print('=' * 100)
edges = [(1, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (2, 4)]   # Bourbaki
Cart = sp.eye(8) * 2
for (p, r) in edges:
    Cart[p - 1, r - 1] = Cart[r - 1, p - 1] = -1


def refl(i):
    s = sp.eye(8)
    for k in range(8):
        s[i, k] -= Cart[i, k]   # s_i(alpha_k) = alpha_k - A_{ik} alpha_i (columns = images)
    return s


s = [refl(i) for i in range(8)]
print('  reflections are involutions preserving the Cartan form:', check('D refl', all(si * si == sp.eye(8) and si.T * Cart * si == Cart for si in s)))
even = [i for i in range(8) if i + 1 in (1, 4, 6, 8)]   # bipartite colouring: {1,4,6,8} and {2,3,5,7}
odd = [i for i in range(8) if i not in even]
Pe = sp.eye(8); Po = sp.eye(8)
for i in even: Pe = Pe * s[i]
for i in odd: Po = Po * s[i]
cb = Pe * Po
cbi = cb.inv()
print('  bipartite Coxeter element c = P_even P_odd; order 30:', check('D order 30', cb**30 == sp.eye(8) and cb**15 == -sp.eye(8)))
print('  P_odd c P_odd = c^-1 (the inverse tick is inner):', check('D inner inverse', Po * cb * Po == cbi), ' det P_odd =', Po.det())
# three thirds: {1,4,6,8}, {3,5,7}, {2}, each a product of commuting reflections
parts = [[0, 3, 5, 7], [2, 4, 6], [1]]
P = []
for pt in parts:
    M = sp.eye(8)
    for i in pt: M = M * s[i]
    P.append(M)
W3 = P[2] * P[1] * P[0]
Wr = P[0] * P[1] * P[2]
print('  thirds P1 = s1s4s6s8, P2 = s3s5s7, P3 = s2 (each an involution):', check('D thirds involutions', all(Pk * Pk == sp.eye(8) for Pk in P)))
print('  W = P3 P2 P1 has order 30:', check('D W order', W3**30 == sp.eye(8) and all(W3**d != sp.eye(8) for d in (2, 3, 5, 6, 10, 15))))
print('  reversed order P1 P2 P3 = W^-1 exactly:', check('D reversed = inverse', Wr * W3 == sp.eye(8)))
print('  cyclic rotations conjugate (P1 P3 P2 = P1 W P1):', check('D cyclic', P[0] * P[2] * P[1] == P[0] * W3 * P[0]))

# do turns of orders 8, 12, 20, 24 with w^(n/2) = -1 exist in W(E8)? random words in the simple reflections
import numpy as np, random
random.seed(2222)
sN = [np.array(si.tolist(), dtype=np.int64) for si in s]
I8 = np.eye(8, dtype=np.int64)
target = {8: sp.cyclotomic_poly(8, x)**2, 12: sp.cyclotomic_poly(12, x)**2, 20: sp.cyclotomic_poly(20, x), 24: sp.cyclotomic_poly(24, x)}
found = {}
for trial in range(200000):
    wN = I8.copy()
    for _ in range(random.randint(8, 40)):
        wN = wN @ sN[random.randrange(8)]
    for n, tp in target.items():
        if n in found:
            continue
        if np.array_equal(np.linalg.matrix_power(wN, n // 2), -I8):
            cp = sp.Matrix(wN.tolist()).charpoly(x).as_expr()
            if sp.expand(cp - sp.expand(tp)) == 0:
                found[n] = sp.Matrix(wN.tolist())
    if len(found) == 4:
        break
print('  W(E8) elements found by random words (char poly Phi8^2, Phi12^2, Phi20, Phi24):', sorted(found), 'after', trial + 1, 'words')
# order 8: random words missed it; construct it in E8's coordinate model: two signed 4-cycles, one sign change each
from fractions import Fraction as Fr
roots = set()
for i_ in range(8):
    for k_ in range(i_ + 1, 8):
        for si_ in (1, -1):
            for sk_ in (1, -1):
                v = [0] * 8; v[i_] = si_; v[k_] = sk_; roots.add(tuple(Fr(t) for t in v))
for sg in itertools.product([1, -1], repeat=8):
    if sg.count(-1) % 2 == 0:
        roots.add(tuple(Fr(t, 2) for t in sg))
R8 = sp.diag(companion(x**4 + 1), companion(x**4 + 1))
img = {tuple(Fr(int(sp.Rational(e).p), int(sp.Rational(e).q)) for e in (R8 * sp.Matrix(r)).applyfunc(lambda t: t)) for r in roots}
ok8 = len(roots) == 240 and img == roots and R8.charpoly(x).as_expr() == sp.expand(sp.cyclotomic_poly(8, x)**2)
print('  order 8: w = diag(R, R) (R = signed 4-cycle) in coordinates maps the 240 roots onto themselves, char poly Phi8^2:',
      check('D E8 has a turn of order 8', ok8))
GE = sp.eye(8)   # the coordinate model has the standard form
m8 = 2
print(f'    n = 8: J = w^2 rational, J^2 = -1, keeps the form: {(R8**2)**2 == -sp.eye(8) and R8.T * R8 == sp.eye(8)}; '
      f'identity: {check("D E8 identity n=8", -(R8**2) * (R8 - R8.T) / 2 == (R8 + R8.T) / 2)}')
print('  ', check('D E8 has turns 12,20,24 by words', sorted(found) == [12, 20, 24] or sorted(found) == [8, 12, 20, 24]))
for n, wE in sorted(found.items()):
    m = n // 4
    wEi = wE.inv()
    ok_id = -(wE**m) * (wE - wEi) / 2 == (wE**(m - 1) + wEi**(m - 1)) / 2
    ok_J = (wE**m)**2 == -sp.eye(8) and wE.T * Cart * wE == Cart
    print(f'    n = {n}: J = w^{m} rational, J^2 = -1, w keeps the E8 form: {ok_J}; identity -J(w - w^-1)/2 = cos(w^{m - 1}): {ok_id}',
          check(f'D E8 identity n={n}', ok_id and ok_J))
# no turn of E8 carries both an eighth turn and a fifth turn: the only degree-8 char polys would be Phi8 Phi5, Phi8 Phi10
r5 = sp.resultant(sp.cyclotomic_poly(8, x), sp.cyclotomic_poly(5, x), x)
r10 = sp.resultant(sp.cyclotomic_poly(8, x), sp.cyclotomic_poly(10, x), x)
print(f'  res(Phi8, Phi5) = {r5}, res(Phi8, Phi10) = {r10}: glue trivial, each eigen-lattice would be even unimodular of rank 4 '
      f'(none exists): no element of W(E8) has eigenvalues of orders 8 and 5 or 10 together (by hand on these resultants)',
      check('D resultants 1', abs(r5) == 1 and abs(r10) == 1))
# J(c) numerically: c orthogonal for the Cartan form; A = (c - c*)/2, c* = G^-1 c^T G
Gm = mp.matrix([[int(Cart[r, cc_]) for cc_ in range(8)] for r in range(8)])
L = mp.cholesky(Gm)       # G = L L^T; in orthonormal coords: c_o = L^T c L^-T
cm = mp.matrix([[int(cb[r, cc_]) for cc_ in range(8)] for r in range(8)])
co = L.T * cm * mp.inverse(L.T)


def Jof(V):
    A = (V - V.T) / 2
    Ev, Q_ = mp.eigsy(-(A * A))
    D = mp.diag([1 / mp.sqrt(e) for e in Ev])
    return A * Q_ * D * Q_.T


Jc = Jof(co)
Jci = Jof(mp.inverse(co))
Pom = mp.matrix([[int(Po[r, cc_]) for cc_ in range(8)] for r in range(8)])
Poo = L.T * Pom * mp.inverse(L.T)
nrm = lambda M: max(abs(M[r, cc_]) for r in range(M.rows) for cc_ in range(M.cols))
print(f'  J(c): |J^2 + 1| = {mp.nstr(nrm(Jc * Jc + mp.eye(8)), 3)}, |[J, c]| = {mp.nstr(nrm(Jc * co - co * Jc), 3)}, '
      f'|J(c^-1) + J(c)| = {mp.nstr(nrm(Jci + Jc), 3)}, |P_odd J P_odd + J| = {mp.nstr(nrm(Poo * Jc * Poo + Jc), 3)}',
      check('D J flips', nrm(Jci + Jc) < 1e-30 and nrm(Poo * Jc * Poo + Jc) < 1e-30))
# frequencies: -J A on each plane = |sin| > 0
Ac = (co - co.T) / 2
ev = mp.eigsy(-(Jc * Ac) / 2 - (Ac.T * Jc.T) / 2)[0]
print('  -J A eigenvalues (= sin of the four angles 12, 84, 132, 156 deg, each twice):', [mp.nstr(e, 6) for e in ev])
# no rational i commutes with c: Phi30 over Q(i)
f30 = sp.factor_list(sp.cyclotomic_poly(30, x), extension=sp.I)
print('  Phi30 over Q(i):', f30, check('D Phi30 irreducible over Q(i)', len(f30[1]) == 1))
# Galois action on the 16 complex structures commuting with c: sigma_k(J_eps) = J_eps' with eps'_m = eps_{k^-1 m} chi(k)
ms = [1, 7, 11, 13, 17, 19, 23, 29]
eps = {m: (1 if m < 15 else -1) for m in ms}
rows = []
unif = []
for k in range(1, 60):
    if math.gcd(k, 60) != 1:
        continue
    kinv = pow(k, -1, 30)
    chi = 1 if k % 4 == 1 else -1
    pat = tuple(eps[(kinv * m) % 30] * chi * eps[m] for m in (1, 7, 11, 13))
    rows.append((k, pat))
    if len(set(pat)) == 1:
        unif.append((k, pat[0]))
print('  sigma_k(J_c) relative to J_c on the planes m = 1, 7, 11, 13 (k in (Z/60)^*):')
for k, pat in rows:
    print(f'    k = {k:2d} (mod 30: {k % 30:2d}; sqrt5 {"fixed" if k % 5 in (1, 4) else "flipped"}; i {"fixed" if k % 4 == 1 else "flipped"}): {pat}')
print('  uniform (J_c -> +-J_c):', unif, check('D uniform only k = +-1 mod 30', sorted({k % 30 for k, _ in unif}) == [1, 29]))
# synchronised pair of eighth turns
R45 = sp.Matrix([[a / 2, -a / 2], [a / 2, a / 2]])
J0 = sp.Matrix([[0, -1], [1, 0]])
V = mred(sp.kronecker_product(R45, R45))
print('  V = R45 x R45 is rational (sqrt2 cancels):', check('D V rational', all(e.free_symbols == set() for e in V)))
AV = (V - V.T) / 2
JA = sp.kronecker_product(J0, sp.eye(2)); JB = sp.kronecker_product(sp.eye(2), J0)
Pm = -AV * AV          # projector onto the moving sector (sin 90 = 1)
print('  -A(V)^2 is a projector of rank 2 (moving sector, angle 90; frozen sector angle 0):',
      check('D projector', Pm * Pm == Pm and Pm.rank() == 2))
print('  J(V) = A(V) = (J x 1) P = (1 x J) P on the moving sector:', check('D one i on moving', AV == JA * Pm and AV == JB * Pm))
Pf = sp.eye(4) - Pm
print('  on the frozen sector J x 1 = -(1 x J), and V = 1 there:', check('D frozen opposite', JA * Pf == -JB * Pf and V * Pf == Pf))

print()
print('FAILURES:', fails if fails else 'none')
