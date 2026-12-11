"""Run 2221: does the modem fix the real place of Q(sqrt2, sqrt5)?  (Born's continuum premise, CRY-2030)

Numbers of the machine are written as polynomials in symbols a = sqrt2, b = sqrt5, j = i with rational
coefficients, reduced mod a^2 - 2, b^2 - 5, j^2 + 1.  A twist (s2, s5) sends a -> s2 a, b -> s5 b, j -> j.
Complex conjugation sends j -> -j and commutes with every twist.  Exact sympy throughout; floats only to name angles.
"""
import itertools, math
import sympy as sp

a, b, j = sp.symbols('a b j')
x0, y0, x1, y1 = sp.symbols('x0 y0 x1 y1', real=True)
G = [a**2 - 2, b**2 - 5, j**2 + 1]
TW = {(1, 1): 'id', (-1, 1): 's2', (1, -1): 's5', (-1, -1): 's25'}
NUM = {a: sp.sqrt(2), b: sp.sqrt(5), j: sp.I}
fails = []


def red(e):
    e = sp.expand(e)
    if e == 0:
        return sp.Integer(0)
    return sp.expand(sp.reduced(e, G, a, b, j)[1])


def twist(e, s2, s5):
    return red(sp.sympify(e).subs({a: s2 * a, b: s5 * b}, simultaneous=True))


def conj(e):
    return red(sp.sympify(e).subs(j, -j))


def num(e):
    return complex(sp.N(sp.sympify(e).subs(NUM), 30))


def M(rows):
    return sp.Matrix(rows)


def mred(m):
    return m.applyfunc(red)


def mtw(m, s2, s5):
    return m.applyfunc(lambda e: twist(e, s2, s5))


def dag(m):
    return m.T.applyfunc(conj)


def check(name, cond):
    if not cond:
        fails.append(name)
    return 'ok' if cond else 'FAIL'


print('=' * 100)
print('A. The four real places of K+ = Q(sqrt2, sqrt5) and the cosines they give')
print('=' * 100)
phi = (1 + b) / 2
c8 = a / 2                 # cos(pi/4)
c5 = (b - 1) / 4           # cos(2 pi/5)
c10 = phi / 2              # cos(pi/5)
tet = sp.Rational(-1, 3)   # tetrahedral cosine
matches = []
for (s2, s5), nm in TW.items():
    v8, v5, v10, vt = (num(twist(e, s2, s5)).real for e in (c8, c5, c10, tet))
    ang = lambda c: math.degrees(math.acos(c))
    ok8 = abs(v8 - math.cos(math.pi / 4)) < 1e-12
    ok5 = abs(v5 - math.cos(2 * math.pi / 5)) < 1e-12
    if ok8 and ok5:
        matches.append(nm)
    print(f'  {nm:4s} (s2,s5)=({s2:+d},{s5:+d}): cos(pi/4)->{v8:+.6f} ({ang(v8):6.1f} deg), '
          f'cos(2pi/5)->{v5:+.6f} ({ang(v5):6.1f} deg), phi/2->{v10:+.6f} ({ang(v10):6.1f} deg), '
          f'tetrahedral {vt:+.6f} ({ang(vt):6.2f} deg)')
print('  places giving the observer\'s real cos(pi/4) and cos(2pi/5):', matches,
      check('A unique place', matches == ['id']))
print('  sign of sqrt2 is read off cos(pi/4) alone, sign of sqrt5 off cos(2pi/5) alone: two independent bits;')
print('  the tetrahedral angle arccos(-1/3) is rational: the same at every place (fixes nothing).')

print()
print('=' * 100)
print('B. Algebraic structure under the twists (equations with rational coefficients)')
print('=' * 100)
z8 = red((1 + j) * a / 2)
print('  zeta8 = (1 + i) sqrt2/2 ; zeta8^2 =', red(z8**2), ' zeta8^8 =', red(z8**8))
H = mred(M([[a / 2, a / 2], [a / 2, -a / 2]]))
T = M([[1, 0], [0, z8]])
S = M([[1, 0], [0, j]])
Zh = M([[1, 0], [0, -1]])
# icosian unit q = phi/2 + (1/(2 phi)) i + (1/2) j  (norm 1), as SU(2)
q0, q1, q2, q3 = phi / 2, (b - 1) / 4, sp.Rational(1, 2), 0
Q = mred(M([[q0 + q1 * j, q2 + q3 * j], [-q2 + q3 * j, q0 - q1 * j]]))
gates = {'H': H, 'T': T, 'S': S, 'q(icosian 5-fold)': Q}
for nm_, U in gates.items():
    print(f'  {nm_}: U U^+ = 1:', check(nm_ + ' unitary', mred(U * dag(U)) == sp.eye(2)), ' det =', red(U.det()))

pauli = [M([[0, 1], [1, 0]]), M([[0, -j], [j, 0]]), M([[1, 0], [0, -1]])]


def R_of(U):
    return sp.Matrix(3, 3, lambda k, l: red(sp.Rational(1, 2) * (pauli[k] * U * pauli[l] * dag(U)).trace()))


chi = M([x0 + j * y0, x1 + j * y1])


def hopf(c):
    c0, c1 = c[0], c[1]
    w = red(conj(c0) * c1)
    re = red((w + conj(w)) / 2)
    im = red((w - conj(w)) / (2 * j))
    return M([2 * re, 2 * im, red(c0 * conj(c0) - c1 * conj(c1))])


print()
print('  Hopf square h(chi) = (2 Re chi0* chi1, 2 Im chi0* chi1, |chi0|^2 - |chi1|^2); R(U)_kl = tr(s_k U s_l U^+)/2')
h0 = hopf(chi)
rows = []
for nm_, U in gates.items():
    R = R_of(U)
    for (s2, s5), tn in TW.items():
        Ut = mtw(U, s2, s5)
        Rt = R_of(Ut)
        same = mred(Rt - mtw(R, s2, s5)) == sp.zeros(3, 3)
        orth = mred(Rt * Rt.T) == sp.eye(3)
        det1 = red(Rt.det()) == 1
        unit = mred(Ut * dag(Ut)) == sp.eye(2)
        equiv = mred(hopf(mred(Ut * chi)) - mred(Rt * h0)) == sp.zeros(3, 1)
        tr = red(Rt.trace())
        cosang = (num(tr).real - 1) / 2
        ang = math.degrees(math.acos(max(-1, min(1, cosang))))
        for k_, v_ in (('unitary', unit), ('R(tU)=s(R(U))', same), ('orthogonal', orth), ('det+1', det1),
                       ('h(Uchi)=R h(chi)', equiv)):
            check(f'B {nm_} {tn} {k_}', v_)
        rows.append((nm_, tn, unit, same, orth, det1, equiv, tr, ang))
        print(f'    {nm_:18s} {tn:4s} unitary {unit!s:5s} R(tU)=s(R(U)) {same!s:5s} orthogonal {orth!s:5s} '
              f'det+1 {det1!s:5s} equivariant {equiv!s:5s} tr R = {str(tr):12s} turn {ang:6.1f} deg')

print()
print('  The twisted eighth turn inside the machine\'s group:')
Tt = mtw(T, -1, 1)
print('    s2(T) == T^5:', check('T5', mred(Tt - mred(T**5)) == sp.zeros(2, 2)),
      ';  T^5 == T Z (Z = S^2 the half turn):', check('T5=TZ', mred(T**5 - T * Zh) == sp.zeros(2, 2)),
      ';  S^2 == Z:', mred(S * S) == Zh)
print('    s2(H) == -H:', check('H->-H', mred(mtw(H, -1, 1) + H) == sp.zeros(2, 2)), ' (-1 = zeta8^4, the whole turn)')
Jm = M([[0, -1], [1, 0]])
Tsc = (sp.eye(2) + Jm) * a / 2
print('    scalar eighth turn (1 + J)/sqrt2 (CRY-681): s2 gives -(1+J)/sqrt2:',
      check('Tsc', mred(mtw(Tsc, -1, 1) + Tsc) == sp.zeros(2, 2)))
print('    So s2 maps {Clifford, T} onto itself (T -> T Z, H -> zeta8^4 H): the generated group is invariant;')
print('    no similarity realises it: tr T = 1 + zeta8 -> 1 + zeta8^5, |tr|^2 = 2 + sqrt2 -> 2 - sqrt2:',
      red((1 + z8) * conj(1 + z8)), '->', twist(red((1 + z8) * conj(1 + z8)), -1, 1))

print()
print('  Bloch table chi chi^+ = (|chi|^2 + h.sigma)/2 (rational identity, so twist-invariant):',
      check('Bloch', mred(chi * dag(chi) - (sp.eye(2) * red(chi[0] * conj(chi[0]) + chi[1] * conj(chi[1]))
                                        + sum((h0[k] * pauli[k] for k in range(3)), sp.zeros(2, 2))) / 2)
            == sp.zeros(2, 2)))

print()
print('  Forms of the machine:')


def cartan_E(n):
    # T_{2,3,n-3}: chain 0-1-...-(n-2), node n-1 attached to node 2 (E_n, Bourbaki-like)
    C = sp.zeros(n, n)
    for i in range(n):
        C[i, i] = 2
    for i in range(n - 2):
        C[i, i + 1] = C[i + 1, i] = -1
    C[2, n - 1] = C[n - 1, 2] = -1
    return C


def signature(C):
    import mpmath as _mp
    _mp.mp.dps = 40
    ev = [float(_mp.re(v)) for v in _mp.eig(_mp.matrix([[int(C[i, k]) for k in range(C.shape[0])]
                                                         for i in range(C.shape[0])]))[0]]
    return (sum(1 for v in ev if v > 1e-12), sum(1 for v in ev if v < -1e-12), sum(1 for v in ev if abs(v) <= 1e-12))


for n in (8, 9, 10, 12):
    C = cartan_E(n)
    print(f'    E{n} Cartan: rational entries (fixed by every twist); det = {C.det()}; signature (+,-,0) = '
          f'{signature(C)}')
for wname, w in (('(6 - 2 phi)/5 (O_0)', (6 - 2 * phi) / 5), ('(4 + 2 phi)/5 (O_1)', (4 + 2 * phi) / 5)):
    vals = [num(twist(red(w), 1, s5)).real for s5 in (1, -1)]
    print(f'    icosian trace-form weight {wname}: conjugates {vals[0]:.6f}, {vals[1]:.6f}; totally positive:',
          check('weight ' + wname, all(v > 0 for v in vals)))
print('    quaternion norm over Q(phi): x0^2 + x1^2 + x2^2 + x3^2, coefficients 1: definite at both places.')
print('    Hilbert form sum |psi_k|^2: rational coefficients; sigma(|z|^2) = |tau z|^2 >= 0 (CRY-2030 C).')

print()
print('  Lorentz boost with cosh = sqrt2, sinh = 1 (the Mercator chart at the CHSH point):')
eta = M([[1, 0], [0, -1]])
L = M([[a, 1], [1, a]])
for (s2, s5), tn in TW.items():
    Lt = mtw(L, s2, s5)
    keeps = mred(Lt.T * eta * Lt) == eta
    check('L form ' + tn, keeps)
    print(f'    {tn:4s} L^T eta L = eta: {keeps!s:5s} det {red(Lt.det())}  L00 = {str(Lt[0, 0]):3s} '
          f'orthochronous (L00 >= 1): {num(Lt[0, 0]).real >= 1}')

print()
print('  CHSH with E(a, b) = -a.b (CRY-2037):')


def chsh(A, A2, B, B2):
    E = lambda u, v: red(-(u.T * v)[0])
    return red(E(A, B) + E(A, B2) + E(A2, B) - E(A2, B2))


zv, xv = M([0, 0, 1]), M([1, 0, 0])
r = a / 2
tsir = (zv, xv, mred(-(zv + xv) * r), mred(-(zv - xv) * r))
gen = (zv, xv, -zv, M([r, 0, -r]))
for label, setting in (('machine CHSH point', tsir), ('a reached generic point', gen)):
    Sv = chsh(*setting)
    for (s2, s5), tn in TW.items():
        st = [mtw(v, s2, s5) for v in setting]
        units = all(red((v.T * v)[0]) == 1 for v in st)
        St = chsh(*st)
        check(f'CHSH {label} {tn} equivariant', red(St - twist(Sv, s2, s5)) == 0 and units)
        print(f'    {label:24s} {tn:4s} S = {str(St):12s} = {num(St).real:+.6f}  S^2 = {red(St**2)}  '
              f'|S| > 2: {abs(num(St).real) > 2}  settings unit: {units}')

print()
print('=' * 100)
print('C. Order: which machine elements change sign under a twist')
print('=' * 100)
u = a / 2
alpha, omega = (1 - u) / 2, (1 + u) / 2
print('  Hinge at the CHSH point: u = omega - alpha = sqrt2/2; alpha omega =', red(alpha * omega),
      '; e^{2 phi} = omega/alpha =', red((2 + a)**2 / 2), '; (1 + sqrt2)^2 =', red((1 + a)**2))
items = {
    'Born weight omega = (2 + sqrt2)/4': red(omega),
    'Born weight (3 + sqrt5)/8': red((3 + b) / 8),
    'alpha omega (Hinge)': red(alpha * omega),
    'e^{2 phi} = omega/alpha': red((1 + a)**2),
    'icosian weight (6 - 2 phi)/5': red((6 - 2 * phi) / 5),
    'cos theta = 2 sqrt(alpha omega) as sqrt2/2': red(a / 2),
    'e^phi = 1 + sqrt2': red(1 + a),
    'cosh phi = sqrt2': a,
    'tr R(T) - 1 = sqrt2 (eighth turn)': a,
    'cos(2 pi/5) = (sqrt5 - 1)/4': red(c5),
    'Re q = phi/2 (icosian five-fold)': red(c10),
    'u2 - u1 with u1 = 1/2, u2 = sqrt2/2 (tanh order)': red(a / 2 - sp.Rational(1, 2)),
    '(3/8 + sqrt2/4) - 1/2 (Born order, CRY-2030)': red(sp.Rational(3, 8) + a / 4 - sp.Rational(1, 2)),
}
print(f'    {"element":52s} ' + ' '.join(f'{tn:>8s}' for tn in TW.values()) + '   kind')
for nm_, e in items.items():
    vals = [num(twist(e, s2, s5)).real for (s2, s5) in TW]
    tp = all(v > 0 for v in vals)
    print(f'    {nm_:52s} ' + ' '.join(f'{v:+8.4f}' for v in vals) +
          ('   totally positive (a norm/square or rational)' if tp else '   sign depends on the place'))
print('  The totally positive ones are exactly those the machine produces as norms |z|^2 or ratios of norms;')
print('  the place-dependent ones are cosines, square roots taken positive, and differences (orders).')

print()
print('=' * 100)
print('D. Salem turns of E10, E11, E12, E13: does their Lorentzian place reach sqrt2 or sqrt5?')
print('=' * 100)
X = sp.symbols('X')


def coxeter_charpoly(n):
    C = cartan_E(n)
    refl = []
    for i in range(n):
        s = sp.eye(n)
        for k in range(n):
            s[i, k] -= C[k, i]   # s_i(e_k) = e_k - C[i,k]... in root coordinates: alpha_k -> alpha_k - <alpha_k, alpha_i^v> alpha_i
        refl.append(s)
    c = sp.eye(n)
    for s in refl:
        c = c * s
    return sp.factor_list(c.charpoly(X).as_expr()), c


for n in (8, 10, 11, 12, 13):
    (cont, facs), c = coxeter_charpoly(n)
    formula = sp.factor_list(sp.cancel((X**(n - 2) * (X**3 - X - 1) + X**3 + X**2 - 1) / (X - 1)))
    same_as_formula = sp.expand(sp.prod([f**e for f, e in facs]) * cont -
                                sp.prod([f**e for f, e in formula[1]]) * formula[0]) == 0
    print(f'  E{n}: charpoly of the Coxeter turn = formula (x^(n-2)(x^3-x-1)+x^3+x^2-1)/(x-1): {same_as_formula}')
    for f, e in facs:
        deg = int(sp.degree(f, X))
        roots = [complex(r_) for r_ in sp.Poly(f, X).nroots(n=30)]
        big = max(abs(r_) for r_ in roots)
        kind = 'Salem' if big > 1 + 1e-12 else 'cyclotomic'
        line = f'      factor {str(f):60s} ^{e}  degree {deg:2d}  {kind}'
        if kind == 'Salem':
            line += f'  lambda = {big:.8f}'
            sub = {}
            for d in (2, 5, 10, 3, -1, -3, -5, -2):
                fl = sp.factor_list(f, X, extension=sp.sqrt(d))[1]
                sub[d] = len(fl) > 1
            line += '\n        splits over Q(sqrt d) (so sqrt d in Q(lambda)) for d = ' + \
                    ', '.join(f'{d}: {v}' for d, v in sub.items())
            if sub[2] or sub[5] or sub[10]:
                fails.append(f'E{n} Salem field meets K+')
            # discriminant of the Salem factor, squarefree part
            disc = sp.discriminant(f, X)
            line += f'\n        discriminant {disc} = {sp.factorint(disc)}'
        print(line)

print()
print('  The Lorentzian place, intrinsically: E12 form restricted to each real Coxeter-invariant plane')
C12 = cartan_E(12)
(_, facs12), c12 = coxeter_charpoly(12)
cN = sp.Matrix(c12).evalf(40)
evals = sp.Matrix(c12).evalf(40).eigenvects() if False else None
import mpmath as mp
mp.mp.dps = 40
cm = mp.matrix([[mp.mpf(int(c12[i, k])) for k in range(12)] for i in range(12)])
Cm = mp.matrix([[mp.mpf(int(C12[i, k])) for k in range(12)] for i in range(12)])
E, V = mp.eig(cm)
done = set()
for idx, lam in enumerate(E):
    key = (round(float(abs(lam)), 8), round(abs(float(mp.im(lam))), 8))
    if key in done:
        continue
    done.add(key)
    v = V[:, idx]
    if abs(mp.im(lam)) > mp.mpf(10)**-20:
        P = [[mp.re(v[i]) for i in range(12)], [mp.im(v[i]) for i in range(12)]]
    else:
        # real eigenvalue: pair with 1/lambda's eigenvector
        mate = min(range(12), key=lambda k: abs(E[k] - 1 / lam) if k != idx else mp.inf)
        P = [[mp.re(v[i]) for i in range(12)], [mp.re(V[i, mate]) for i in range(12)]]
    g = [[sum(P[r1][i] * Cm[i, k] * P[r2][k] for i in range(12) for k in range(12)) for r2 in range(2)]
         for r1 in range(2)]
    det = g[0][0] * g[1][1] - g[0][1] * g[1][0]
    sig = 'Lorentzian (1,1)' if det < 0 else ('Euclidean' if g[0][0] > 0 else 'negative definite')
    print(f'    eigenvalue {complex(lam).real:+.6f}{complex(lam).imag:+.6f}i  |lambda| = {float(abs(lam)):.6f}:'
          f' form on the plane {sig}')

print()
print('=' * 100)
print('FAILURES:', fails if fails else 'none')
