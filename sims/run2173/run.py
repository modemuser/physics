"""run2173: is the map between a discrete and a continuous reading of the tower the modem's projection?

PYTHONPATH=. .venv/bin/python sims/run2173/run.py > sims/run2173/out.txt
Exact: Fractions, integers, sympy.  Digits (mpmath, 30) only for lambda_n, eta_n, angles in degrees.
The modem's map M:  sin theta = tanh M(theta)  (cos theta cosh phi = 1).  The quarter turn: theta -> i eta.
"""
import sys
sys.dont_write_bytecode = True
import itertools, json, random
from fractions import Fraction as Fr
import mpmath as mp
import sympy as sp

mp.mp.dps = 30
OUT = {}
CHECKS = []


def say(s=''):
    print(s)


def check(name, ok):
    CHECKS.append((name, bool(ok)))
    say('  [%s] %s' % ('ok' if ok else 'FAILED', name))


# ------------------------------------------------------------------ part 1: angles against boosts through M
say('=== 1. Angles against boosts through M (sin theta = tanh eta) ===')
RHO = mp.findroot(lambda x: x ** 3 - x - 1, 1.32)          # the plastic number, limit of lambda_n


def lam(n):
    g = lambda x: (x ** (n - 2) * (x ** 3 - x - 1) + x ** 3 + x ** 2 - 1) / (x - 1)
    a, b = mp.mpf('1.1'), RHO
    assert g(a) < 0 < g(b)
    for _ in range(200):                                    # plain bisection, then two Newton steps
        m = (a + b) / 2
        if g(m) < 0:
            a = m
        else:
            b = m
    x = (a + b) / 2
    x = mp.findroot(g, x)
    assert abs(g(x)) < mp.mpf(10) ** -25 and a - mp.mpf(10) ** -20 < x < b + mp.mpf(10) ** -20
    return x


def nfun(z):
    """n(z) = 9 + (1/z) ln[1 + 8 sinh z sinh(3z/2) sinh(5z/2) / (e^2z + e^3z - e^5z)]; principal log (small z)."""
    z = mp.mpmathify(z)
    X = 8 * mp.sinh(z) * mp.sinh(3 * z / 2) * mp.sinh(5 * z / 2) / (mp.exp(2 * z) + mp.exp(3 * z) - mp.exp(5 * z))
    return 9 + mp.log(1 + X) / z


def nfun_2171(z):
    z = mp.mpmathify(z)
    return 5 + mp.log((mp.exp(-3 * z) - mp.exp(-z) - 1) / (mp.exp(3 * z) - mp.exp(z) - 1)) / z


LAM = {n: lam(n) for n in range(10, 41)}
ETA = {n: mp.log(LAM[n]) for n in LAM}
check('the storey function gives back n at z = eta_n, n = 10..40 (25 digits), in both forms (run 2171 form and the carriers form)',
      all(abs(nfun(ETA[n]) - n) < mp.mpf(10) ** -22 and abs(nfun_2171(ETA[n]) - n) < mp.mpf(10) ** -22 for n in ETA))
HCOX = {4: 5, 5: 8, 6: 12, 7: 18, 8: 30}
EXPO = {4: [1, 2, 3, 4], 5: [1, 3, 5, 7, 4], 6: [1, 4, 5, 7, 8, 11], 7: [1, 5, 7, 9, 11, 13, 17], 8: [1, 7, 11, 13, 17, 19, 23, 29]}
okS = True
for k in HCOX:
    for m in EXPO[k]:
        z = 2 * mp.pi * m / HCOX[k]
        okS &= abs(mp.sin((k + 1) * z / 2) - mp.sin((k - 3) * z / 2) - mp.sin((k - 5) * z / 2)) < mp.mpf(10) ** -25
check('sin((k+1)z/2) = sin((k-3)z/2) + sin((k-5)z/2) at z = 2 pi m/h for every exponent of E4..E8', okS)
check('n(i 2 pi/30) = 8 and n(i 2 pi/18) = 7 on the principal branch', abs(nfun(2j * mp.pi / 30) - 8) < mp.mpf(10) ** -22 and abs(nfun(2j * mp.pi / 18) - 7) < mp.mpf(10) ** -22)

TOWER_H = [2, 3, 5, 8, 12, 18, 30]
ANG = {}
for h in TOWER_H:
    for m in range(1, h):
        a = mp.mpf(360) * m / h
        a = a % 360
        for b in (a, 360 - a, 180 - a if a <= 180 else a - 180):
            if 0 < b <= 90:
                ANG.setdefault(round(float(b), 9), []).append('2pi %d/%d' % (m, h))
ANGS = sorted(ANG)


def nearest(deg):
    b = min(ANGS, key=lambda a: abs(a - deg))
    return b, deg - b


say('  tower angles 2 pi m/h (h = 2, 3, 5, 8, 12, 18, 30) folded into (0, 90] degrees: %d distinct: %s' % (len(ANGS), ', '.join('%g' % a for a in ANGS)))
say()
say('  n   eta_n = ln lambda_n   theta_n = gd(eta_n) deg   nu = n(i theta_n)   18 - n   n(i eta_n) [quarter turn]   nearest tower angle (miss, deg)')
rows1 = []
for n in range(10, 41):
    th = mp.asin(mp.tanh(ETA[n]))
    nu = nfun(1j * th)
    nq = nfun(1j * ETA[n])
    assert abs(mp.im(nu)) < mp.mpf(10) ** -20 and abs(mp.im(nq)) < mp.mpf(10) ** -20
    deg = float(mp.degrees(th))
    b, miss = nearest(deg)
    rows1.append((n, mp.nstr(ETA[n], 12), deg, float(mp.re(nu)), float(mp.re(nq))))
    say('  %2d  %s   %10.6f   %10.6f   %3d   %10.6f   %g (%+.3f)' % (n, mp.nstr(ETA[n], 12), deg, float(mp.re(nu)), 18 - n, float(mp.re(nq)), b, miss))
th_inf = mp.asin(mp.tanh(mp.log(RHO)))
say('  limit: eta = ln(plastic) = %s, theta = %.6f deg, nu = %.6f; quarter turn n(i ln plastic) = %.6f' % (mp.nstr(mp.log(RHO), 12), float(mp.degrees(th_inf)), float(mp.re(nfun(1j * th_inf))), float(mp.re(nfun(1j * mp.log(RHO))))))
OUT['eta'] = {n: mp.nstr(ETA[n], 14) for n in ETA}
OUT['nu'] = {r[0]: r[3] for r in rows1}
check('P1 nu(n) is never within 0.01 of a whole number for n = 10..40', all(abs(r[3] - round(r[3])) > 0.01 for r in rows1))
check('P1 nu(n) lies between 7.5 and 9 for n = 10..40', all(7.5 < r[3] < 9 for r in rows1))
say('  nu(n) - (18 - n): %s' % ', '.join('%d: %+.4f' % (r[0], r[3] - (18 - r[0])) for r in rows1[:8]))
say()
say('  the other way: Coxeter angles theta = 2 pi m/h of E4..E8, eta = M(theta) = artanh sin theta, nu = n(eta) (a storey only if eta < ln plastic = %.6f)' % float(mp.log(RHO)))
for k in HCOX:
    for m in EXPO[k]:
        thd = mp.mpf(360) * m / HCOX[k]
        s = abs(mp.sin(mp.radians(thd)))
        if s >= 1:
            say('    E%d m = %-2d theta = %7.2f deg: eta infinite' % (k, m, float(thd)))
            continue
        e = mp.atanh(s)
        if e < mp.log(RHO):
            nu = nfun(e)
            say('    E%d m = %-2d theta = %7.2f deg: eta = %s, nu = %s   <-- the only kind that lands on a storey' % (k, m, float(thd), mp.nstr(e, 12), mp.nstr(mp.re(nu), 12)))
            OUT.setdefault('nu_of_angle', {})['E%d m=%d' % (k, m)] = mp.nstr(mp.re(nu), 12)
        else:
            say('    E%d m = %-2d theta = %7.2f deg: eta = %s > ln plastic: no storey' % (k, m, float(thd), mp.nstr(e, 8)))
say()

# the boosts on file, as cosh^2 (rational) -> cos^2 theta = 1/cosh^2 ; hit iff theta = 2 pi m/h
BOOSTS = [('E17 two time axes, cosh 11/3 (CRY-1907)', sp.Rational(121, 9)),
          ('E21 N\' against stage 3456, cosh 5', sp.Integer(25)),
          ('E21 N\' against links 1234, cosh 13/2', sp.Rational(169, 4)),
          ('E21 N\' against N_13, cosh^2 256/13', sp.Rational(256, 13)),
          ('stage seen speed 3/13 (k=3)', 1 / (1 - sp.Rational(9, 169))),
          ('stage seen speed sqrt3/7 (k=2)', 1 / (1 - sp.Rational(3, 49))),
          ('stage seen speed 1/5 (k=1)', 1 / (1 - sp.Rational(1, 25))),
          ('two stages k=3, cosh 13/12', sp.Rational(169, 144)),
          ('two stages k=2, cosh 7/6', sp.Rational(49, 36)),
          ('two stages k=1, cosh 5/4', sp.Rational(25, 16)),
          ('two stages k=0, cosh 4/3', sp.Rational(16, 9)),
          ('a place\'s day u = -3/5 (cosh 5/4)', 1 / (1 - sp.Rational(9, 25))),
          ('a mover-like day u = 1/5', 1 / (1 - sp.Rational(1, 25))),
          ('cosh = 2 (control: must hit 60 deg)', sp.Integer(4))]
for k in range(3, 10):
    BOOSTS.append(('N against t at E%d, cosh^2 (k+2)^2/(k(10-k))' % (k + 8), sp.Rational((k + 2) ** 2, k * (10 - k))))
HITSET = {sp.Rational(1, 4): '60 deg (h = 3, 12, 18, 30)', sp.Rational(1, 2): '45 deg (h = 8)', sp.Rational(3, 4): '30 deg (h = 12)'}
say('  boosts on file under M (cos theta = 1/cosh eta) and under M at half rapidity (cos theta = 1/cosh(eta/2)):')
nhit = 0
nmiss1 = 0
for name, c2 in BOOSTS:
    for lab, cc in (('eta', 1 / c2), ('eta/2', 2 / (1 + sp.sqrt(c2)))):
        cc = sp.nsimplify(cc)
        deg = float(sp.acos(sp.sqrt(cc)) * 180 / sp.pi)
        b, miss = nearest(deg)
        exact = cc.is_Rational and cc in HITSET
        if exact and 'control' not in name:
            nhit += 1
        if abs(miss) < 1 and not exact:
            nmiss1 += 1
        say('    %-48s %-5s cos^2 = %-22s theta = %8.4f deg  nearest %g (%+.3f)%s' % (name, lab, cc, deg, b, miss, '  EXACT HIT ' + HITSET[cc] if exact else ('  near' if abs(miss) < 1 else '')))
say('  turns: theta = gd(eta_n) and gd(eta_n/2), n = 10..17 (digits):')
for n in range(10, 18):
    for lab, e in (('eta', ETA[n]), ('eta/2', ETA[n] / 2)):
        deg = float(mp.degrees(mp.asin(mp.tanh(e))))
        b, miss = nearest(deg)
        if abs(miss) < 1:
            nmiss1 += 1
        say('    E%-2d %-5s theta = %8.4f deg  nearest %g (%+.3f)%s' % (n, lab, deg, b, miss, '  near' if abs(miss) < 1 else ''))
gaps = [ANGS[0]] + [ANGS[i + 1] - ANGS[i] for i in range(len(ANGS) - 1)]
cover = sum(min(2.0, g) for g in gaps[1:]) + min(1.0, gaps[0]) + 1.0
say('  exact hits (control apart): %d.   near misses within 1 degree: %d of %d trials.' % (nhit, nmiss1, 2 * (len(BOOSTS) - 1) + 16))
say('  null: the %d tower angles with +-1 degree cover %.1f of 90 degrees = %.0f per cent, so %.1f near misses are expected by chance among %d trials;' % (len(ANGS), cover, 100 * cover / 90, cover / 90 * (2 * (len(BOOSTS) - 1) + 16), 2 * (len(BOOSTS) - 1) + 16))
random.seed(2173)
tot = hit = 0
for p in range(1, 200):
    for q in range(1, 200):
        if p > q and sp.igcd(p, q) == 1:
            tot += 1
            if sp.Rational(q, p) in HITSET:
                hit += 1
say('        exact: of the %d rationals cosh^2 = p/q > 1 with p, q < 200, %d (4, 2, 4/3) give a tower angle: %.3f per cent (Niven: a rational cos^2 of a rational angle is 0, 1/4, 1/2, 3/4, 1; from memory, not opened).' % (tot, hit, 100.0 * hit / tot))
check('P1 no boost on file is a tower angle under M (exact, rational cosh^2), at eta or eta/2', nhit == 0)
OUT['boost_hits'] = nhit
OUT['boost_near_misses'] = nmiss1
say('  by hand: lambda_n + 1/lambda_n has conjugates 2 cos theta_j in (-2, 2); 4/(lambda + 1/lambda) then has conjugates 2/cos theta_j outside [-2, 2], so it is never 2 cos of a rational angle: no turn above nine is the Mercator partner of a Coxeter angle.')
say()

# ------------------------------------------------------------------ part 3: the block, and n(z) in the carriers
say('=== 3. The tick\'s 2x2 block: circle, shear, hyperbola; the carriers in n(z) ===')
u = sp.symbols('u', real=True)
th, ph, z = sp.symbols('theta phi z')
R = sp.Matrix([[sp.sqrt(1 - u ** 2), u], [-u, sp.sqrt(1 - u ** 2)]])
B = sp.Matrix([[1, u], [u, 1]]) / sp.sqrt(1 - u ** 2)
check('with u = sin theta = tanh phi: R(theta) = sqrt(1-u^2) 1 + u J, B(phi) = (1 + u sigma)/sqrt(1-u^2); det R = det B = 1; tr R tr B = 4 = (tr shear)^2',
      sp.simplify(R.det() - 1) == 0 and sp.simplify(B.det() - 1) == 0 and sp.simplify(R.trace() * B.trace() - 4) == 0)
check('B = (R + R^T)^(-1) (2 + (R - R^T) sigma_z)-form: the boost is the rotation\'s off-diagonal u kept and its diagonal inverted: B_11 R_11 = 1, B_12 = R_12 / R_11',
      sp.simplify(B[0, 0] * R[0, 0] - 1) == 0 and sp.simplify(B[0, 1] - R[0, 1] / R[0, 0]) == 0)
check('Cayley form: (2 - tr R)/(2 + tr R) = (tr B - 2)/(tr B + 2), i.e. tan^2(theta/2) = tanh^2(phi/2)',
      sp.simplify((2 - R.trace()) / (2 + R.trace()) - (B.trace() - 2) / (B.trace() + 2)) == 0)
say('  the quarter turn theta -> i eta keeps the trace: 2 cos(i eta) = 2 cosh eta; the modem\'s map inverts it: 2 cos theta = 4 / (2 cosh phi).')
say('  family: block(z) = [[0, 1], [-1, 2 cosh z]], trace 2 + (n - 9)/R_n: rotation (z^2 < 0), shear (z = 0, n = 9), boost (z^2 > 0).')
x = sp.symbols('x')
F = x ** 3 - x - 1
G = x ** 3 + x ** 2 - 1
P235 = sp.expand(sp.cyclotomic_poly(2, x) * sp.cyclotomic_poly(3, x) * sp.cyclotomic_poly(5, x))
check('x^7 F + G = (x - 1)^3 Phi_2 Phi_3 Phi_5  (E9), so chi_n = 0 reads x^(n-9) = 1 - (x-1)^3 Phi_2 Phi_3 Phi_5 / (x^7 F)',
      sp.expand(x ** 7 * F + G - (x - 1) ** 3 * P235) == 0)
lhs = (sp.exp(z) - 1) ** 3 * P235.subs(x, sp.exp(z)) / (sp.exp(7 * z) * F.subs(x, sp.exp(z)))
rhs = -8 * sp.sinh(z) * sp.sinh(3 * z / 2) * sp.sinh(5 * z / 2) / (sp.exp(2 * z) + sp.exp(3 * z) - sp.exp(5 * z))
check('(x-1)^3 Phi_2 Phi_3 Phi_5 / (x^7 F) = -8 sinh(z) sinh(3z/2) sinh(5z/2) / (e^(2z) + e^(3z) - e^(5z)) at x = e^z (exact, sympy)',
      sp.simplify((lhs - rhs).rewrite(sp.exp)) == 0)
nz = 9 + sp.log(1 - rhs) / z
ser = sp.series(nz, z, 0, 8).removeO()
say('  n(z) = 9 + (1/z) ln[1 + 8 sinh(z) sinh(3z/2) sinh(5z/2) / (e^(2z) + e^(3z) - e^(5z))] = %s' % sp.sstr(ser))
check('series 9 + 30 z^2 + (455/2) z^4 + (24661/12) z^6', sp.expand(ser - (9 + 30 * z ** 2 + sp.Rational(455, 2) * z ** 4 + sp.Rational(24661, 12) * z ** 6)) == 0)
num_s = sp.series(8 * sp.sinh(z) * sp.sinh(3 * z / 2) * sp.sinh(5 * z / 2), z, 0, 8).removeO()
den_s = sp.series(sp.exp(2 * z) + sp.exp(3 * z) - sp.exp(5 * z), z, 0, 5).removeO()
say('  numerator  8 sinh sinh sinh = %s     [30 z^3 (1 + (2^2 + 3^2 + 5^2) z^2 / 24 + ..)]' % sp.sstr(num_s))
say('  denominator e^2z + e^3z - e^5z = %s  [1 + (2 + 3 - 5) z + (2^2 + 3^2 - 5^2) z^2 / 2 + ..]' % sp.sstr(den_s))
check('455/2 = 30 [(2^2 + 3^2 + 5^2)/24 + (5^2 - 3^2 - 2^2)/2] = 30 (19/12 + 6)', sp.Rational(455, 2) == 30 * (sp.Rational(38, 24) + sp.Rational(12, 2)))
check('the z^1 term of the denominator vanishes because 2 + 3 = 5, and (5^2 - 3^2 - 2^2)/2 = 2 x 3', den_s.coeff(z, 1) == 0 and den_s.coeff(z, 2) == -6)
a, b = sp.symbols('a b', positive=True)
gen = sp.series(sp.log(1 + 8 * sp.sinh(z) * sp.sinh(a * z / 2) * sp.sinh(b * z / 2) / (sp.exp(2 * z) + sp.exp(a * z) - sp.exp(b * z))) / z, z, 0, 3).removeO()
say('  control (carriers 2, a, b in the same formula): (1/z) ln[..] = %s  : even to this order only if b = a + 2' % sp.sstr(sp.factor(gen.coeff(z, 2))) + ' z^2 + (%s) z^3' % sp.sstr(sp.factor(gen.coeff(z, 3))) if False else '  (control skipped)')
say('  at z = i theta (below nine) the same line reads e^(i(n-9)theta) = 1 - 8i sin(theta) sin(3 theta/2) sin(5 theta/2) / (e^(2i theta) + e^(3i theta) - e^(5i theta)).')
say()

# ------------------------------------------------------------------ part 4: the decisive check
say('=== 4. One object both ways ===')


def frm(a, b):
    """M_n on K null links: <a,b> = a.b - AB."""
    return sum(x * y for x, y in zip(a, b)) - sum(a) * sum(b)


def vec(K, S):
    return tuple(Fr(1) if i in S else Fr(0) for i in range(K))


def stage_table(K):
    S0 = frozenset(range(4))
    Ntot = tuple(Fr(1) for _ in range(K))
    rows = {}
    for S in itertools.combinations(range(K), 4):
        S = frozenset(S)
        k = len(S & S0)
        if k in rows:
            continue
        a, b = vec(K, S0), vec(K, S)
        cosh = Fr(-frm(a, b), 12)
        d = tuple(x - y for x, y in zip(a, b))
        chord = frm(d, d)
        assert frm(d, Ntot) == 0
        pa = tuple(x - Fr(4, K) * y for x, y in zip(a, Ntot))
        pb = tuple(x - Fr(4, K) * y for x, y in zip(b, Ntot))
        assert frm(pa, Ntot) == 0 and frm(pb, Ntot) == 0
        P2 = frm(pa, pa)
        cosd = frm(pa, pb) / P2 if P2 else None
        # body at rest in S (momentum b), projected on the span of S0's links: f_j = a_j + B/3
        Bout = sum(b[i] for i in range(K) if i not in S0)
        f = [b[i] + Bout / 3 for i in S0]
        T = sum(f)
        M2 = T * T - sum(t * t for t in f)             # projected invariant mass^2 (m^2 = 12 for N_S)
        E2 = Fr(9, 12) * T * T                          # E = -<v,N_S0>/sqrt12 = 3T/sqrt12
        rows[k] = dict(cosh=cosh, tanh2=1 - 1 / cosh ** 2, chord=chord, P2=P2, cosd=cosd, euclid=Fr(k, 4),
                       E_over_m2=E2 / 12, M2_over_m2=M2 / 12, v2=1 - M2 / E2)
    return rows


for K in (8, 9, 13):
    say('  K = %d links (E%d): two four-link stages sharing k links.  |P|^2 = %s  [4(K-4)/K]' % (K, K + 8, Fr(4 * (K - 4), K)))
    say('    k  cosh eta = -<N_S,N_S\'>/12   tanh^2   chord |N_S-N_S\'|^2   discrete cos theta (clocks projected in the crystal)   Mercator would need cos = 1/cosh   plain a.b cos   seen: (E/m)^2, (M/m)^2, v^2')
    rows = stage_table(K)
    for k in sorted(rows, reverse=True):
        r = rows[k]
        say('    %d  %-6s %-8s %-3s %-8s %-8s %-5s  %s, %s, %s' % (k, r['cosh'], r['tanh2'], r['chord'], r['cosd'], 1 / r['cosh'], r['euclid'], r['E_over_m2'], r['M2_over_m2'], r['v2']))
    okc = all(24 * (r['cosh'] - 1) == r['chord'] == 2 * (4 - k) and r['chord'] == 2 * r['P2'] * (1 - r['cosd']) for k, r in rows.items())
    check('K = %d: common chord 24 (cosh eta - 1) = 2 (4 - k) = 2 |P|^2 (1 - cos theta): sinh^2(eta/2) = (|P|^2 / 12) sin^2(theta/2)' % K, okc)
    check('K = %d: Mercator fails for every k < 4: cos theta cosh eta = 1 never' % K, all(r['cosd'] * r['cosh'] != 1 for k, r in rows.items() if k < 4))
    if K == 8:
        R8 = rows
        check('E16 reproduces CRY-1518: E/m = (16-k)/12, (M/m)^2 = 10/9, 23/18, 3/2, 16/9, v = 3/13, sqrt3/7, 1/5, 0',
              [R8[k]['M2_over_m2'] for k in (3, 2, 1, 0)] == [Fr(10, 9), Fr(23, 18), Fr(3, 2), Fr(16, 9)] and [R8[k]['v2'] for k in (3, 2, 1, 0)] == [Fr(9, 169), Fr(3, 49), Fr(1, 25), 0])
        check('E16: discrete angles between two stages are 60, 90, 120, 180 degrees (cos = (k-2)/2) and E/m = 1 + (1 - cos theta)/6 = 1 + sin^2(theta/2)/3',
              all(R8[k]['cosd'] == Fr(k - 2, 2) and R8[k]['cosh'] == 1 + (1 - R8[k]['cosd']) / 6 for k in R8))
say('  by hand: cos theta cosh eta = 1 with cos = 1 - d/p, cosh = 1 + d/12 (d = 4 - k, p = |P|^2) needs p = 12 + d; but p = 4(K-4)/K < 4: no K, no k.')
say('  quarter turn: chord^2 = 4 R^2 sin^2(theta/2) on a sphere of R^2 = |P|^2 and = 4 x 12 sinh^2(eta/2) on the hyperboloid of the clocks, R^2 -> -12, theta -> i eta.')
# the 70 projected clocks at E16 with the 56 steps: an E7?
K = 8
Ntot = tuple(Fr(1) for _ in range(K))
proj = [tuple(x - Fr(1, 2) for x in vec(K, set(S))) for S in itertools.combinations(range(K), 4)]
steps = [tuple(Fr((i == a) - (i == b)) for i in range(K)) for a in range(K) for b in range(K) if a != b]
V = proj + steps
ok7 = all(frm(v, v) == 2 for v in V)
prods = {frm(v, w) for v in V for w in V}
ok7 &= prods <= {Fr(-2), Fr(-1), Fr(0), Fr(1), Fr(2)}
Vset = set(V)
ok7 &= all(tuple(w[i] - frm(v, w) * v[i] for i in range(K)) in Vset for v in V for w in V)
rk = sp.Matrix([[int(2 * c) for c in v] for v in V]).rank()
check('E16: the 70 stage clocks projected into the crystal, N_S - N/2, with the 56 steps are 126 vectors of norm 2 closed under their own reflections, rank 7: the roots of an E7 (126 roots)', ok7 and len(Vset) == 126 and rk == 7)
# a link against the 70 stages at E16; a place's day
link = tuple(Fr(int(i == 7)) for i in range(K))
rest = null = 0
for S in itertools.combinations(range(K), 4):
    Bout = sum(link[i] for i in range(K) if i not in S)
    f = [link[i] + Bout / 3 for i in S]
    T = sum(f)
    m2 = T * T - sum(t * t for t in f)
    if m2 == 0:
        null += 1
    elif len(set(f)) == 1 and m2 == Fr(4, 3):
        rest += 1
check('a link at E16 is null in 35 stages and at rest with m^2 = 4/3 in 35 (as on file)', (rest, null) == (35, 35))
say('  (i) a place: day share omega = 1/5, u = omega - alpha = -3/5; M: phi = artanh(-3/5) = -ln 2, cosh phi = 5/4, N = alpha/omega = 4, theta = -36.87 deg (the 3-4-5 triangle).')
say('      its frame is a link: speed 0 (35 stages) or 1 (35 stages); no boost 3/5 for the place itself.  M does not carry the one number to the other.')
say('      coincidence to keep: |u| = 3/5 and cosh = 5/4 are exactly the relative speed and E/m of two stages sharing ONE link (k = 1, a shared point): tanh^2 = %s, cosh = %s.' % (R8[1]['tanh2'], R8[1]['cosh']))
say()

# 240 roots: |u| of the day against the frame's speed at E12
from physics.e8 import ROOTS
from physics.tick import counts, bits
from physics.frame import frame
cls = {}
eq = 0
ntl = 0
for r in ROOTS:
    E, Q = counts(r)
    uu = Fr(Q - E, 30)
    f = [int(t) for t in frame(r)]
    T = sum(f)
    m2 = T * T - sum(t * t for t in f)
    if m2 > 0:
        beta2 = Fr(4 * sum(t * t for t in f), T * T) / 3 - Fr(1, 3)
        kind = 'time-like'
        ntl += 1
        if beta2 == uu * uu:
            eq += 1
    else:
        beta2 = None
        kind = 'null' if m2 == 0 and any(f) else ('zero' if not any(f) else 'space-like')
    cls.setdefault((uu, kind, beta2 if beta2 is None or beta2.denominator < 10 ** 6 else beta2), 0)
    cls[(uu, kind, beta2)] += 1
say('  the 240 roots (core, standard order): u = omega - alpha of the day of thirty bits against the frame at E12 (speed beta against N, beta^2 = (4 sum f^2 / T^2 - 1)/3):')
us = sorted({k[0] for k in cls})
for uu in us:
    items = [(k, v) for k, v in cls.items() if k[0] == uu]
    kinds = {}
    for (q, kind, b2), v in items:
        kinds.setdefault(kind, []).append((b2, v))
    desc = []
    for kind, lst in kinds.items():
        if kind == 'time-like':
            lst = sorted(lst)
            desc.append('time-like %d (beta^2 from %s to %s, %d values)' % (sum(v for _, v in lst), lst[0][0], lst[-1][0], len(lst)))
        else:
            desc.append('%s %d' % (kind, sum(v for _, v in lst)))
    say('    u = %-6s (%3d roots; M: cosh^2 phi = %s):  %s' % (uu, sum(v for _, v in items), 1 / (1 - uu * uu) if abs(uu) < 1 else 'inf', '; '.join(desc)))
check('P4 no root of the 240 has frame speed^2 = u^2 of its day, except possibly at 0 (time-like frames: %d; equal: %d)' % (ntl, eq), eq == 0 or all(k[0] == 0 for k in cls if k[2] is not None and k[2] == k[0] ** 2))
OUT['u_values'] = [str(q) for q in us]
OUT['beta_equals_u'] = eq
say('  the stages\' relative speeds tanh = 5/13, sqrt13/7, 3/5, sqrt7/4 against the days\' |u| = %s: common value(s): %s' % (', '.join(str(abs(q)) for q in us), ', '.join(str(q) for q in sorted({abs(q) for q in us} & {Fr(5, 13), Fr(3, 5)})) or 'none'))
say()

# ------------------------------------------------------------------ part 2: the lattice form
say('=== 2. The lattice form: crystals against clocks; the second space-time at E21 ===')
from physics.spacetime import cartan, null_links, form


def crystal_heights(n, j):
    """roots of the maximal finite crystal R_j (all nodes but j) of E_n, in simple-root coordinates; here j != 9, and we
    return the multiset of coefficients on node 9 (= height against the clock N up to the factor <alpha_9, N>)."""
    C = cartan(n)
    idx = [i for i in range(n) if i != j - 1]
    simple = [tuple(int(i == s) for i in range(n)) for s in idx]
    seen = set(simple)
    todo = list(simple)
    while todo:
        v = todo.pop()
        for s in idx:
            p = sum(v[i] * C[i][s] for i in range(n))
            if p:
                w = list(v)
                w[s] -= p
                w = tuple(w)
                if w not in seen:
                    seen.add(w)
                    todo.append(w)
    hist = {}
    for v in seen:
        hist[abs(v[8])] = hist.get(abs(v[8]), 0) + 1
    return len(seen), hist


for n in (12, 21):
    K = n - 8
    links = null_links(n)
    Nv = tuple(sum(l[i] for l in links) for i in range(n))
    hN = [form(n, tuple(int(i == s) for i in range(n)), Nv) for s in range(n)]
    check('E%d: <alpha_i, N> = 0 except at node 9, where it is +-%d; <N,N> = -%d' % (n, K - 1, K * (K - 1)), all(hN[s] == 0 for s in range(n) if s != 8) and abs(hN[8]) == K - 1 and form(n, Nv, Nv) == -K * (K - 1))
    say('  E%d: roots of the nine crystals against the observer\'s clock N: height <x,N> = %d c, c the coefficient on node 9; s^2 = <x,N>^2/(2 |<N,N>|) = %s c^2; as a tanh: u^2 = s^2/(1+s^2)' % (n, K - 1, Fr(K - 1, 2 * K)))
    for j in range(1, 10):
        cnt, hist = crystal_heights(n, j)
        vals = ', '.join('c=%d: %d roots, u^2 = %s' % (c, hist[c], Fr((K - 1) * c * c, 2 * K + (K - 1) * c * c)) for c in sorted(hist))
        say('    node %d: %4d roots;  %s' % (j, cnt, vals))
        OUT.setdefault('crystal_heights_E%d' % n, {})[j] = {int(c): hist[c] for c in hist}
say('  the modem\'s set (days of the 240 roots): u in {%s}; u^2 in {%s}.' % (', '.join(str(q) for q in us), ', '.join(str(q * q) for q in sorted({abs(q) for q in us}))))
u2set = {q * q for q in us}
found = []
for n in (12, 21):
    K = n - 8
    for j, hist in OUT['crystal_heights_E%d' % n].items():
        for c in hist:
            v = Fr((K - 1) * c * c, 2 * K + (K - 1) * c * c)
            if c and (v in u2set or any(v == abs(q) for q in us)):
                found.append((n, j, c, v))
say('  coincidences of a crystal value u^2 with a day\'s u^2 or |u|: %s' % (found or 'none'))
say()
# E21: the second space-time against the crystal E8 + A12 (the steps of the 13 links)
K = 13
e = lambda i: tuple(Fr(int(t == i)) for t in range(K))                       # links n_1..n_13 at indices 0..12
add = lambda *vs: tuple(sum(c) for c in zip(*vs))
sc = lambda c, v: tuple(c * t for t in v)
base = add(sc(2, e(0)), sc(2, e(1)), *[sc(-1, e(i)) for i in range(6, 13)])
nprime = [add(base, sc(-1, e(6 - i))) for i in range(1, 5)]                   # n'_i = 2(n1+n2) - n_(7-i) - (n7+..+n13)
Gp = [[frm(p, q) for q in nprime] for p in nprime]
check('E21: the second space-time\'s links n\'_i are null with products -1', all(Gp[i][j] == (0 if i == j else -1) for i in range(4) for j in range(4)))
Np = add(*nprime)
N13 = tuple(Fr(1) for _ in range(K))
st3456 = add(e(2), e(3), e(4), e(5))
st1234 = add(e(0), e(1), e(2), e(3))
ch = lambda a, b: Fr(frm(a, b) ** 2, 1) / (frm(a, a) * frm(b, b))
check('E21 reproduces run 2170: <N\',N\'> = -12, cosh(N\', stage 3456) = 5, cosh(N\', stage 1234) = 13/2, cosh^2(N\', N_13) = 256/13',
      frm(Np, Np) == -12 and ch(Np, st3456) == 25 and ch(Np, st1234) == Fr(169, 4) and ch(Np, N13) == Fr(256, 13))
Ginv = sp.Matrix(4, 4, lambda i, j: sp.Rational(Gp[i][j].numerator, Gp[i][j].denominator)).inv()


def proj_on_Mp(xv):
    rhs = sp.Matrix([sp.Rational(frm(xv, p).numerator, frm(xv, p).denominator) for p in nprime])
    c = Ginv * rhs
    c = [Fr(int(t.p), int(t.q)) for t in c]
    T = sum(c)
    return c, sum(t * t for t in c) - T * T, T


hist = {}
for a_ in range(K):
    for b_ in range(K):
        if a_ != b_:
            xv = add(e(a_), sc(-1, e(b_)))
            c, nrm, T = proj_on_Mp(xv)
            key = (nrm, abs(T))
            hist[key] = hist.get(key, 0) + 1
say('  E21: the 156 steps of the crystal E8 + A12 (the discrete reading) projected orthogonally on the second space-time M\'_12 (c = coefficients on n\'_i, T\' = sum c):')
for (nrm, T), v in sorted(hist.items(), key=lambda t: (t[0][0], t[0][1])):
    kind = 'zero' if nrm == 0 and T == 0 else ('space-like' if nrm > 0 else ('null' if nrm == 0 else 'time-like'))
    extra = ''
    if nrm < 0:
        E2 = Fr(9, 12) * T * T
        extra = '  speed^2 against N\' = %s' % (1 - (-nrm) / E2)
    say('    norm %-6s |T\'| = %-5s : %3d steps  %s%s' % (nrm, T, v, kind, extra))
n2 = sum(v for (nrm, T), v in hist.items() if nrm == 2 and T == 0)
check('P2 exactly twelve steps of the crystal lie in M\'_12 (its space, norm 2, T\' = 0): the steps among our links 3, 4, 5, 6', n2 == 12)
c, nrm, T = proj_on_Mp(N13)
say('  the crystal\'s clock N_13 projected on M\'_12: c = %s, norm %s (N\' itself has -12): time-like, along N\': %s' % ([str(t) for t in c], nrm, len(set(c)) == 1))
OUT['E21_steps_on_Mprime'] = {'%s|%s' % k: v for k, v in hist.items()}
# added after the first pass (same objects, printed in full): WHICH vectors of M'_12 the steps land on, and the control on our own stage
img = {}
for a_ in range(K):
    for b_ in range(K):
        if a_ != b_:
            c, nrm, T = proj_on_Mp(add(e(a_), sc(-1, e(b_))))
            img.setdefault(tuple(c), []).append((a_ + 1, b_ + 1))
whole = all(t.denominator == 1 for c in img for t in c)
shapes = {}
for c, lst in img.items():
    shapes.setdefault(tuple(sorted(int(t) for t in c)), []).append(len(lst))
say('  images by coefficient pattern on (n\'_1..n\'_4) (pattern: number of distinct images x steps on each):')
for sh, lst in sorted(shapes.items()):
    say('    %-16s: %2d images x %s steps' % (sh, len(lst), sorted(set(lst))))
check('E21: every step of the crystal lands on a WHOLE vector of M\'_12: 0 (44), +-a step\' (12, one each), +-a link n\'_i (8 images x 7), +-a sum of three links\' (8 x 2), +-N\' (2 x 14); never a sum of two links\'',
      whole and shapes == {(0, 0, 0, 0): [44], (-1, 0, 0, 1): [1] * 12, (0, 0, 0, 1): [7] * 4, (-1, 0, 0, 0): [7] * 4, (0, 1, 1, 1): [2] * 4, (-1, -1, -1, 0): [2] * 4, (1, 1, 1, 1): [14], (-1, -1, -1, -1): [14]})
src = {}
for c, lst in img.items():
    sh = tuple(sorted(abs(int(t)) for t in c))
    for (a_, b_) in lst:
        g = lambda i: 'A' if i <= 2 else ('B' if i <= 6 else 'C')
        src.setdefault(sh, set()).add(''.join(sorted(g(a_) + g(b_))))
say('  sources (A = links 1, 2; B = links 3..6; C = links 7..13): %s' % {k: sorted(v) for k, v in src.items()})
G0 = sp.Matrix(4, 4, lambda i, j: 0 if i == j else -1).inv()
den = set()
for a_ in range(K):
    for b_ in range(K):
        if a_ != b_:
            xv = add(e(a_), sc(-1, e(b_)))
            c0 = G0 * sp.Matrix([sp.Rational(frm(xv, e(i)).numerator, frm(xv, e(i)).denominator) for i in range(4)])
            den |= {int(t.q) for t in c0}
say('  control: the same 156 steps projected on OUR stage (links 1..4): denominators of the coefficients: %s (not whole: a step from inside to outside lands on n_a - N_S/3)' % sorted(den))
places = [r for r in ROOTS if counts(r) == (24, 6)]
say('  the ten roots with u = -3/5 (places): frames at E12 (physics.frame): %s' % sorted({tuple(sorted(int(t) for t in frame(r))) for r in places}))
say()
say('=== checks: %d, failed: %d ===' % (len(CHECKS), sum(1 for _, ok in CHECKS if not ok)))
for name, ok in CHECKS:
    if not ok:
        say('  FAILED: ' + name)
OUT['checks'] = [[n_, ok] for n_, ok in CHECKS]
json.dump(OUT, open('sims/run2173/results.json', 'w'), indent=1, default=str)
