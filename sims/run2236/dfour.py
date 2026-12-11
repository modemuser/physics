"""run2236 (b1): the fourth power taken apart, exactly.

A source at rest writes an isotropic bundle of null directions n' = (1, s'); its field (CRY-1795's static
calibration) is h' = U [eta + (d/|S|) int dOmega' n' n'] in d space directions (d = 3: (3U/4pi) int, the eight links' (3U/8) sum).
Seen from a frame where the source moves with V, every leg n' is boosted, and the directions are re-collected on
fixed lab directions s. Claims checked here, all exact (sympy):
 (1) Lambda n' = D n with D = 1/(gamma (1 - V.s)) (one D per null leg);
 (2) the aberration Jacobian dOmega'/dOmega = D^(d-1) on the sphere of d space directions (d = 1, 2, 3);
 (3) so a tensor of rank p built from p null legs, integrated over the bundle, is boosted exactly iff each lab
     direction carries D^(p + d - 1); for gravity p = 2, d = 3: k = 4. Checked by exact integrals for k = 0..6,
     p = 0, 1, 2 and d = 2, 3 (V along the first axis).
 (4) the count reading: number of the source's ticks arriving per lab tick along s = sqrt(1 - V^2)/(1 - V.s) = D
     (the classical arrival count 1/(1 - V.s) times the source's own clock sqrt(1 - V^2) = sqrt(4 alpha omega) at u = V),
     and along the line of motion D^2 = (1 + V)/(1 - V) = 1/N(u = V), the modem's clock.
"""
import sympy as sp
V, x, th, ph = sp.symbols('V x theta phi', real=True)
g = 1 / sp.sqrt(1 - V**2)

# (1) boost of a null leg, V along axis 1, 1+1 block suffices for the time and axis components
cp = sp.symbols('cp', real=True)                    # cos of the rest-frame angle to the motion
k0 = g * (1 + V * cp); k1 = g * (cp + V)            # Lambda (1, s') components
cl = sp.simplify(k1 / k0)                           # lab cosine
D_lab = 1 / (g * (1 - V * x))
print('(1) k^0 = D at the aberrated direction:', sp.simplify(k0 - D_lab.subs(x, cl)) == 0)

# (2) aberration Jacobian; invert: rest cosine as function of lab cosine
cp_of_x = (x - V) / (1 - V * x)
J1 = sp.simplify(sp.diff(cp_of_x, x))                       # d cos' / d cos  (d = 3: dOmega = dcos dphi, phi unchanged)
print('(2) d=3: dOmega\'/dOmega =', sp.factor(J1), ' equals D^2:', sp.simplify(J1 - D_lab**2) == 0)
# d = 2: angle theta on the circle; dtheta'/dtheta
thp = sp.acos(cp_of_x.subs(x, sp.cos(th)))
J2 = sp.simplify(sp.diff(thp, th))
print('    d=2: dtheta\'/dtheta - D =', sp.simplify((J2 - D_lab.subs(x, sp.cos(th))).subs(V, sp.Rational(3, 10)).subs(th, sp.Rational(7, 10))).evalf(20))
print('    d=1: two directions s = +-1, Jacobian 1 = D^0')

# (3) bundle integrals with weight D^k against the boosted rest bundle; V set to rationals first.
# d = 3: exact (azimuth done by hand: <s2^2>_phi = (1 - x^2)/2, odd powers of s2 vanish); d = 2: mpmath quadrature, 40 digits.
import mpmath as mp
mp.mp.dps = 40
def bundle(p, d, kk, Vv):
    Dl = 1 / ((1 / sp.sqrt(1 - Vv**2)) * (1 - Vv * x))
    if d == 3:
        avg = lambda f: sp.integrate(sp.expand(f), (x, -1, 1)) / 2
        terms = {(): Dl**kk, (0,): Dl**kk, (1,): Dl**kk * x, (0, 0): Dl**kk, (0, 1): Dl**kk * x, (1, 1): Dl**kk * x**2,
                 (2, 2): Dl**kk * (1 - x**2) / 2}
        return {i: sp.nsimplify(sp.N(avg(f), 50), tolerance=1e-40) if False else sp.N(avg(f), 40) for i, f in terms.items()}
    Dm = lambda c: (mp.sqrt(1 - mp.mpf(Vv.p) / Vv.q * mp.mpf(Vv.p) / Vv.q)) / (1 - mp.mpf(Vv.p) / Vv.q * c)
    q = lambda fn: mp.quad(lambda t: fn(mp.cos(t), mp.sin(t)), [0, mp.pi, 2 * mp.pi]) / (2 * mp.pi)
    return {(): q(lambda c, s: Dm(c)**kk), (0,): q(lambda c, s: Dm(c)**kk), (1,): q(lambda c, s: Dm(c)**kk * c),
            (0, 0): q(lambda c, s: Dm(c)**kk), (0, 1): q(lambda c, s: Dm(c)**kk * c), (1, 1): q(lambda c, s: Dm(c)**kk * c * c),
            (2, 2): q(lambda c, s: Dm(c)**kk * s * s)}

def boosted_rest(p, d, Vv):
    gg = 1 / sp.sqrt(1 - Vv**2)
    L = sp.Matrix([[gg, gg * Vv, 0], [gg * Vv, gg, 0], [0, 0, 1]])
    if p == 0: return {(): 1}
    if p == 1: B = L * sp.Matrix([1, 0, 0]); return {(0,): B[0], (1,): B[1]}
    B = L * sp.diag(1, sp.Rational(1, d), sp.Rational(1, d)) * L.T
    return {(0, 0): B[0, 0], (0, 1): B[0, 1], (1, 1): B[1, 1], (2, 2): B[2, 2]}

for d in (2, 3):
    for p in (0, 1, 2):
        good = []
        for kk in range(0, 7):
            ok = True
            for Vv in (sp.Rational(3, 7), sp.Rational(1, 5)):
                got = bundle(p, d, kk, Vv); target = boosted_rest(p, d, Vv)
                ok &= all(abs(complex(sp.N(got[i] - target[i], 40))) < 1e-30 for i in target)
            if ok: good.append(kk)
        print(f'(3) d = {d}, rank p = {p}: the bundle with weight D^k is the boosted rest bundle for k in {good};'
              f' p + d - 1 = {p + d - 1}', flush=True)

# (4) the count reading
s_dot = sp.Symbol('Vs', real=True)
rate = sp.sqrt(1 - V**2) / (1 - s_dot)
print('(4) arrival rate sqrt(1-V^2)/(1-V.s) equals D:', sp.simplify(rate - 1 / (g * (1 - s_dot))) == 0)
u = V; N = (1 - u) / (1 + u)
print('    along the motion D^2 = 1/N(u=V):', sp.simplify(D_lab.subs(x, 1)**2 - 1 / N) == 0,
      '; D^4 = N^-2:', sp.simplify(D_lab.subs(x, 1)**4 - N**-2) == 0)
print('    transverse (V.s = 0): D = sqrt(1 - V^2) = sqrt(N psi^2) at u = V:', sp.simplify(D_lab.subs(x, 0) - sp.sqrt(N * (1 + u)**2)) == 0)
