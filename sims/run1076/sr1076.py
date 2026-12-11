"""Run 1076: the long-wavelength forms of the body's and the field's laws, and of the coupling (see lab_notes.md)."""
import sympy as sp
px, py, pz, mu, eps, m, U, E, v, t = sp.symbols("p_x p_y p_z mu epsilon m U E v t", real=True)
# 1, 2: the body
ccc = sp.cos(eps * px) * sp.cos(eps * py) * sp.cos(eps * pz); sss = sp.sin(eps * px) * sp.sin(eps * py) * sp.sin(eps * pz)
cosE = sp.cos(mu) * (ccc + sss)
ser = sp.series(cosE, eps, 0, 5).removeO()
print("body: cos E to fourth order in p:"); print("  ", sp.simplify(ser.subs(eps, 1)))
# E as a series: E = E0 + a2 + a3 + a4 with E0 = mu at p = 0
Esym = sp.acos(cosE); Eser = sp.series(Esym, eps, 0, 5).removeO()
terms = sp.Poly(sp.expand(Eser), eps).all_coeffs()[::-1]
names = ["order 0", "order 1", "order 2", "order 3", "order 4"]
for nme, c in zip(names, terms):
    print("   E,", nme, ":", sp.factor(sp.simplify(c)))
E2 = sp.series(Esym ** 2, eps, 0, 4).removeO(); c2 = sp.Poly(sp.expand(E2), eps).all_coeffs()[::-1]
print("   E^2: order 0:", sp.simplify(c2[0]), "; order 2:", sp.factor(sp.simplify(c2[2])), "; order 3:", sp.factor(sp.simplify(c2[3])))
print("   small mass: order 2 of E^2 ->", sp.series(sp.simplify(c2[2]), mu, 0, 3), "; order 3 ->", sp.series(sp.simplify(c2[3]), mu, 0, 3))
# 3: the field
kx, ky, kz = sp.symbols("k_x k_y k_z", real=True)
cosw = sp.cos(eps * kx) * sp.cos(eps * ky) * sp.cos(eps * kz)
K2 = kx ** 2 + ky ** 2 + kz ** 2; S4 = -sp.Rational(1, 3) * (kx ** 2 * ky ** 2 + ky ** 2 * kz ** 2 + kz ** 2 * kx ** 2)
chk = sp.series(sp.cos(eps * sp.sqrt(K2 + eps ** 2 * S4)) - cosw, eps, 0, 6).removeO()
print("field: with omega^2 = k^2 - (kx^2 ky^2 + ky^2 kz^2 + kz^2 kx^2)/3, cos(omega) - cos kx cos ky cos kz up to fifth order:", sp.simplify(chk))
print("   along an axis the fourth-order term is", S4.subs({ky: 0, kz: 0}), "; along a body diagonal with |k| = q:", sp.simplify(S4.subs({kx: sp.Symbol('q') / sp.sqrt(3), ky: sp.Symbol('q') / sp.sqrt(3), kz: sp.Symbol('q') / sp.sqrt(3)})))
# 5: what a body must write
p = sp.symbols("p", positive=True); Nc = (1 - U / 2) / (1 + U / 2); L = (1 + U / 2) ** 2
H = Nc * sp.sqrt(m ** 2 + p ** 2 / L ** 2); sig = sp.simplify(-sp.diff(H, U).subs(U, 0)); E0 = sp.sqrt(m ** 2 + p ** 2)
print("coupling: -dH/dU at a flat field:", sig, "; minus (E + p^2/E):", sp.simplify(sig - (E0 + p ** 2 / E0)))
# 6: the one rule under a boost along x
En, P1, P2, P3, n1, n2, n3, g, b = sp.symbols("E P_1 P_2 P_3 n_1 n_2 n_3 gamma beta", real=True)
kp = En - (P1 * n1 + P2 * n2 + P3 * n3)                          # k.p for k = (1, n)
Eb = g * (En - b * P1); P1b = g * (P1 - b * En); k0b = g * (1 - b * n1); k1b = g * (n1 - b)
kpb = k0b * Eb - (k1b * P1b + n2 * P2 + n3 * P3)
print("one rule: k.p after a boost minus before, with gamma^2 (1 - beta^2) = 1:", sp.simplify(sp.expand(kpb - kp).subs(g ** 2, 1 / (1 - b ** 2))))
print("   the boosted k has time part gamma (1 - beta n_1): the direction n is rescaled by it, so (k.p)^2/E is read per tick of the new frame")
