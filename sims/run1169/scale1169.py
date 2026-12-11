import math
G0 = math.gamma(0.25) ** 4 / (4 * math.pi ** 3); g = 8 / (math.pi ** 2 * G0)
hbar, c, Gn = 1.054571817e-34, 2.99792458e8, 6.67430e-11
lP = math.sqrt(hbar * Gn / c ** 3); tP = lP / c; mP = math.sqrt(hbar * c / Gn); EP = mP * c ** 2 / 1.602176634e-19  # eV
a = lP / math.sqrt(g); tick = a / c
print("g = %.5f; cell = %.4f Planck lengths = %.3e m; tick = %.3e s; heaviest one-site body = %.4f Planck masses = %.3e kg" % (g, a / lP, a, tick, math.pi / 2 * math.sqrt(g), math.pi / 2 * math.sqrt(g) * mP))
print("smallest body: far mass %.4f cells = %.4f Planck lengths (G m/c^2 of %.4f Planck masses: the same body)" % (4 / (math.pi * G0), 4 / (math.pi * G0) * a / lP, 4 / (math.pi * G0) * a / lP))
for name, m in (("electron", 9.1093837e-31), ("proton", 1.67262192e-27)):
    mu = m * c * a / hbar
    print("%s: mass angle %.3e a tick; drawn %.3e times larger than the smallest body = %.3e m (a quarter of its Compton wavelength %.3e m); unequal fall %.1e; limiting speed below light's by %.1e" % (name, mu, math.pi / 2 / mu, math.pi / 2 / mu * a, 2 * math.pi * hbar / (m * c) / 4, mu ** 2 / 2, mu ** 2 / 6))
xi = 1 / (3 * math.sqrt(3)); me = 0.51099895e6
for E in (1e12, 1e13, 1e15):
    pa = E / EP * (a / lP); print("old step, electron of %.0e eV along a body diagonal: odd part of the speed %.1e; the mass's own part m^2/2p^2 = %.1e" % (E, 2 * xi * pa, me ** 2 / (2 * E ** 2)))
pstar = (me ** 2 * EP / (a / lP) / (4 * xi)) ** (1 / 3); print("   the two are equal at %.2e eV" % pstar)
for name, f in (("a gravitational wave of 100 Hz", 100.0), ("light of 500 nm", c / 5e-7), ("a gamma ray of 1e15 eV", 1e15 * 1.602176634e-19 / (2 * math.pi * hbar))):
    k = 2 * math.pi * f / c * a; print("field's waves, %s: slower along a body diagonal by %.1e" % (name, k ** 2 / 18))
H0 = 2.2e-18; print("swelling today: H = %.1e a tick, so h = %.1e: each tick is marked with that chance a tick" % (H0 * tick, H0 * tick / 2))
Msun = 1.98847e30; cells = Gn * Msun / c ** 2 / a; print("the Sun: %.3e cells of mass; heat pi M/8 = %.3e bits a tick = %.3e bits a second; times pi G0 = %.3e of phase a second (m c^2/hbar = %.3e)" % (cells, math.pi * cells / 8, math.pi * cells / 8 / tick, math.pi * cells / 8 / tick * math.pi * G0, Msun * c ** 2 / hbar))
