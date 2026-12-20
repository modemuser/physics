import numpy as np
from scipy.optimize import brentq
from physics import config
from physics.nuclei import few_body as F, spin_isospin as SI
from physics.nuclei.force import period_product as PP
MC2, BD, BT, BH3, BA = 938.92, 2.2246, 8.482, 7.718, 28.296      # measured, a guide only
alpha = float(config.get("alpha_em"))
g_obs = {k: PP.ground_pull(*k)[0] for k in ((2, 1), (3, 1), (4, 2))}
g_mach = {k: SI.ground_pull(*k)[0] / 30 for k in ((2, 1), (3, 1), (4, 2))}
for side, g, d in (("observer", g_obs, 30), ("observer", g_obs, 15), ("observer", g_obs, 4)):
    kappa = MC2 / d
    xd = brentq(lambda x: F.gain(2, x, 400) * kappa - BD, 0.71, 3.0)
    pull = lambda k, s: (1 - s) + s * g[k]
    def t(s):
        x3 = xd * pull((3, 1), s) / pull((2, 1), s)
        bt = F.gain(3, x3, 50) * kappa
        return bt, bt - F.light_per_unit(alpha, MC2 / kappa) * F.mean_inverse_distance(3, x3, 50) * kappa
    a4 = lambda s: F.gain(4, xd * pull((4, 2), s) / pull((2, 1), s), 8) * kappa
    st = brentq(lambda s: t(s)[0] - BT, 0.0, 1.0)
    sh = brentq(lambda s: t(s)[1] - BH3, 0.0, 1.0)
    try:
        sa = brentq(lambda s: a4(s) - BA, 0.0, 1.0)
    except ValueError:
        sa = None
    print(f"{side} mc2/{d}: x_d {xd:.4f}; s for triton {st:.4f}, helium-3 {sh:.4f}, helium-4 {sa}")
    for s in ():
        print(f"   s={s:.4f}: t {t(s)[0]:.3f}  He3 {t(s)[1]:.3f}  He4 {a4(s):.3f}")
