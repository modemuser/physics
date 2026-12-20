"""run2383: the machine through one modem angle; package functions only (two screens)."""
import math
from fractions import Fraction
from physics.nuclei import few_body as F
from physics.nuclei import spin_isospin
from physics.modem import projection as P
from physics.particles import hadrons as H
MC2 = 938.92; kappa, _ = F.walk_scale(MC2); u_unit = 6 * 197.327 / MC2; xd = 7 / 8
x = {A: xd * spin_isospin.pull_per_pair(A, Z) / spin_isospin.pull_per_pair(2, 1) for A, Z in ((2, 1), (3, 1), (4, 2))}
bd = F.gain(2, x[2], 400) * kappa; bt = F.gain(3, x[3], 50) * kappa; b4 = F.gain(4, x[4], 12) * kappa
i3, i4 = F.mean_inverse_distance(3, x[3], 50), F.mean_inverse_distance(4, x[4], 12)
at = F.scattering_length(x[2], 400) * u_unit
ratio = 6 * math.pi ** 5; mp = 938.27208816; me = mp / ratio
OBS = {"d": 2.2246, "t": 8.482, "He-3": 7.718, "He-4": 28.296, "a_t": 5.42, "m_p/m_e": 1836.15267, "m_n-m_p": 1.29333, "1/alpha": 137.035999}
def screen(u):
    a = float(P.fine_structure(Fraction(u))) if isinstance(u, Fraction) else (1 - u * u) / 120
    light = F.light_per_unit(a, MC2 / kappa) * kappa
    return {"d": bd, "t": bt, "He-3": bt - light * i3, "He-4": b4 - light * i4, "a_t": at, "m_p/m_e": ratio,
            "m_n-m_p": H.neutron_proton_step(me, light), "1/alpha": 1 / a}
u_exact = -math.sqrt(1 - 120 / 137.035999)
for name, u in (("hinge u = -1/4 (no perspective)", Fraction(-1, 4)), (f"one angle u = {u_exact:.5f} (alpha exact)", u_exact)):
    s = screen(u)
    print(name)
    for k in OBS:
        print(f"   {k:8s} {s[k]:12.5f}  observed {OBS[k]:12.5f}  {100*(s[k]/OBS[k]-1):+7.3f}%")
