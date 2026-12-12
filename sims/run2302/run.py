"""Run 2302: the observer's counts from three candidates, with physics.observer."""
import math
from physics import observer as OB
c = math.sqrt(242 / 5)
def row(tag, o):
    print(f'  {tag:34s} y={o.y:9.4f} u={o.u:.10f} Q/E={o.count_ratio:11.4e} angle/tick={o.angle_per_tick:.4e} m/c={o.light_mass() / c:.4e}')
print('(1), (2) fixed candidates'); row('thirds u = 1/3', OB.from_u(OB.THIRDS_U)); row('E12 tilt u = 0.14837', OB.from_u(OB.E12_TILT_U))
row('E12 tilt, lattice normalisation 0.257', OB.from_u(0.257))
print('(3) the Coxeter boost: k turns of E_n, E : Q = 1 : lambda^(2k)')
for n in (10, 11, 12, 13, 20, 38):
    lam = OB.stretch(n); print(f' E{n}: lambda = {lam:.10f}, ln lambda = {math.log(lam):.6f}')
    for k, tag in ((1, 'one turn'), (30, 'a day (30)'), (120, 'a frame (120)')):
        row(f'{tag}', OB.after_turns(k, n))
print(' plastic limit: ln 1.3247179572 =', math.log(1.3247179572), ' a day:', 30 * math.log(1.3247179572))
print(' turns of E12 for which m/c = 4 alpha omega... per turn the light mass falls by lambda^-2 =', OB.stretch(12) ** -2)
