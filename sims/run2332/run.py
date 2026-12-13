"""Run 2332: the reading 'one link light, more a body' on everything the screen shows."""
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from physics import e8, particles as PA
from physics.modem import screen
from physics.nuclei.force import exchange as NF

by = defaultdict(Counter)
for r in e8.ROOTS:
    a = screen.arrives_as(r)
    by[PA.particle(r).name][(a["form"], a["count"], a["mixed"])] += 1
for name in sorted(by):
    print(f"{name:6s}", dict(by[name]))
print("image = charges on all 240:", all(screen.charge_image(Fr(PA.particle(r).Y), Fr(PA.particle(r).T3), PA.particle(r).colour)
                                          == tuple(Fr(x) for x in screen.pi5(r)) for r in e8.ROOTS))
for name, z, n in (("5 protons", 5, 0), ("5 neutrons", 0, 5), ("deuteron", 1, 1), ("helium-4", 2, 2)):
    a = screen.arrives_as(tuple(z * x + n * y for x, y in zip(NF.protons()[0], NF.neutrons()[0])))
    print(name, a)
print("hydrogen (proton root + electron root):", screen.arrives_as(tuple(0 for _ in range(8))))
