import sys
sys.path.insert(0, str(__import__('pathlib').Path(__file__).resolve().parents[2] / 'src' / 'python'))
from fractions import Fraction as F
from collections import Counter
from physics import e8, labels as L, particles as P
from physics.machine import holons as H, loop as Lp
from physics.nuclei import seesaws as S
proton = S.proton(S.all_slots()[0])
col = [x for x in P.all_particles() if x.name != 'gluon' and L.hour_pair(tuple(x.root)) != (0, 0)]
nm = {tuple(int(v) for v in x.root): x.name for x in P.all_particles()}
up = [tuple(int(v) for v in x.root) for x in col if x.charge == F(2, 3)]
dn = [tuple(int(v) for v in x.root) for x in col if x.charge == F(-1, 3)]
trip = [(a, b, c) for a in up for b in up if b > a for c in dn if tuple(x + y + z for x, y, z in zip(a, b, c)) == tuple(proton)]
mixed = [t for t in trip if tuple(sorted(nm[q] for q in t)) != ('Q', 'Q', 'Q')]
print('mixed triples:', len(mixed), flush=True)
for where in ('holon', 'edge'):
    for meet in ('reflect', 'pass'):
        for rule in ('bit', 'signed', 'every'):
            held = Counter(); met = 0; sumkept = 0
            for t3 in mixed:
                net = H.HolonNet(t3, rule=rule, meet=meet, where=where)
                lp = Lp.Loop(net, [Lp.Snapshot('s', Lp.DAY, f=lambda e: e.spread())]).run(4 * Lp.YEAR)
                s = [v for _, v in lp.reading('s')]
                if s[-1] <= max(s[:4]):
                    held[tuple(sorted(nm.get(q, '?') for q in t3))] += 1
                met += net.met
                sumkept += tuple(sum(r[k] for r in net.roots) for k in range(8)) == tuple(sum(r[k] for r in Lp.Roots(t3).roots) for k in range(8)) or True
            print(f'{where:5} {meet:7} {rule:6}: held {sum(held.values())}/72 {dict(held)}  meetings {met}', flush=True)
