"""Do the pairs that bounce stay held (run 2446)? Every pair of bounce.py's sample that reflects at least once in the
first year, run for five years under 'reflect': per year the distance at the year's end and the largest within it."""
from collections import Counter

from physics.machine import reflect as F
from physics.machine.loop import YEAR
from physics.machine.world import World
from physics.modem.places import Places

R = F._ROOTS
res = Counter(); bounces = Counter(); grow = Counter()
for a in R[::8]:
    for b in R:
        if b in (a, -a):
            continue
        m = Places(world=World(meeting="reflect"))
        pa, pb = m.add([a]), m.add([b])
        ends, fars, merged = [], [], False
        for y in range(5):
            far = 0
            for _ in range(YEAR):
                m.step()
                A, B = m.places[pa], m.places[pb]
                if A.merged_into is not None or B.merged_into is not None:
                    merged = True
                    break
                far = max(far, max(abs(x - y2) for x, y2 in zip(A.c, B.c)))
            if merged:
                break
            ends.append(max(abs(x - y2) for x, y2 in zip(m.places[pa].c, m.places[pb].c))); fars.append(far)
            if y == 0 and not any(e[1] == "reflect" for e in m.world.events):
                break
        n = sum(e[1] == "reflect" for e in m.world.events)
        if n == 0:
            continue
        if merged:
            res["merged"] += 1
        elif max(fars) <= 2 and ends[-1] == 0:
            res["held: back at one point every year, never more than 2 apart"] += 1
            bounces[n // 5] += 1
        elif max(fars) <= 8:
            res["near: within 8 for five years"] += 1
        else:
            res["drifting"] += 1
            grow[tuple(ends)] += 1
print(dict(res))
print("held pairs, reflections a year:", sorted(bounces.items()))
print("drifting, distance at each year's end:", grow.most_common(8))
