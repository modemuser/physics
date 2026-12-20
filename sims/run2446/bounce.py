"""Let the light bounce (run 2446): two lone chronons added at one point, a year under the 'reflect' meeting and under
'annihilate' as the control. Per pair: reflections, merged or not, the largest and the final distance (max over links)."""
import sys
from collections import Counter

from physics import e8, particles as P
from physics.e8 import Root
from physics.machine import reflect as F
from physics.machine.loop import YEAR
from physics.machine.world import World
from physics.modem.places import Places

R = F._ROOTS


def run(a, b, meeting):
    m = Places(world=World(meeting=meeting))
    pa, pb = m.add([a], tag="light"), m.add([b], tag="body")
    far = 0
    for _ in range(YEAR):
        m.step()
        A, B = m.places[pa], m.places[pb]
        if A.merged_into is not None or B.merged_into is not None:
            return {"merged": True, "reflect": sum(e[1] == "reflect" for e in m.world.events), "far": far, "end": 0}
        far = max(far, max(abs(x - y) for x, y in zip(A.c, B.c)))
    d = max(abs(x - y) for x, y in zip(m.places[pa].c, m.places[pb].c))
    return {"merged": False, "reflect": sum(e[1] == "reflect" for e in m.world.events), "far": far, "end": d}


step = int(sys.argv[1]) if len(sys.argv) > 1 else 8
out = Counter(); bounces = Counter(); held = Counter(); ctrl = Counter(); names = Counter()
for a in R[::step]:
    for b in R:
        if b in (a, -a):
            continue
        r, c = run(a, b, "reflect"), run(a, b, "annihilate")
        ctrl[("merged" if c["merged"] else "apart")] += 1
        if r["reflect"] == 0:
            out["no reflection"] += 1
            continue
        kind = "merged after" if r["merged"] else ("together at the year" if r["end"] == 0 else "apart at the year")
        out[kind] += 1
        bounces[min(r["reflect"], 10)] += 1
        if not r["merged"]:
            held[(r["far"], r["end"])] += 1
        if r["reflect"] >= 2 and not r["merged"]:
            names[(P.particle(a).name, P.particle(b).name)] += 1
print("pairs:", sum(out.values()))
print("control (annihilate):", dict(ctrl))
print("reflect:", dict(out))
print("reflections per pair (10 = 10 or more):", sorted(bounces.items()))
print("not merged, (largest distance, distance at the year):", held.most_common(12))
print("two or more bounces and not merged, by names:", names.most_common(12))
