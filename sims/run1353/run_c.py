"""Run 1353, part c: a grain as frame 0 moved by shifts; what two neighbouring grains share; the
rings of the turn. Exact."""
import json, sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", ".."))
from tower import e8, stack, wires
R = e8.ROOTS; out = {}
TH = e8.THETA
stay = [a for a in R if stack.frame_of(stack.shift_by(TH, stack.of_pair(a, 0))) == 0]
out["shift_by_theta_stay"] = len(stay)
out["stay_is_storey_7"] = set(stay) == set(e8.storey(7))
out["moved_is_slab_8"] = set(R) - set(stay) == set(e8.slab(8))
def grain(x): return {stack.of_pair(a, e8.pair(a, x)) for a in R}
g0 = grain((0,) * 8)
out["grain_0_is_frame_0"] = g0 == {stack.of_pair(a, 0) for a in R}
out["grain_b_is_frame_0_shifted"] = all(grain(b) == {stack.shift_by(b, v) for v in g0} for b in R[:40])
out["shared_with_neighbour_over_240"] = sorted({len(g0 & grain(b)) for b in R})
sq4, frames = wires.all_frames()
out["shared_with_second_neighbour_over_2160"] = sorted({len(g0 & grain(x)) for x in sq4})
# the shared roots of grain 0 and grain theta: storey 7
out["shared_with_theta_grain_is_storey_7"] = {stack.w_of(v) for v in g0 & grain(TH)} == set(e8.storey(7))
# counts of frame counts inside a neighbouring grain
cc = {}
for v in grain(TH): cc[stack.frame_of(v)] = cc.get(stack.frame_of(v), 0) + 1
out["frame_counts_inside_the_theta_grain"] = dict(sorted(cc.items()))
# distinct grains within one and two steps
one = {tuple(sorted(grain(b))) for b in R}
out["distinct_neighbour_grains"] = len(one)
two = {e8.add(b, c) for b in R for c in R}
out["distinct_points_within_two_steps"] = len(two)
sqs = {}
for x in two: sqs[e8.pair(x, x)] = sqs.get(e8.pair(x, x), 0) + 1
out["their_squares"] = dict(sorted(sqs.items()))
# is Nine's frame 1 a grain within two steps
f1 = {stack.of_pair(a, 1) for a in R}
out["frame_1_is_a_grain_within_two_steps"] = any(grain(x) == f1 for x in two)
out["frame_1_shares_with_neighbour_grains"] = sorted({len(f1 & grain(b)) for b in R})
# rings of the turn
def turn(v):
    for j in (0, 2, 4, 5, 6, 7, 1, 3): v = e8.mirror_node(j, v)
    return v
seen = set(); rings = []
for v in R:
    if v in seen: continue
    ring = []; w = v
    while w not in seen: seen.add(w); ring.append(w); w = turn(w)
    rings.append(ring)
out["rings"] = [len(r) for r in rings]
out["each_ring_has_opposites"] = all(e8.neg(r[0]) in r for r in rings)
out["each_ring_adds_to_nought"] = all(not any(sum(v[i] for v in r) for i in range(8)) for r in rings)
out["nodes_by_ring"] = [[j + 1 for j in range(8) if e8.node(j) in r] for r in rings]
out["storey_content_of_rings"] = [[sum(1 for v in r if e8.top(v) == n) for n in range(1, 9)] for r in rings]
json.dump(out, open(os.path.join(os.path.dirname(__file__), "results_c.json"), "w"), indent=1, default=str)
for k_, v in out.items(): print(k_, ":", v)
