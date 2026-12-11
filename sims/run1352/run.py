"""Run 1352: candidates A (one dot) and D (one choice per arm at a level). Exact."""
import json, sys, os, random
from fractions import Fraction as F
from itertools import combinations
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", ".."))
from tower import e8, wires
R = e8.ROOTS; RHO = e8.RHO
def rule(v):
    c = e8.pair(v, RHO); return tuple(c * r - a for a, r in zip(v, RHO))
out = {}
# 1. a true wire: half a doubled wire
tw = [tuple(F(x, 2) for x in u) for u in wires.UP]
out["true_wire_squares"] = [str(e8.pair(w, w)) for w in tw]
out["true_wires_with_whole_node_coefficients"] = sum(1 for w in tw if all(x.denominator == 1 for x in w))
out["true_wire_is_root"] = [tuple(w) in e8.ROOTSET for w in tw]
ways = []
for k, u in enumerate(wires.UP):
    prs = [(r, s) for r, s in combinations(R, 2) if e8.add(r, s) == u]
    ways.append({"wire": k, "pairs_of_roots_with_this_mean": len(prs), "their_pairings": sorted({e8.pair(r, s) for r, s in prs})})
out["wire_as_mean_of_two_roots"] = ways
# the roots nearest a wire: pairing with the doubled wire is 2 for how many roots
out["roots_pairing_1_with_true_wire_0"] = sum(1 for r in R if e8.pair(r, wires.UP[0]) == 2)
mean14 = tuple(F(sum(r[i] for r in R if e8.pair(r, wires.UP[0]) == 2), 14) for i in range(8))
out["mean_of_those_is_the_wire"] = mean14 == tw[0]
# 2. all true wires
sq4, frames = wires.all_frames()
out["vectors_of_square_4"] = len(sq4); out["frames"] = len(frames)
# 3. the spread: 2 N^2 - (M,M) = sum c(r) c(s) (2 - (r,s))
random.seed(1352); ok = True; mins = []
for t in range(30):
    c = {r: 0 for r in R}
    for r in random.sample(R, random.randint(1, 12)): c[r] = random.randint(1, 5)
    N = sum(c.values()); M = tuple(sum(c[r] * r[i] for r in R) for i in range(8))
    lhs = 2 * N * N - e8.pair(M, M)
    rhs = sum(c[r] * c[s] * (2 - e8.pair(r, s)) for r in R for s in R if c[r] and c[s])
    ok &= lhs == rhs and lhs >= 0; mins.append(lhs)
out["spread_identity_on_30_patterns"] = ok
one = {r: 0 for r in R}; one[R[5]] = 7
out["spread_of_one_dot_seven_times"] = 2 * 49 - e8.pair(e8.scale(7, R[5]), e8.scale(7, R[5]))
# storey 1: k dots on the root, n - k on its opposite
k, n_ = 3, 10; M = e8.scale(k - (n_ - k), e8.node(0))
out["storey_one_check"] = {"2N^2-(M,M)": 2 * n_ * n_ - e8.pair(M, M), "8*k*(n-k)": 8 * k * (n_ - k),
                           "4_alpha_omega": str(4 * F(k, n_) * F(n_ - k, n_)), "1_less_mean_sq": str(1 - F(2 * k - n_, n_) ** 2)}
# 4. the rule on a dot: do the dot and its image meet (add to a root)?
meets = {"sum_is_plus_rho": 0, "sum_is_minus_rho": 0, "sum_is_nought": 0, "sum_is_twice_itself": 0}
for v in R:
    s = e8.add(v, rule(v))
    if s == RHO: meets["sum_is_plus_rho"] += 1
    elif s == e8.neg(RHO): meets["sum_is_minus_rho"] += 1
    elif not any(s): meets["sum_is_nought"] += 1
    elif s == e8.scale(2, v): meets["sum_is_twice_itself"] += 1
out["dot_plus_its_image"] = meets
# 5. D: the hub (node 4, index 3); arms: node 2 (index 1); nodes 3, 1 (indices 2, 0); nodes 5..8 (4..7)
lvl = lambda v: v[3]
p2 = lambda v: (v[1],); p3 = lambda v: (v[2], v[0]); p5 = lambda v: v[4:8]
out["roots_that_are_triples"] = sum(1 for v in R if lvl(v) != 0)
out["level_zero"] = sum(1 for v in R if lvl(v) == 0)
for nm, pp in (("arm2", p2), ("arm3", p3), ("arm5", p5)):
    seen = {}; clash = 0
    for v in R:
        if lvl(v) <= 0: continue
        key = (lvl(v), pp(v)); img = (lvl(rule(v)), pp(rule(v)))
        if key in seen and seen[key] != img: clash += 1
        seen.setdefault(key, img)
    out[f"rule_acts_on_{nm}_part_alone"] = clash == 0
    out[f"clashes_{nm}"] = clash
# the same for the node mirrors of the arms (which do act arm by arm) and the hub's mirror
def arm_by_arm(g):
    res = {}
    for nm, pp in (("arm2", p2), ("arm3", p3), ("arm5", p5)):
        seen = {}; clash = 0
        for v in R:
            if lvl(v) <= 0 or lvl(g(v)) <= 0: continue
            key = (lvl(v), pp(v)); img = (lvl(g(v)), pp(g(v)))
            if key in seen and seen[key] != img: clash += 1
            seen.setdefault(key, img)
        res[nm] = clash == 0
    return res
out["node_mirrors_arm_by_arm"] = {f"node{j+1}": arm_by_arm(lambda v, j=j: e8.mirror_node(j, v)) for j in range(8)}
# the wires of a triple: how many of the eight wires does a root of each level touch
out["wires_touched_by_level"] = {k: sorted({sum(1 for x in wires.to_wires(v) if x != 0) for v in R if lvl(v) == k}) for k in range(0, 7)}
json.dump(out, open(os.path.join(os.path.dirname(__file__), "results.json"), "w"), indent=1, default=str)
for k_, v in out.items(): print(k_, ":", v)
