"""Run 1353: what "slightly different to the one before" is for each candidate, and the place rule
at one frame count and then at the next. Exact. Uses tower/e8, tower/stack."""
import json, sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", ".."))
from tower import e8, stack
R = e8.ROOTS; RHO = e8.RHO
out = {}
# 1. a mirror in a root: dots moved
def moved(g): return sum(1 for v in R if g(v) != v)
mv = sorted({moved(lambda v, s=s: e8.mirror_root(s, v)) for s in R})
out["dots_moved_by_a_mirror_in_a_root_all_240_roots"] = mv
out["dots_moved_by_rule"] = moved(lambda v: e8.neg(e8.mirror_root(RHO, v)))
# 2. E8's turn: all eight node mirrors one after another (any order is one family, textbook)
def turn(v):
    for j in (0, 2, 4, 5, 6, 7, 1, 3):   # arms first, the hub (node 4) last: HubArms.eightTurn's shape
        v = e8.mirror_node(j, v)
    return v
out["dots_moved_by_turn"] = moved(turn)
rings = []; seen = set()
for v in R:
    if v in seen: continue
    n = 0; w = v
    while True:
        seen.add(w); w = turn(w); n += 1
        if w == v: break
    rings.append(n)
out["rings_of_the_turn"] = sorted(rings)
# the turn on the pairing with the rule's root (the total amount): its values round one ring
w = RHO; vals = []
for _ in range(30): vals.append(e8.pair(w, RHO)); w = turn(w)
out["pairing_with_rho_round_rho_s_ring"] = vals
# rule then turn: rings (exploring)
def rt(v): return turn(e8.neg(e8.mirror_root(RHO, v)))
rings2 = []; seen = set()
for v in R:
    if v in seen: continue
    n = 0; w = v
    while True:
        seen.add(w); w = rt(w); n += 1
        if w == v: break
    rings2.append(n)
out["rings_of_rule_then_turn"] = sorted(rings2)
# 3. a shift by a root: frame moves, for every root b
cnts = {}
for b in R:
    key = tuple(sorted(stack.move_counts(b).items())); cnts[key] = cnts.get(key, 0) + 1
out["frame_move_counts_over_all_240_shifts"] = {str(k): v for k, v in cnts.items()}
# 4. mirrors one frame apart. A root of E9 is alpha + n delta = of_pair(alpha, n).
def form9(v, w): return stack.form(stack.C9, v, w)
def mirror9(g, v):                      # mirror in the E9 root g (form 2)
    c = form9(v, g); return tuple(a - c * b for a, b in zip(v, g))
def turn_round(v):                      # turn the E8 part round, keep the frame count
    return stack.of_pair(e8.neg(stack.w_of(v)), stack.frame_of(v))
def rule_at(n, v):                      # the place rule at frame count n
    return turn_round(mirror9(stack.of_pair(RHO, n), v))
ok_m = ok_r = ok_r2 = ok_same = True; fr_kept = True
for a in R:
    for n in range(-3, 4):
        v = stack.of_pair(a, n)
        # mirror at count 0 then at count 1 = shift by rho
        ok_m &= mirror9(stack.of_pair(RHO, 1), mirror9(stack.of_pair(RHO, 0), v)) == stack.shift_by(RHO, v)
        # the rule at count 0 keeps the frame count and acts on the E8 part as the place rule
        r0 = rule_at(0, v)
        fr_kept &= stack.frame_of(r0) == n and stack.w_of(r0) == e8.neg(e8.mirror_root(RHO, a))
        # rule at 0 then rule at 1: the root comes back, the count moves by minus the pairing
        both = rule_at(1, rule_at(0, v)); other = rule_at(0, rule_at(1, v))
        ok_r &= both == stack.of_pair(a, n - e8.pair(a, RHO))
        ok_same &= both == other
        ok_r2 &= rule_at(0, rule_at(0, v)) == v
out["mirror_at_0_then_at_1_is_shift_by_rho"] = ok_m
out["rule_at_0_keeps_count_and_is_place_rule"] = fr_kept
out["rule_at_0_then_at_1_moves_count_by_minus_pairing"] = ok_r
out["both_orders_the_same"] = ok_same
out["rule_twice_at_one_count_is_nothing"] = ok_r2
# general k: rule at count m then at count m + k moves the count by -k times the pairing
okk = True
for a in R:
    for m in (-1, 0, 2):
        for k in (1, 2, 3):
            v = stack.of_pair(a, 5)
            okk &= rule_at(m + k, rule_at(m, v)) == stack.of_pair(a, 5 - k * e8.pair(a, RHO))
out["rule_at_m_then_m_plus_k"] = okk
json.dump(out, open(os.path.join(os.path.dirname(__file__), "results.json"), "w"), indent=1, default=str)
for k_, v in out.items(): print(k_, ":", v)
