"""Run 1350: candidate B. The place rule on every vector of eight numbers. Exact (integers, fractions).
Uses the calculator tower/ (e8, wires, charges, sixteen). Nothing random."""
import json, sys, os
from fractions import Fraction as F
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", ".."))
from tower import e8, wires, charges, sixteen

RHO = e8.RHO
def rule(v):
    c = e8.pair(v, RHO)
    return tuple(c * r - a for a, r in zip(v, RHO))

out = {}
# 1. kept and turned directions, on a basis and as a matrix
M = e8.mat_of(rule)
I = [[1 if i == j else 0 for j in range(8)] for i in range(8)]
def rank(Mx):
    Mx = [[F(x) for x in r] for r in Mx]; rk = 0
    for c in range(len(Mx[0])):
        p = next((r for r in range(rk, len(Mx)) if Mx[r][c] != 0), None)
        if p is None: continue
        Mx[rk], Mx[p] = Mx[p], Mx[rk]
        for r in range(len(Mx)):
            if r != rk and Mx[r][c] != 0:
                f = Mx[r][c] / Mx[rk][c]
                Mx[r] = [a - f * b for a, b in zip(Mx[r], Mx[rk])]
        rk += 1
    return rk
out["kept_dim"] = 8 - rank([[M[i][j] - I[i][j] for j in range(8)] for i in range(8)])
out["turned_dim"] = 8 - rank([[M[i][j] + I[i][j] for j in range(8)] for i in range(8)])
out["rule_of_rho_is_rho"] = rule(RHO) == RHO
out["rule_twice_is_identity_on_nodes"] = all(rule(rule(e8.node(j))) == e8.node(j) for j in range(8))
# 2. on the 240
kinds = {"kept": 0, "turned_round": 0, "paired_to_plus_rho": 0, "paired_to_minus_rho": 0, "other": 0}
for v in e8.ROOTS:
    w = rule(v)
    assert e8.is_root(w)
    if w == v: kinds["kept"] += 1
    elif w == e8.neg(v): kinds["turned_round"] += 1
    elif e8.add(v, w) == RHO: kinds["paired_to_plus_rho"] += 1
    elif e8.add(v, w) == e8.neg(RHO): kinds["paired_to_minus_rho"] += 1
    else: kinds["other"] += 1
out["on_the_240"] = kinds
# 3. the kept quantity as a form on the ceilings: pair(v, rho) = v . (E8 rho)
G_rho = tuple(sum(e8.CARTAN[i][j] * RHO[j] for j in range(8)) for i in range(8))
out["E8_times_rho"] = G_rho
out["rho_in_wires"] = [str(x) for x in wires.to_wires(RHO)]
out["pair_is_half_wire_sum_on_roots"] = all(F(sum(wires.to_wires(v)), 2) == e8.pair(v, RHO) for v in e8.ROOTS)
# the rule in true wires: x_k -> (sum x)/4 - x_k, on nodes
def rule_w(x):
    s = sum(x); return tuple(F(s, 4) - a for a in x)
out["rule_in_wires_is_mean_flip"] = all(wires.to_wires(rule(e8.node(j))) == rule_w(wires.to_wires(e8.node(j))) for j in range(8))
# 4. charges of rho (ALL PUT IN readings) and blindness
ch = charges.all_charges(RHO)
out["rho_charges_put_in"] = {k: str(v) for k, v in ch.items()}
out["rho_ceilings"] = RHO
out["rho_first_storey"] = e8.top(RHO)
out["rho_pairs_with_nodes"] = [e8.pair(RHO, e8.node(j)) for j in range(8)]
# the leftover of reading A: roots blind to nodes 1,2,3 and to hypercharge A direction
hyperA = (0, 0, 0, F(-5, 6), 1, 0, 0, 0)
def blind_forces(v):
    return all(e8.pair(v, e8.node(j)) == 0 for j in (0, 1, 2))
left3 = [v for v in e8.ROOTS if blind_forces(v)]
out["roots_blind_to_nodes_1_2_3"] = len(left3)
out["rho_blind_to_nodes_1_2_3"] = blind_forces(RHO)
# 5. hub level
lv = {}
for v in e8.ROOTS:
    lv.setdefault((v[3], rule(v)[3]), 0); lv[(v[3], rule(v)[3])] += 1
out["hub_level_kept_count"] = sum(n for (a, b), n in lv.items() if a == b)
out["hub_level_moves"] = {f"{a}->{b}": n for (a, b), n in sorted(lv.items())}
# 6. the sixteen
six = []
for row in sixteen.table():
    v = row["root"]
    six.append({"name": row["name"], "root": v, "pair_with_rho": e8.pair(v, RHO), "image": rule(v),
                "image_in_sixteen": rule(v) in sixteen.UP, "image_in_mirror_sixteen": rule(v) in sixteen.DOWN,
                "image_storey": e8.top(rule(v))})
out["sixteen"] = six
vals = {}
for s in six: vals[s["pair_with_rho"]] = vals.get(s["pair_with_rho"], 0) + 1
out["sixteen_pair_counts"] = vals
# 7. storeys: how the kept quantity (node 2 less node 1) sits on each slab
out["slab_pair_counts"] = {n: {str(c): sum(1 for v in e8.slab(n) if e8.pair(v, RHO) == c) for c in (-2, -1, 0, 1, 2)} for n in range(1, 9)}
json.dump(out, open(os.path.join(os.path.dirname(__file__), "results.json"), "w"), indent=1, default=str)
for k, v in out.items():
    if k != "sixteen": print(k, ":", v)
for s in six: print(s["name"], s["root"], s["pair_with_rho"], s["image"], s["image_in_sixteen"], s["image_in_mirror_sixteen"], s["image_storey"])
