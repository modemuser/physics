"""Run 1780 part A: the objects, exactly. Output objects_output.txt, objects.json."""
import json
from base import *

out = []
def say(*a):
    s = " ".join(str(x) for x in a); print(s); out.append(s)

hs = hub_signs()
say("order whose day is Tvec (signs on the nine edges):", hs)
o_hub = order_from_orient(hs)
FR = frames_and_rings(o_hub, roots)
say("check: f = <v, Tvec> on all 240:", all(FR[v][0] == pair8(Tvec, v) for v in roots))
say("ring lengths of the 28 at rest:", Counter(FR[v][1] for v in roots if FR[v][0] == 0))
say("ring = 30/gcd(30,f) for all moving roots:", all(FR[v][1] == 30 // gcd(30, abs(FR[v][0])) for v in roots if FR[v][0] != 0))

# lines through each neutral root: unordered pairs {a, b} of roots with a + b = r
def lines(r):
    L = []
    for a in roots:
        b = sub(r, a)
        if b in RS and a < b: L.append((a, b))
    return L

say("\n=== A1. the 24 Higgs-shaped roots ===")
say("pair | root | Q Y T3 | hub | f(Tvec) | ring")
rows = []
for v in sorted(higgs, key=lambda v: (place_pair(v), Q3(v), T2(v))):
    f, rg = FR[v]
    say(f"  {place_pair(v)} {v} Q={Fr(Q3(v),3)} Y={Fr(Y6(v),6)} T3={Fr(T2(v),2)} hub={hub(v)} f={f} ring={rg}")
    rows.append(dict(pair=place_pair(v), root=v, Q=str(Fr(Q3(v), 3)), Y=str(Fr(Y6(v), 6)), T3=str(Fr(T2(v), 2)),
                     hub=hub(v), f=f, ring=rg))

say("\n=== A2. the 12 neutral roots: lines (meetings) by kind ===")
neutral_rows = []
for v in sorted(NEUTRAL, key=lambda v: (place_pair(v), T2(v))):
    L = lines(v)
    kinds = Counter(tuple(sorted((kind(a), kind(b)))) for a, b in L)
    # which matter sectors does it join (matter+ with matter+)
    joins = Counter()
    for a, b in L:
        if a in Mpset and b in Mpset:
            joins[(name(a), copy_of(a), name(b), copy_of(b))] += 1
    sect = Counter(SECTOR[k[0]] for k in joins for _ in range(joins[k]))
    f, rg = FR[v]
    used_by = [(X, sd) for X in LEFT for sd, r in SIDE_ROOT[X].items() if r == v]
    say(f"  pair {place_pair(v)} T3={weak_sign(v)} hub={hub(v)} f={f} ring={rg}: {len(L)} lines; kinds {dict(kinds)}")
    say(f"     matter+ lines by sector {dict(sect)}; is the join root of {used_by}")
    neutral_rows.append(dict(pair=place_pair(v), T3=str(weak_sign(v)), root=v, hub=hub(v), f=f, ring=rg,
                             n_lines=len(L), kinds={'|'.join(k): n for k, n in kinds.items()},
                             sectors=dict(sect), join_of=[(X, list(sd)) for X, sd in used_by]))
allk = set(json.dumps(r['kinds'], sort_keys=True) for r in neutral_rows)
say("the 12 neutral roots have the same line kinds:", len(allk) == 1)

say("\n=== A3. per sector X and side (i, j): the root carrying the mass hop ===")
say("X | side | root's pair, T3 | F = f(root) | F_X(i,j) of run 1778 = K_X + g_i + g_j | ring | at rest")
g = {1: 0, 2: -1, 3: -2, 4: -3}; K = {'u': 2, 'nu': 2, 'd': 4, 'e': 4}
sector_rows = []
for X in LEFT:
    for sd, r in SIDE_ROOT[X].items():
        f, rg = FR[r]
        F1778 = K[X] + g[sd[0]] + g[sd[1]]
        say(f"  {X:3s} {sd} | {place_pair(r)}, T3={weak_sign(r)} | {f} | {F1778} | {rg} | {f == 0}")
        assert f == F1778
        sector_rows.append(dict(X=X, side=list(sd), pair=place_pair(r), T3=str(weak_sign(r)), F=f, ring=rg))
say("check passed: f(join root) = K_X + g_i + g_j for every sector and side (linearity).")

# ---------------- all 256 orders: per side, F and ring for up and down (the 3-copy triangle)
say("\n=== A4. over the 256 orders: (F_u, ring_u ; F_d, ring_d) on sides (12),(13),(23) ===")
classes = Counter(); per_order = []
for s in ALL_SIGNS:
    o = order_from_orient(s)
    vs = [SIDE_ROOT[X][sd] for X in ('u', 'd') for sd in SIDES + [(1, 4), (2, 4), (3, 4)]]
    fr = frames_and_rings(o, vs)
    key = (tuple(fr[SIDE_ROOT['u'][sd]][0] for sd in SIDES), tuple(fr[SIDE_ROOT['u'][sd]][1] for sd in SIDES),
           tuple(fr[SIDE_ROOT['d'][sd]][0] for sd in SIDES), tuple(fr[SIDE_ROOT['d'][sd]][1] for sd in SIDES))
    classes[key] += 1
    per_order.append(dict(signs=s, Fu=key[0], ru=key[1], Fd=key[2], rd=key[3]))
say("distinct (F_u, ring_u, F_d, ring_d) patterns:", len(classes))
for k, n in sorted(classes.items()):
    say("  ", k, "x", n)
rest_counts = Counter((sum(1 for x in p['Fu'] if x == 0), sum(1 for x in p['Fd'] if x == 0)) for p in per_order)
say("orders by (number of up sides at rest, number of down sides at rest):", dict(rest_counts))

json.dump(dict(hub_signs=hs, higgs=rows, neutral=neutral_rows, sectors=sector_rows,
               orders=[dict(signs=p['signs'], Fu=p['Fu'], ru=p['ru'], Fd=p['Fd'], rd=p['rd']) for p in per_order]),
          open('<local-path>', 'w'), indent=1, default=str)
open('<local-path>', 'w').write("\n".join(out) + "\n")
