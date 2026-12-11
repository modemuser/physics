"""run1376 extra (written after the first look at Form D, and said so in lab_notes): the longest even runs of the hub's
level h and of the day's shift beta over slabs, and the staircase h = 1,2,3,4,5 over slabs 4..8 with and without the chain step."""
import sys, json
from collections import Counter
sys.path.insert(0, '.')
import numpy as np
from tower import e8, standard_model as sm
R = e8.ROOTS; IDX = e8.INDEX; P = e8.pair
rows = {r['i']: r for r in sm.page_data()['rows']}
res = json.load(open('sims/run1376/results.json'))
h = tuple(res['form_D']['hub_direction_h']); beta = tuple(res['form_D']['beta'])
SL = {n: [IDX[v] for v in e8.slab(n)] for n in range(1, 9)}
def val(vec): return {i: P(vec, R[i]) for i in range(240)}
out = {}
for lab, vec in (("h", h), ("beta", beta)):
    V = val(vec); best = {}
    for d in range(-6, 7):
        longest = (0, None, 0)
        for s in range(1, 9):
            # ways of runs starting at slab s with step d, extended as far as possible
            ways = Counter(V[i] for i in SL[s])
            n = s; 
            while n < 8:
                nxt = Counter(V[i] for i in SL[n + 1])
                w2 = {k: ways[k - d] * c for k, c in nxt.items() if ways.get(k - d, 0)}
                if not w2: break
                ways = Counter(w2); n += 1
            L = n - s + 1
            if L > longest[0]: longest = (L, (s, n), int(sum(ways.values())))
        best[d] = {"longest_run_slabs": longest[0], "from_to": longest[1], "number_of_choices": longest[2]}
    out[lab] = best
    out[lab + "_longest_overall"] = max(v["longest_run_slabs"] for v in best.values())
# the staircase on h: slabs 4..8 levels 1,2,3,4,5 (and the mirror -1..-5)
stairs = {}
for sign in (1, -1):
    sel = [[i for i in SL[n] if P(h, R[i]) == sign * (n - 3) and True] for n in range(4, 9)]
    sel[4] = [i for i in SL[8] if P(h, R[i]) == sign * 5]
    stairs[sign] = sel
out["staircase_h_slabs_4_to_8_sizes"] = {str(s): [len(x) for x in sel] for s, sel in stairs.items()}
tot = 1
for x in stairs[1]: tot *= len(x)
out["staircase_choices_per_sign"] = tot
# with the chain step (pair = 1) between consecutive picks
def count_chain(sel):
    ways = {i: 1 for i in sel[0]}
    for k in range(1, 5):
        ways = {j: sum(c for i, c in ways.items() if P(R[i], R[j]) == 1) for j in sel[k]}
        ways = {j: c for j, c in ways.items() if c}
    return ways
for s, sel in stairs.items():
    w = count_chain(sel)
    out["staircase_with_chain_step_sign_%d" % s] = {"chains": int(sum(w.values())), "ends": len(w),
        "ends_named": [{"name": rows[j]['name'][:70], "mem": rows[j]['mem'], "cp": rows[j]['cp'], "ways": int(c)} for j, c in sorted(w.items(), key=lambda kv: -kv[1])][:12]}
# levels of the staircase's slab-8 roots: what are they
S8 = stairs[1][4]
out["staircase_roof_roots_kinds"] = dict(Counter(rows[i]['g'] for i in S8))
out["staircase_roof_roots_members"] = {str(k): v for k, v in Counter((rows[i]['mem'], str(tuple(rows[i]['cp']) if rows[i]['cp'] else None)) for i in S8).items()}
json.dump(out, open('sims/run1376/results_extra.json', 'w'), indent=1, default=int)
print(json.dumps(out)[:3500])
