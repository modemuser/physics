"""run2133: how often do seeded body members meet outside their body; what do X2 bodies cycle through."""
import json, numpy as np
from net import grow, P, ROOTS
out = {}
for rule, roots, nb, mx, mt in (('X1', 8, 4, 14000, 60), ('X2', 32, 16, 14000, 220)):
    for seed in (1, 2, 3):
        G = grow(rule, roots, nb, seed, mx, mt, f'bodycheck_{rule}_{seed}')
        mem = {c: k for k, ms in enumerate(G['bodies']) for c in ms}
        inside = outside = 0
        for (t, e, a, b, la, lb, p) in G['log']:
            for x, y in ((a, b), (b, a)):
                if x in mem:
                    if mem.get(y) == mem[x]: inside += 1
                    else: outside += 1
        T = G['per_tick'][-1]['t']
        nmem = sum(len(m) for m in G['bodies'])
        # X2: the roots a body visits, and the rank of its span
        spans = []
        if rule == 'X2':
            for ms in G['bodies']:
                R = np.array([ROOTS[G['root'][c]] for c in ms])
                spans.append(int(np.linalg.matrix_rank(R)))
        out[f'{rule}_s{seed}'] = dict(ticks=T, members=nmem, inside_incidences=inside, outside_incidences=outside,
                                      member_meetings_per_tick=(inside + outside) / (nmem * T), final_body_spans=spans)
        print(rule, seed, out[f'{rule}_s{seed}'])
# a seeded body under X2 alone: the cycle of its four roots
from net import find_body, REFL, NEG
rng = np.random.default_rng(7)
cyc = []
for trial in range(200):
    rs = find_body(rng)
    seen = {}
    t = 0
    pm = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    stuck = False
    while True:
        key = tuple(rs)
        if key in seen: break
        seen[key] = t
        ok = [q for q in range(3) if all(abs(P[rs[i], rs[j]]) == 1 for (i, j) in pm[q])]
        if not ok: stuck = True; break
        (i1, j1), (i2, j2) = pm[ok[0]]
        new = list(rs)
        for i, j in ((i1, j1), (i2, j2)):
            new[i], new[j] = int(REFL[rs[i], rs[j]]), int(REFL[rs[j], rs[i]])
        rs = new; t += 1
    cyc.append(dict(stuck=stuck, steps=t))
st = sum(c['stuck'] for c in cyc)
out['lone_X2_body_first_matching_rule'] = dict(trials=200, stuck=st, mean_steps=float(np.mean([c['steps'] for c in cyc])))
print(out['lone_X2_body_first_matching_rule'])
json.dump(out, open('bodycheck.json', 'w'), indent=1)
