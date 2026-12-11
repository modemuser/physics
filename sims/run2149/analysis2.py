"""run2149, second script (same round, no new question): (1) how the rings inside one (sigma, f) class are related;
(2) the square-of-a-sum test without the trivial zeros; (3) the random gas on two more seeds."""
import json, math, os, sys
from collections import Counter
from fractions import Fraction as Fr
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.argv = [os.path.join(HERE, "run.py")]
import importlib.util
src = open(os.path.join(HERE, "run.py")).read()
# reuse run.py's tables only (everything before LEG 2), without rewriting its outputs
head = src.split("# ---- R2: the radar reading")[0].replace("def stage(name, summary):", "def stage(name, summary):\n    return\ndef _stage_unused(name, summary):")
ns = {"__file__": os.path.join(HERE, "run.py"), "__name__": "run2149_tables"}
exec(compile(head, "run_head", "exec"), ns)
N, CLS, CID, RING2, PARTS, G = ns["N"], ns["CLS"], ns["CID"], ns["RING2"], ns["PARTS"], ns["G"]
out = {}
# (1) for two rings of a class: is ring B's period-3 part +-p3(+-t + s) and its period-5 part +-p5(+-k t + s), k = 1, 2?
def variants(seq, n, ks):
    v = {}
    for sgn in (1, -1):
        for k in ks:
            for s in range(n):
                v[(sgn, k, s)] = tuple(sgn * seq[(k * t + s) % n] for t in range(n))
    return v
rows = []
for ci, c in enumerate(CLS):
    mem = [a for a in range(N) if CID[a] == ci]
    rings = sorted({int(RING2[a]) for a in mem})
    if len(rings) < 2 or c[0] < 0 or c[1] < 0:
        continue
    for i in range(len(rings)):
        for j in range(i + 1, len(rings)):
            A = [a for a in mem if RING2[a] == rings[i]]
            B = [a for a in mem if RING2[a] == rings[j]]
            a = A[0]
            v3 = variants(PARTS[a][2], 3, (1, 2))
            v5 = variants(PARTS[a][3], 5, (1, 2, 3, 4))
            hits = set()
            for b in B:
                h3 = {(k[0], k[1]) for k, v in v3.items() if v == PARTS[b][2]}
                h5 = {(k[0], k[1]) for k, v in v5.items() if v == PARTS[b][3]}
                for x in h3:
                    for y in h5:
                        hits.add((x, y))
            rows.append(dict(cls=c, ring_sizes=(len(A), len(B)),
                             relations_sign_and_time_factor_p3_then_p5=sorted(hits)[:8], related=bool(hits)))
out["rings_in_one_class"] = rows
# (2) the square of a sum, zeros left out
res = json.load(open(os.path.join(HERE, "results.json")))
PF = {}
for r in res["leg2"]["R0"]["rows"]:
    for par, key in ((0, "P_fire_even_tick"), (1, "P_fire_odd_tick")):
        PF[(tuple(r["X"]), tuple(r["Y"]), par)] = Fr(r[key])
fit = tot = 0
ex = []
for (x, y, par), p in PF.items():
    if x >= y or p == 0:
        continue
    tot += 1
    a, b = float(PF[(x, x, par)]), float(PF[(y, y, par)])
    c = [(math.sqrt(a) / 2 + s * math.sqrt(b) / 2) ** 2 for s in (1, -1)]
    if any(abs(float(p) - v) < 1e-12 for v in c):
        fit += 1
        ex.append((x, y, par, str(p)))
out["square_of_a_sum_nonzero_pairs"] = dict(pairs=tot, fitting=fit, examples=ex[:10])
# product of the two bit shares alone: P / (omega_X omega_Y / 2) = 1 - m_X m_Y / (omega_X omega_Y)
# (3) more seeds of the gas
head2 = "def gas" + src.split("\ndef gas")[1].split("gmeet, grel, gmulti")[0]
ns2 = dict(ns)
exec(compile(head2, "gas", "exec"), ns2)
PFc = {}
for r in res["leg2"]["R0"]["rows"]:
    x, y = CLS.index(tuple(r["X"])), CLS.index(tuple(r["Y"]))
    PFc[(x, y, 0)], PFc[(x, y, 1)] = float(Fr(r["P_fire_even_tick"])), float(Fr(r["P_fire_odd_tick"]))
gs = []
for seed, L, n in ((1, 24, 72), (2, 24, 72), (3, 48, 72)):
    meet, rel, multi = ns2["gas"](L, n, 40000, seed)
    e = sum(PFc[k] * sum(c.values()) for k, c in meet.items())
    v = sum(PFc[k] * (1 - PFc[k]) * sum(c.values()) for k, c in meet.items())
    o = sum(c.get(1, 0) for c in meet.values())
    gs.append(dict(seed=seed, torus=L, chronons=n, meetings=sum(sum(c.values()) for c in meet.values()), fires=o, expected_uniform_hidden=round(e, 1),
                   sigma=round(math.sqrt(v), 1), excess_percent=round(100 * (o / e - 1), 2),
                   by_relative_drift={d: round(100 * c.get(1, 0) / sum(c.values()), 2) for d, c in sorted(rel.items())}))
out["gas_more_seeds"] = gs
json.dump(out, open(os.path.join(HERE, "results2.json"), "w"), indent=1, default=str)
print(json.dumps(out, indent=1, default=str))
