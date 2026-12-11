"""run2145, second script (same round, no new question): full tallies that run.py only sampled.  Imports run.py's tables."""
import json, os, sys, math
from collections import Counter, defaultdict
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.argv = [sys.argv[0]]
import importlib.util
src = open(os.path.join(HERE, "run.py")).read().split("# ---------------------------------------------------------------------------------------------- Part 2: with the hop")[0]
ns = {"__file__": os.path.join(HERE, "run.py"), "__name__": "run_tables"}
src = src.replace("def stage(name, summary):", "def stage(name, summary):\n    return\ndef _stage_unused(name, summary):")
exec(compile(src, "run.py(part)", "exec"), ns)
g = type("G", (), ns)
N, SIG, PURE, FSUM, CNT, KIND, KIND0, WPOW, BIT, REFL, TH, NEG = g.N, g.SIG, g.PURE, g.FSUM, g.CNT, g.KIND, g.KIND0, g.WPOW, g.BIT, g.REFL, g.TH, g.NEG
out = {}
# 1. best reflections by the class of c
cl = defaultdict(Counter)
for b in g.best:
    cl[(b["sigma"], b["pure"], tuple(b["counts"]))][b["nonpure_resting_to_pure"]] += 1
out["one_reflection_by_class_of_c"] = {str(k): dict(v) for k, v in sorted(cl.items())}
byp = Counter((b["nonpure_resting_to_pure"], json.dumps(b["by_period"], sort_keys=True)) for b in g.best)
out["one_reflection_split_by_period"] = {str(k): v for k, v in sorted(byp.items())}
# 2. held ladder: period in days of every ordered pair (same pair at the same phase of the day)
days = Counter()
for (L, nf), n in g.cyc.items():
    days[math.lcm(L, 30) // 30] += n * L
out["held_period_in_days_all_57600_ordered_pairs"] = dict(sorted(days.items()))
assert sum(days.values()) == N * N
# 3. held ladder of resting opposite pairs: reflections before the first light rung and the first pure rung
first = dict(light=Counter(), pure3=Counter(), pure5=Counter())
tick_first = dict(light=Counter(), pure3=Counter(), pure5=Counter())
light_lines = []
for a in g.rest_lines:
    if PURE[a]:
        continue
    for start in (a, int(NEG[a])):
        pass
    seq0, fires, period = g.held_ladder(a, int(NEG[a]))
    got = {}
    nref = 0
    for t, p in enumerate(seq0):
        if t in fires:
            nref += 1
        for name, per in (("light", 2), ("pure3", 3), ("pure5", 5)):
            if PURE[p[0]] == per and name not in got:
                got[name] = (nref, t)
    for name in first:
        first[name][got[name][0] if name in got else "never"] += 1
        tick_first[name][got[name][1] if name in got else "never"] += 1
    if "light" in got:
        light_lines.append(dict(start=KIND[a], counts=list(CNT[a]), daysum=int(FSUM[a]), reflections=got["light"][0], tick=got["light"][1]))
out["held_resting_nonpure_50_lines_reflections_before_first"] = {k: {str(a): b for a, b in sorted(v.items(), key=str)} for k, v in first.items()}
out["held_resting_lines_reaching_light"] = light_lines
pure_start = Counter()
for a in g.rest_lines:
    if PURE[a]:
        s = g.opp[a]
        pure_start[(int(PURE[a]), s["reflections_per_period"], str(s["pure_rungs"]))] += 1
out["held_pure_resting_13_lines"] = {str(k): v for k, v in pure_start.items()}
# 4. one bit-passing meeting, every ordered pair and phase: what comes out, in full
A, B = np.meshgrid(np.arange(N), np.arange(N), indexing="ij"); A, B = A.ravel(), B.ravel()
pure_out = defaultdict(Counter); f_step = Counter(); cls_out = defaultdict(set); kinds_out = defaultdict(set); fmax = defaultdict(Counter)
for t0 in range(30):
    w, wi = WPOW[t0], WPOW[(-t0) % 30]
    ca, cb = w[A], w[B]
    fire = (BIT[ca] + BIT[cb] == 0) & (np.abs(BIT[ca]) == 1) & (A != B)
    i = np.nonzero(fire)[0]
    a0, b0 = A[i], B[i]
    a1, b1 = wi[REFL[TH, ca[i]]], wi[REFL[TH, cb[i]]]
    for x0, y0, x1, y1 in zip(a0.tolist(), b0.tolist(), a1.tolist(), b1.tolist()):
        s = (int(SIG[x0]), int(SIG[y0]))
        d = abs(s[0] - s[1])
        po = tuple(sorted((int(PURE[x1]), int(PURE[y1]))))
        if po != (0, 0):
            pure_out[s][po] += 1
        f_step[abs(int(FSUM[x1]) - int(FSUM[x0]))] += 1
        cls_out[d].add(tuple(sorted((CNT[x1], CNT[y1]))))
        kinds_out[d].add(tuple(sorted((KIND0[x1].lstrip("-"), KIND0[y1].lstrip("-")))))
        fmax[d][max(abs(int(FSUM[x1])), abs(int(FSUM[y1])))] += 1
out["one_meeting_pure_roots_out_by_sigma_in"] = {str(k): {str(a): b for a, b in v.items()} for k, v in sorted(pure_out.items())}
out["one_meeting_daysum_step"] = dict(f_step)
out["one_meeting_count_class_pairs_out_by_rel_drift"] = {str(d): len(v) for d, v in sorted(cls_out.items())}
allc = set().union(*cls_out.values())
out["count_class_pairs_only_at"] = {str(d): sorted(str(x) for x in v if not any(x in cls_out[e] for e in cls_out if e < d)) for d, v in sorted(cls_out.items())}
out["kind_pairs_out_by_rel_drift"] = {str(d): len(v) for d, v in sorted(kinds_out.items())}
out["kind_pairs_first_appearing_at_rel_drift"] = {str(d): sorted(" + ".join(x) for x in v if not any(x in kinds_out[e] for e in kinds_out if e < d)) for d, v in sorted(kinds_out.items()) if d > 0}
out["max_abs_daysum_out_by_rel_drift"] = {str(d): dict(sorted(v.items())) for d, v in sorted(fmax.items())}
json.dump(out, open(os.path.join(HERE, "results2.json"), "w"), indent=1)
print(json.dumps(out, indent=0))
