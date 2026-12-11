"""Run 1354: where the projector aims: how many place rules; the uniqueness of the first moment;
the kept quantity for the aligned frames. Exact."""
import json, sys, os
from fractions import Fraction as F
from itertools import product
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", ".."))
from tower import e8, wires
R = e8.ROOTS; RHO = e8.RHO
out = {}
sq4, frames = wires.all_frames()
# 1. per frame: the roots pairing +-1 with every doubled wire (a half with every true wire)
per = []; byroot = {}
for fr in frames:
    hs = [r for r in R if all(abs(e8.pair(r, u)) == 1 for u in fr)]
    per.append(len(hs))
    for r in hs: byroot[r] = byroot.get(r, 0) + 1
out["frames"] = len(frames)
out["rule_roots_per_frame"] = sorted(set(per))
out["frames_per_rule_root"] = sorted(set(byroot.values()))
out["pairs_frame_and_rule_root"] = sum(per)
# and the two-wire roots of each frame
out["two_wire_roots_per_frame"] = sorted({sum(1 for r in R if sum(1 for u in fr if e8.pair(r, u) != 0) == 2) for fr in frames})
# 2. uniqueness: the roots pairing to nought with rho, their span, and what pairs to nought with all
perp = [r for r in R if e8.pair(r, RHO) == 0]
def rank(M):
    M = [[F(x) for x in r] for r in M]; rk = 0
    for c in range(len(M[0])):
        p = next((r for r in range(rk, len(M)) if M[r][c] != 0), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]
        for r in range(len(M)):
            if r != rk and M[r][c] != 0:
                f = M[r][c] / M[rk][c]; M[r] = [a - f * b for a, b in zip(M[r], M[rk])]
        rk += 1
    return rk
out["roots_pairing_nought_with_rho"] = len(perp)
out["their_span"] = rank([list(r) for r in perp])
# vectors x with pair(x, r) = 0 for all r in perp: kernel of the 126 x 8 table (E8 r)
rows = [[sum(e8.CARTAN[i][j] * r[j] for j in range(8)) for i in range(8)] for r in perp]
out["vectors_pairing_nought_with_all_of_them_dim"] = 8 - rank(rows)
out["rho_is_one"] = all(sum(row[i] * RHO[i] for i in range(8)) == 0 for row in rows)
# seven of them that already do it (for the Lean file)
pick = []
for r in sorted(perp, key=lambda v: (sum(abs(a) for a in v), v)):
    if any(a < 0 for a in r): continue
    if rank([list(p) for p in pick] + [list(r)]) > len(pick): pick.append(r)
    if len(pick) == 7: break
out["seven_roots_spanning"] = pick
# 3. the aligned frames: the kept quantity in ceilings for each rule root
al = [fr for fr in frames if wires.aligned(fr)]
out["aligned_frames"] = len(al)
forms = []
for fr in al:
    hs = [r for r in R if all(abs(e8.pair(r, u)) == 1 for u in fr)]
    fs = sorted({tuple(sum(e8.CARTAN[i][j] * r[j] for j in range(8)) for i in range(8)) for r in hs},
                key=lambda f: (sum(abs(a) for a in f), f))
    forms.append({"frame_has_bourbaki_rho": RHO in hs, "rule_roots": len(hs),
                  "simplest_kept_forms_on_ceilings": fs[:6],
                  "how_many_use_two_ceilings_or_fewer": sum(1 for f in fs if sum(1 for a in f if a) <= 2)})
out["aligned"] = forms
json.dump(out, open(os.path.join(os.path.dirname(__file__), "results.json"), "w"), indent=1, default=str)
for k_, v in out.items(): print(k_, ":", v)
