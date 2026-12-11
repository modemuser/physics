"""Run 2241, second round: the family turn's fixed set (E6) and rule R: matter = what the turn of three moves.
Exact integers and Fractions on src/python/physics/ only. Reading B unless said; reading A through run 1937's gN."""
import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import combinations, product
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from physics.e8 import ROOTS, act, inner, labels_p, neg                  # noqa: E402
from physics.labels import old_label, tick_frame_label, copy_of          # noqa: E402
from physics import tick                                                 # noqa: E402

OUT = {}
RSET = set(ROOTS)
add = lambda *v: tuple(sum(x) for x in zip(*v))
ZERO = (0,) * 8
OL = {r: old_label(r) for r in ROOTS}
copy = {r: copy_of(r) for r in ROOTS}
gN = np.array(json.load(open(ROOT / "sims/run1937/results.json"))["gN_matrix"], dtype=np.int64)
gNi = np.round(np.linalg.inv(gN)).astype(np.int64)
assert (gN @ gNi == np.eye(8, dtype=np.int64)).all()
SMK = {r: tick_frame_label(act(gNi, r)).kind for r in ROOTS}     # SM multiplet name of a B root (A's naming)
P = tick.turn_of_three()
say = print

# Q1: P-fixed roots = roots orthogonal to alpha_7, alpha_8; closed; contents
fixed = [r for r in ROOTS if act(P, r) == r]
perp78 = [r for r in ROOTS if labels_p(r)[6] == 0 and labels_p(r)[7] == 0]
OUT["Q1_P_fixed_eq_perp_alpha7_alpha8"] = set(fixed) == set(perp78)
OUT["Q1_P_fixed_count"] = len(fixed)
fs = set(fixed)
OUT["Q1_fixed_closed"] = all((add(a, b) in fs) for a in fixed for b in fixed if add(a, b) in RSET)
A2 = [r for r in ROOTS if all(r[i] == 0 for i in range(6))]            # roots on nodes 7, 8 only
OUT["Q1_A2_family_roots"] = len(A2)
# SU(3)_fam classes of the rest by the weight (p7, p8)
THREE = {(1, 0), (-1, 1), (0, -1)}
rest = [r for r in ROOTS if r not in fs and r not in set(A2)]
w78 = lambda r: (labels_p(r)[6], labels_p(r)[7])
in3 = [r for r in rest if w78(r) in THREE]
in3b = [r for r in rest if tuple(-x for x in w78(r)) in THREE]
OUT["Q1_rest_split"] = (len(rest), len(in3), len(in3b))
S_R = in3 if any(copy[r] == 1 for r in in3) else in3b
OUT["Q1_S_R_size"] = len(S_R)
OUT["Q1_S_R_contents_B"] = dict(Counter(("copy%d" % copy[r]) if copy[r] else OL[r].kind for r in S_R))
OUT["Q1_one_of_each_pair"] = all(neg(r) not in set(S_R) for r in S_R)
OUT["Q1_fixed_contents_B"] = dict(Counter(("copy%d" % copy[r]) if copy[r] else OL[r].kind for r in fixed))
say("Q1:", {k: OUT[k] for k in OUT})

# Q2: SM index and anomaly sums on S_R
mult = {"Q": 6, "u^c": 3, "d^c": 3, "L": 2, "e^c": 1}
conj = {"Q": "Qbar", "u^c": "ubar(u)", "d^c": "dbar", "L": "Lbar", "e^c": "ebar"}
kc = Counter(SMK[r] for r in S_R)
OUT["Q2_SM_kinds_in_S_R"] = dict(kc)
OUT["Q2_SM_index"] = {k: Fr(kc[k] - kc[conj[k]], mult[k]) for k in mult}
say("Q2: SM kinds", dict(kc))
say("Q2: SM index (net multiplets)", {k: str(v) for k, v in OUT["Q2_SM_index"].items()})


def anomalies(S):
    out = Counter()
    for r in S:
        a = act(gNi, r)
        L = tick_frame_label(a)
        Y = L.Y
        from physics.labels import _y, CS5
        y = _y(a, CS5)
        c1 = y[0] - sum(y[:3]) / 3                   # one colour Cartan direction
        t = 2 * L.T3
        out["SU3^3"] += c1 ** 3
        out["SU3^2 Y"] += c1 ** 2 * Y
        out["SU2^2 Y"] += t ** 2 * Y
        out["Y^3"] += Y ** 3
        out["Y"] += Y
        out["doublet comps"] += 1 if t != 0 else 0
    out["Witten (doublets mod 2)"] = Fr(out["doublet comps"], 2) % 2
    return {k: str(v) for k, v in out.items()}


OUT["Q2_anomalies_S_R"] = anomalies(S_R)
OUT["Q2_anomalies_Mplus"] = anomalies([r for r in ROOTS if (copy[r] or 0) > 0])
say("Q2: anomalies on S_R", OUT["Q2_anomalies_S_R"])

# SM weight for pairing (B): colour (p1, p3), 2T3, 6Y
wB = lambda r: (labels_p(r)[0], labels_p(r)[2], labels_p(r)[1], 6 * r[4] - 5 * r[3])
isSMneutral = lambda r: wB(r) == (0, 0, 0, 0)

# Q3: SM-invariant pairs inside S_R and the roots c joining them
pairs = [(a, b) for a, b in combinations(S_R, 2) if add(wB(a), wB(b)) == (0, 0, 0, 0)]
OUT["Q3_invariant_pairs"] = dict(Counter(tuple(sorted((SMK[a], SMK[b]))) for a, b in pairs))
OUT["Q3_invariant_pairs"] = {"|".join(k): v for k, v in OUT["Q3_invariant_pairs"].items()}
joinedby = Counter()
unjoined = Counter()
details = []
for a, b in pairs:
    c = neg(add(a, b))
    k = tuple(sorted((SMK[a], SMK[b])))
    if c in RSET:
        joinedby[("|".join(k), "c in S_R" if c in set(S_R) else ("c fixed by P" if c in fs else "c elsewhere"),
                  "c SM-neutral" if isSMneutral(c) else "c charged", OL[c].kind)] += 1
    else:
        unjoined["|".join(k)] += 1
OUT["Q3_joins"] = {" / ".join(k): v for k, v in joinedby.items()}
OUT["Q3_pairs_with_no_joining_root"] = dict(unjoined)
say("Q3: invariant pairs in S_R", OUT["Q3_invariant_pairs"])
say("Q3: joined by", OUT["Q3_joins"])
say("Q3: pairs not joined by one root", OUT["Q3_pairs_with_no_joining_root"])
# the SM-neutral roots in S_R
s_neutral = [r for r in S_R if isSMneutral(r)]
OUT["Q3_SM_neutral_roots_in_S_R"] = [(list(r), OL[r].kind, copy[r]) for r in s_neutral]
# are they CRY-216's carriers between copy 4 and copies 1-3?
C4 = [r for r in ROOTS if copy[r] == 4]
carrier_into = {}
for j in (1, 2, 3):
    Cj = [r for r in ROOTS if copy[r] == j]
    for c in ROOTS:
        if all(add(v, c) in set(C4) for v in Cj):
            carrier_into[j] = c
OUT["Q3_carriers_copy_j_to_copy4"] = {j: list(c) for j, c in carrier_into.items()}
OUT["Q3_neutral_roots_are_carriers_pm"] = sorted(
    ("+" if r in carrier_into.values() else "-" if neg(r) in carrier_into.values() else "no") for r in s_neutral)
say("Q3: SM-neutral roots of S_R:", OUT["Q3_SM_neutral_roots_in_S_R"], OUT["Q3_neutral_roots_are_carriers_pm"])

# Q4: Yukawa joins of the three generations in S_R and where the Higgs-shaped roots sit
higgsN = [r for r in ROOTS if OL[r].kind == "Higgs_10_6" and OL[r].charge == 0]
OUT["Q4_neutral_higgs_in_S_R_or_opposite"] = dict(Counter(
    "in S_R" if h in set(S_R) else "opposite in S_R" if neg(h) in set(S_R) else "elsewhere" for h in higgsN))
# triples gen-member + gen-member + c = 0 with c in S_R or -S_R (generation Yukawas through the 27s)
gens = [r for r in S_R if copy[r] in (1, 2, 3)]
yk = Counter()
for a, b in combinations(gens, 2):
    c = neg(add(a, b))
    if c in RSET:
        yk[("c in S_R" if c in set(S_R) else "-c in S_R" if neg(c) in set(S_R) else "c elsewhere", OL[c].kind,
            str(OL[c].charge))] += 1
OUT["Q4_generation_pairs_joined_by_root"] = {" / ".join(k): v for k, v in yk.items()}
say("Q4: generation pairs joined by a root:", OUT["Q4_generation_pairs_joined_by_root"])
# under R the fourth copy is carriers: any triple (copy4, copy4, c) or (copy4, gen, c) with c a root?
y4 = Counter()
for a in C4:
    for b in S_R:
        c = neg(add(a, b))
        if c in RSET:
            y4[(SMK[b] if copy[b] is None else "gen", "c in S_R" if c in set(S_R) else "-c in S_R" if neg(c) in set(S_R) else "c in E6/A2")] += 1
OUT["Q4_copy4_with_S_R_root_sums"] = {" / ".join(k): v for k, v in y4.items()}
say("Q4: copy-4 root + S_R root = minus a root:", OUT["Q4_copy4_with_S_R_root_sums"])

# Q5: reading A view of S_R and of the P-fixed set
def placeA(r):
    a = act(gNi, r)
    L = tick_frame_label(a)
    g = L.generation
    return (L.kind, g[0] if g else None, (g[1] if g and g[0] != "r" else (g[1], g[2]) if g else None),
            (g[2] if g and g[0] != "r" else None))


pa = Counter()
for r in S_R:
    k, t, p, s = placeA(r)
    pa[(k, str(t), str(p), str(s))] += 1
OUT["Q5_S_R_in_A"] = {" ".join(k): v for k, v in sorted(pa.items())}
pf = Counter()
for r in fixed:
    k, t, p, s = placeA(r)
    pf[(k, str(t), str(p), str(s))] += 1
OUT["Q5_fixed_in_A"] = {" ".join(k): v for k, v in sorted(pf.items())}
say("Q5: S_R in reading A (kind, type, place, sign):")
for k, v in OUT["Q5_S_R_in_A"].items():
    say("    ", k, v)
say("Q5: P-fixed in reading A:")
for k, v in OUT["Q5_fixed_in_A"].items():
    say("    ", k, v)


# Q3b: do the SM-neutral amounts pair off ALL the vector-like extras? structural rank of the dbar x d^c and
# Lbar x L join tables with amounts on the six SM-neutral roots of S_R (random integers, exact rank by sympy)
import random
import sympy as sp
random.seed(2241)
amt = {r: random.randint(2, 10**6) * random.choice((1, -1)) for r in s_neutral}
OUT["Q3b"] = {}
for bar, kind in (("dbar", "d^c"), ("Lbar", "L")):
    rows = [r for r in S_R if SMK[r] == bar]
    cols = [r for r in S_R if SMK[r] == kind]
    M = sp.zeros(len(rows), len(cols))
    for i, a in enumerate(rows):
        for j, b in enumerate(cols):
            c = neg(add(a, b))
            if c in amt:
                M[i, j] = amt[c]
    rk = M.rank()
    left = [b for j, b in enumerate(cols)]
    OUT["Q3b"][bar] = dict(rows=len(rows), cols=len(cols), rank=rk,
                           chiral_left=len(cols) - rk)
    say("Q3b:", bar, "x", kind, "table", len(rows), "x", len(cols), "rank", rk, "-> chiral", kind, "left:", len(cols) - rk)
# which amounts are needed: rank with the three carriers only / the three nu^c only
for name, keep in (("carriers only", lambda r: OL[r].kind == "room_carrier"), ("nu^c only", lambda r: OL[r].kind == "nu^c")):
    for bar, kind in (("dbar", "d^c"), ("Lbar", "L")):
        rows = [r for r in S_R if SMK[r] == bar]; cols = [r for r in S_R if SMK[r] == kind]
        M = sp.zeros(len(rows), len(cols))
        for i, a in enumerate(rows):
            for j, b in enumerate(cols):
                c = neg(add(a, b))
                if c in amt and keep(c):
                    M[i, j] = amt[c]
        OUT["Q3b"][f"{bar} {name}"] = M.rank()
        say("Q3b:", bar, name, "rank", M.rank())
json.dump(OUT, open(Path(__file__).parent / "results2.json", "w"), indent=1, default=str)
