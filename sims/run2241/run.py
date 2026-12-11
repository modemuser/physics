"""Run 2241: the fourth sixteen against the Higgs exclusion (C-01). Exact integers and Fractions on src/python/physics/ only.

Reading B = old labels (physics.labels.old_label); reading A = tick's-frame labels (physics.labels.tick_frame_label),
carried onto B by run 1937's element gN (old_label(gN a) agrees with tick_frame_label(a) on all 240 roots).
"""
import json
import sys
from collections import Counter, defaultdict
from fractions import Fraction as Fr
from itertools import combinations, product
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from physics.e8 import ROOTS, S, act, inner, labels_p, neg            # noqa: E402
from physics.labels import old_label, tick_frame_label, copy_of, _y, CS5, CSB5  # noqa: E402
from physics import tick                                              # noqa: E402

OUT = {}
RSET = set(ROOTS)
add = lambda a, b: tuple(x + y for x, y in zip(a, b))
OL = {r: old_label(r) for r in ROOTS}
TL = {r: tick_frame_label(r) for r in ROOTS}


def say(*a):
    print(*a)


# ---------------- SM weights ----------------
def wB(r):
    p = labels_p(r)
    return (p[0], p[2], p[1], 6 * r[4] - 5 * r[3])          # colour (p1, p3), 2T3, 6Y


def wA(r):
    y = _y(r, CS5)
    m = sum(y[:3]) / 3
    return tuple(y[i] - m for i in range(3)) + ((y[3] - y[4]), sum(a * b for a, b in zip(y, (2, 2, 2, -3, -3))))


negw = lambda w: tuple(-x for x in w)

# sanity: the two weights agree through gN (colour as pairs differ in basis, so compare T3, Y only)
gN = np.array(json.load(open(ROOT / "sims/run1937/results.json"))["gN_matrix"], dtype=np.int64)
assert all(act(gN, r) in RSET for r in ROOTS)
assert all(OL[act(gN, a)].T3 == TL[a].T3 and OL[act(gN, a)].Y == TL[a].Y for a in ROOTS)

# ---------------- reading B: M+ ----------------
MP = [r for r in ROOTS if (copy_of(r) or 0) > 0]
assert len(MP) == 64
copy = {r: copy_of(r) for r in ROOTS}
kindB = {r: OL[r].kind for r in ROOTS}

# T1 (B): pairs inside M+ with weights adding to zero
t1B = Counter()
for e1, e2 in combinations(MP, 2):
    if add(wB(e1), wB(e2)) == (0, 0, 0, 0):
        t1B[(kindB[e1], kindB[e2])] += 1
OUT["T1_B_invariant_pairs_in_Mplus"] = {f"{a}|{b}": n for (a, b), n in t1B.items()}
say("T1 B: SM-weight-neutral pairs inside M+:", dict(t1B))


def classB(f):
    c = copy[f]
    if c is not None and c > 0:
        return f"matter copy {c}"
    if c is not None and c < 0:
        return f"opposite of matter copy {-c}"
    return "nonmatter:" + kindB[f]


# T2 (B): conjugate-weight roots of every member of copy 4
t2B = {}
for e in [r for r in MP if copy[r] == 4]:
    partners = [f for f in ROOTS if wB(f) == negw(wB(e))]
    t2B.setdefault(kindB[e], Counter()).update(classB(f) for f in partners)
OUT["T2_B_conjugate_weight_partners_of_copy4"] = {k: dict(v) for k, v in t2B.items()}
say("T2 B: conjugate-weight roots of copy-4 members, by kind:")
for k, v in t2B.items():
    say("   ", k, dict(v))

# SO(10) gauge roots: copy None, roots of the 45 (no node-6 count odd and c6..c8 not a carrier). Check which
# nonmatter partners of the ten-part are SO(10)'s: those orthogonal to alpha_7, alpha_8 and theta-carriers.
so10 = [r for r in ROOTS if r[5] == 0 and r[6] == 0 and r[7] == 0]          # roots on nodes 1..5 only: D5, 40
assert len(so10) == 40

# T3 (B): every neutral Higgs-shaped root: which members it joins
higgs = [r for r in ROOTS if kindB[r] == "Higgs_10_6"]
neutral = [h for h in higgs if OL[h].charge == 0]
OUT["n_higgs_shaped"], OUT["n_neutral_higgs_shaped"] = len(higgs), len(neutral)
chis, seen = [], set()
for h in neutral:
    if h not in seen:
        chis.append(h)
        seen |= {h, neg(h)}
ten_kinds = {"u", "d", "e", "nu"}            # left-handed doublet members (in Q or L)
right_kinds = {"u^c", "d^c", "e^c", "nu^c"}
joins = {}
for h in chis:
    J = []
    for e1, e2 in product(MP, MP):
        s = add(e1, e2)
        if (s == h or s == neg(h)) and kindB[e1] in ten_kinds and kindB[e2] in right_kinds:
            J.append((kindB[e1], copy[e1], kindB[e2], copy[e2], "+" if s == h else "-"))
    joins[h] = J
summary_T3 = []
for h, J in joins.items():
    cp = Counter((a, c1, b, c2, sg) for a, c1, b, c2, sg in J)
    up_pairs = sorted({tuple(sorted((c1, c2))) for a, c1, b, c2, sg in J if a == "u"})
    dn_pairs = sorted({tuple(sorted((c1, c2))) for a, c1, b, c2, sg in J if a == "d"})
    e_pairs = sorted({tuple(sorted((c1, c2))) for a, c1, b, c2, sg in J if a == "e"})
    nu_pairs = sorted({tuple(sorted((c1, c2))) for a, c1, b, c2, sg in J if a == "nu"})
    copies_touched = sorted({c for a, c1, b, c2, sg in J for c in (c1, c2)})
    row = dict(root=list(h), up=up_pairs, down=dn_pairs, lepton=e_pairs, nu=nu_pairs, copies_touched=copies_touched,
               joins=len(J), touches_copy4=4 in copies_touched)
    summary_T3.append(row)
    say("T3 B: chi", h, "up", up_pairs, "down", dn_pairs, "e", e_pairs, "nu", nu_pairs, "copies", copies_touched)
OUT["T3_B_neutral_higgs_chis"] = summary_T3
OUT["T3_B_every_chi_touches_copy4"] = all(r["touches_copy4"] for r in summary_T3)
OUT["T3_B_every_chi_touches_all_four"] = all(r["copies_touched"] == [1, 2, 3, 4] for r in summary_T3)

# all joins of copy-4 members through ANY root (e1 + e2 + c = 0, c in 240): kinds of c
c_kinds = Counter()
for e1, e2 in product(MP, MP):
    s = add(e1, e2)
    if s in RSET and 4 in (copy[e1], copy[e2]):
        c_kinds[(kindB[s], str(OL[s].charge))] += 1
OUT["T3_B_all_root_sums_with_copy4_member"] = {f"{k}|Q={q}": n for (k, q), n in c_kinds.items()}
say("T3 B: e1+e2 a root with a copy-4 member: kinds", dict(c_kinds))

# T4 (B): mass tables from amounts on the six chis
chi_name = {}
for i, h in enumerate(chis):
    up = summary_T3[i]["up"]
    chi_name[h] = f"v{up[0][0]}{up[0][1]}" if up else f"h{i}"
tables = {}
for typ, (L, R) in {"up": ("u", "u^c"), "down": ("d", "d^c"), "lepton": ("e", "e^c"), "nu": ("nu", "nu^c")}.items():
    M = [["0"] * 4 for _ in range(4)]
    for h, J in joins.items():
        for a, c1, b, c2, sg in J:
            if a == L and b == R:
                M[c1 - 1][c2 - 1] = chi_name[h]
    tables[typ] = M
    say(f"T4 B: {typ} table (row: left copy, column: right copy)")
    for row in M:
        say("     ", row)
OUT["T4_B_mass_tables"] = tables
touch4 = set()
for typ, M in tables.items():
    for j in range(4):
        for v in (M[3][j], M[j][3]):
            if v != "0":
                touch4.add(v)
OUT["T4_B_amounts_touching_copy4"] = sorted(touch4)
OUT["T4_B_amounts_all"] = sorted(chi_name.values())
OUT["T4_B_copy4_untouched_forces_all_zero"] = sorted(touch4) == sorted(chi_name.values())
say("T4 B: amounts touching copy 4:", sorted(touch4), " all six:", OUT["T4_B_copy4_untouched_forces_all_zero"])

# ---------------- T5: symmetries ----------------
C4, P = tick.turn_of_four(), tick.turn_of_three()
lab = lambda r: (OL[r].colour, OL[r].T3, OL[r].Y)
OUT["T5_C4_keeps_labels_on_240"] = sum(lab(act(C4, r)) == lab(r) for r in ROOTS)
OUT["T5_C4_on_copies"] = dict(Counter(f"{copy[r]}->{copy[act(C4, r)]}" for r in MP))
OUT["T5_P_fixes_copy4_pointwise"] = all(act(P, r) == r for r in MP if copy[r] == 4)
OUT["T5_P_fixed_roots"] = Counter(classB(r) if copy[r] else "nonmatter" for r in ROOTS if act(P, r) == r)
OUT["T5_P_fixed_roots"] = dict(OUT["T5_P_fixed_roots"])
W = tick.tick_matrix()
orbW = []
rem = set(ROOTS)
while rem:
    r = rem.pop()
    o, x = [r], act(W, r)
    while x != r:
        o.append(x); rem.discard(x); x = act(W, x)
    orbW.append(o)
mix = Counter()
for o in orbW:
    cs = frozenset(copy[r] for r in o if copy[r] and copy[r] > 0)
    if cs:
        mix[(len(o), tuple(sorted(cs)))] += 1
OUT["T5_tick_orbits_meeting_Mplus"] = {f"len{a}:copies{b}": n for (a, b), n in mix.items()}
say("T5: C4 keeps labels on", OUT["T5_C4_keeps_labels_on_240"], "; P fixes copy 4:", OUT["T5_P_fixes_copy4_pointwise"])
say("T5: P-fixed roots:", OUT["T5_P_fixed_roots"])
say("T5: tick orbits meeting M+ (length: copies in it):", dict(mix))
# copies kept by the tick?
OUT["T5_tick_keeps_Mplus"] = sum(act(W, r) in set(MP) for r in MP)
ds = defaultdict(Counter)
for r in MP:
    ds[copy[r]][tick.day_sum(r)] += 1
OUT["T5_day_sums_by_copy"] = {c: dict(v) for c, v in sorted(ds.items())}
say("T5: tick keeps M+ on", OUT["T5_tick_keeps_Mplus"], "of 64; day sums by copy", OUT["T5_day_sums_by_copy"])
# day level after a day by copy (level_after_a_day)
la = defaultdict(Counter)
for r in MP:
    la[copy[r]][tick.level_after_a_day(r)] += 1
OUT["T5_level_after_a_day_by_copy"] = {c: dict(v) for c, v in sorted(la.items())}

# ---------------- reading A ----------------
AK = {"Q", "u^c", "d^c", "L", "e^c"}
MA = [a for a in ROOTS if TL[a].kind in AK]
assert len(MA) == 100
place = {}
for a in MA:
    g = TL[a].generation
    place[a] = ("ten", g[1]) if g[0] == "1" else ("five", tuple(g[1]))
# which A place is B's copy 4: through gN
p2c = defaultdict(Counter)
for a in MA:
    if place[a][0] == "ten":
        p2c[place[a][1]][copy[act(gN, a)]] += 1
OUT["A_place_to_B_copy_tens"] = {str(k): dict(v) for k, v in p2c.items()}
say("A: ten at place -> B copy:", OUT["A_place_to_B_copy_tens"])
P4 = [k for k, v in p2c.items() if 4 in v][0]
PX = [k for k, v in p2c.items() if None in v][0]
fourthA = [a for a in MA if place[a] == ("ten", P4) or place[a] == ("five", tuple(sorted((P4, PX))))]
OUT["A_fourth_size"] = len(fourthA)
OUT["A_fourth_is_B_copy4"] = Counter(copy[act(gN, a)] for a in fourthA)
OUT["A_fourth_is_B_copy4"] = {str(k): v for k, v in OUT["A_fourth_is_B_copy4"].items()}

# T1 (A)
t1A = Counter()
for e1, e2 in combinations(MA, 2):
    if add(wA(e1), wA(e2)) == (0,) * 5:
        t1A[(TL[e1].kind, TL[e2].kind)] += 1
OUT["T1_A_invariant_pairs_in_matter"] = {f"{a}|{b}": n for (a, b), n in t1A.items()}
say("T1 A: SM-weight-neutral pairs inside A's 100 matter roots:", dict(t1A))
MAset, MAneg = set(MA), {neg(a) for a in MA}


def classA(f):
    if f in MAset:
        return "A matter " + TL[f].kind
    if f in MAneg:
        return "opposite of A matter " + TL[neg(f)].kind
    return "A nonmatter " + TL[f].kind


t2A = {}
for e in fourthA:
    partners = [f for f in ROOTS if wA(f) == negw(wA(e))]
    t2A.setdefault(TL[e].kind, Counter()).update(classA(f) for f in partners)
OUT["T2_A_conjugate_weight_partners_of_fourth"] = {k: dict(v) for k, v in t2A.items()}
say("T2 A: conjugate-weight roots of the fourth's members:")
for k, v in t2A.items():
    say("   ", k, dict(v))

# T3 (A): neutral L-type roots as Higgs-type; down joins t + f + h = 0, up joins t1 + t2 - h = 0
hA = [a for a in MA if TL[a].kind == "L" and TL[a].charge == 0]
OUT["A_neutral_L"] = len(hA)
rowsA = []
for h in hA:
    dn, upj = [], []
    for t in MA:
        if place[t][0] != "ten":
            continue
        for f in MA:
            if place[f][0] == "five" and add(add(t, f), h) == (0,) * 8:
                dn.append((TL[t].kind, place[t][1], TL[f].kind, place[f][1]))
        for t2 in MA:
            if place[t2][0] == "ten" and add(add(t, t2), neg(h)) == (0,) * 8:
                upj.append((TL[t].kind, place[t][1], TL[t2].kind, place[t2][1]))
    tens_dn = sorted({x[1] for x in dn})
    tens_up = sorted({p for x in upj for p in (x[1], x[3])})
    rowsA.append(dict(pair=place[h][1], down_tens_places=tens_dn, up_tens_places=tens_up,
                      fourth_ten_joined=(P4 in tens_dn or P4 in tens_up), n_down=len(dn), n_up=len(upj)))
    say("T3 A: Higgs-type root on pair", place[h][1], "down joins tens at", tens_dn, "up joins tens at", tens_up)
OUT["T3_A_rows"] = rowsA
OUT["T3_A_every_root_joins_fourth_ten"] = all(r["fourth_ten_joined"] for r in rowsA)
OUT["A_place_of_fourth"], OUT["A_place_X"] = P4, PX

# T6: the P-fixed set and the 'fourth as three together' count (re-check of CRY-250 in one line)
m4bar = [neg(r) for r in MP if copy[r] == 4]
c1, c2, c3 = ([r for r in MP if copy[r] == k] for k in (1, 2, 3))
ways = Counter()
for a, b, c in product(c1, c2, c3):
    s = add(add(a, b), c)
    if s in set(m4bar):
        ways[s] += 1
OUT["T6_ways_three_make_fourth_mirror"] = sorted(set(ways.values()))
say("T6: ways one member of each of 1,2,3 sums to a member of -copy4:", OUT["T6_ways_three_make_fourth_mirror"])

json.dump(OUT, open(Path(__file__).parent / "results.json", "w"), indent=1, default=str)
