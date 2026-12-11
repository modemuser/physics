"""Run 1828: the catalogue of the 256 positions of the tick (exact). One row per position, all columns recomputed here.
Reuses (exec'd in their own namespaces): run 1816 head + analyze (orders, readings, cuts, half day, X'),
run 1826 head (-> 1824 -> 1819 -> 1817: clocks, f and return times, labels, tick-frame labels)."""
import sys, io, contextlib, itertools, json, os, csv, time, random
from collections import Counter, defaultdict
from fractions import Fraction as Fr
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = "<local-path>"
t0 = time.time()

# ---------------------------------------------------------------- namespaces
ns16 = {'__file__': ROOT + "run1816/run.py"}
src16 = open(ROOT + "run1816/run.py").read().split('say("\\n2. analysing')[0]
with contextlib.redirect_stdout(io.StringIO()): exec(src16, ns16)
ns26 = {'__file__': ROOT + "run1826/run.py"}
src26 = open(ROOT + "run1826/run.py").read().split('\nif __name__')[0]
with contextlib.redirect_stdout(io.StringIO()): exec(src26, ns26)
print("namespaces", round(time.time() - t0), "s", flush=True)

BITS16 = ns16['BITS']; EDG = ns16['EDG']; ENAME = "ABCDEFGH"
orient16 = ns16['orient_of']; order16 = ns16['order_of']
def b16s(bt): return "".join(map(str, bt))

# ---- 1816 bits <-> 1817 bits (1817: edges (1,3),(3,4),(4,2),(4,5),(5,6),(6,7),(7,8),(8,9); bit 1 = first of the pair applied first)
EDG17 = [(1, 3), (3, 4), (4, 2), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)]
def bits17_of_order(order):          # order: 1-based nodes, first applied first
    pos = {k: i for i, k in enumerate(order)}
    return tuple(1 if pos[a] < pos[b] else 0 for a, b in EDG17)
def to17(bt16): return bits17_of_order(order16(bt16))
# closed form: A=(4,3) is reversed against (3,4); B=(3,1) against (1,3); the other six agree
for bt in BITS16:
    assert to17(bt) == (1 - bt[1], 1 - bt[0]) + tuple(bt[2:]), bt
assert len({to17(bt) for bt in BITS16}) == 256
B17 = {to17(bt): bt for bt in BITS16}
# ns26's own order_of (0-based, 1817 edges) agrees
for bt in BITS16:
    assert orient16([k + 1 for k in ns26['order_of'](to17(bt))]) == bt

# ---------------------------------------------------------------- special positions (run 1816 convention)
SPECIAL = {
    "all outward (project's order, Lean DayOutFromHub: 4,2,3,5,1,6,7,8,9)": [4, 2, 3, 5, 1, 6, 7, 8, 9],
    "all inward (inverse of the project's order)": [9, 8, 7, 6, 1, 5, 3, 2, 4],
    "storey order (nodes 1..9 in turn)": [1, 2, 3, 4, 5, 6, 7, 8, 9],
    "reverse storey order (9..1; batch 7 'reverse')": [9, 8, 7, 6, 5, 4, 3, 2, 1],
    "bipartite, batch 7 (9,1,4,6,8,2,3,5,7)": [9, 1, 4, 6, 8, 2, 3, 5, 7],
    "bipartite, even class first (1,4,6,8 then 2,3,5,7,9)": [1, 4, 6, 8, 2, 3, 5, 7, 9],
    "bipartite, odd class first (2,3,5,7,9 then 1,4,6,8)": [2, 3, 5, 7, 9, 1, 4, 6, 8],
}
SPEC = {nm: orient16(od) for nm, od in SPECIAL.items()}
for nm, od in SPECIAL.items():       # the matrix of the order = the matrix of its orientation
    assert (ns16['tick'](od) == ns16['TICK'][SPEC[nm]]).all()
assert SPEC["all outward (project's order, Lean DayOutFromHub: 4,2,3,5,1,6,7,8,9)"] == (1,) * 8
assert SPEC["all inward (inverse of the project's order)"] == (0,) * 8
assert SPEC["storey order (nodes 1..9 in turn)"] == (0, 0, 0, 1, 1, 1, 1, 1)          # run 1822
assert SPEC["reverse storey order (9..1; batch 7 'reverse')"] == (1, 1, 1, 0, 0, 0, 0, 0)  # run 1816
assert SPEC["bipartite, batch 7 (9,1,4,6,8,2,3,5,7)"] == (1, 0, 1, 1, 0, 1, 0, 0)          # run 1816: 10110100
# 1817's index of the named ones: batch 7 reverse 00100000 (32), bipartite 10110100 (180), project 00111111 (63)
assert "".join(map(str, to17(SPEC["reverse storey order (9..1; batch 7 'reverse')"]))) == "00100000"
assert "".join(map(str, to17(SPEC["bipartite, batch 7 (9,1,4,6,8,2,3,5,7)"]))) == "10110100"
assert "".join(map(str, to17((1,) * 8))) == "00111111"

# ---------------------------------------------------------------- tools from run 1816 (exact)
analyze16 = ns16['analyze']; TICK16 = ns16['TICK']
decides_unused = None

KIND_OLD = ns26['KIND']; CLASS_OLD = ns26['CLASS']; ROOTS = ns26['ROOTS']; NR = ns26['NR']; R = ns26['R']; RI = ns26['RI']
lh = ns26['lh']
def okind(ridx):
    """old label (CRY-213, tower/charges): the class of the root: matter(name[copy]) or gauge/other kind"""
    c = CLASS_OLD[ROOTS[ridx]]
    return c[7:-1] if c.startswith("matter(") else c
def okind_coarse(ridx): return KIND_OLD[ROOTS[ridx]]
# old-label kind of an E8 root given by 8 coordinates (the shift X' of run 1816)
def okind_of_vec(z):
    z = tuple(int(v) for v in z)
    return okind(RI[z]) if z in RI else "?"

# tick-frame (run 1826) labels
build = ns26['build']; labels_of = ns26['labels_of']; kind_new = ns26['kind']; tlabel = ns26['tlabel']
ip1 = ns26['ip1']
v7 = tuple(int(i == 6) for i in range(8)); v8 = tuple(int(i == 7) for i in range(8)); th_ = (2, 3, 4, 6, 5, 4, 3, 2)
i7, i8, ith = RI[v7], RI[v8], RI[th_]
def refl_idx(g):
    gi = R[g]
    return [RI[tuple(int(v) for v in R[r] - ip1(R[r], gi) * gi)] for r in range(NR)]
S7, S8 = refl_idx(i7), refl_idx(i8)
NM = lh.NAME_MAP; MATTER = ns26['MATTER']
oldname = {}
for r in range(NR):
    a = ROOTS[r]
    if a in MATTER and NM[a][1] > 0: oldname[r] = NM[a][0] + "[%d]" % NM[a][1]
assert len(oldname) == 64
E_OLD = {cp: [r for r in oldname if oldname[r] == "e[%d]" % cp][0] for cp in (1, 2, 3, 4)}
# the old electron of copy 1 as run 1817/1819 name it: lh.copy_member("e", 1)
assert RI[lh.copy_member("e", 1)] == E_OLD[1]
def colv(c): return {"1": 1, "3": 3, "3b": 3, "8": 8}[c]
def chg(l): return (colv(l["col"]), l["T3"], l["Y"], l["Q"])
def fs(x): return str(Fr(x))
def chga(c): return "(%d,%s,%s)" % (c[0], fs(abs(c[1])), fs(abs(c[2])))     # colour dimension, |T3'|, |Y'|: free of the sign conventions
def chgs(c): return "(%d,%s,%s,%s)" % (c[0], fs(c[1]), fs(c[2]), fs(c[3]))
def labk(l): return (tuple(l["w"]), l["T3"], l["Y"])

# ---------------------------------------------------------------- the rows
rng = random.Random(1828)
ROWS = []
for i, bt in enumerate(BITS16):
    b17 = to17(bt)
    M = TICK16[bt]
    r16, _ = analyze16(bt, M)
    res17, fam, _, _, _ = ns26['analyse'](b17)
    clk = ns26['analyse_clocks'](b17, rng, full=False)
    aux = clk["_aux"]
    D = build(b17); L = labels_of(D)
    for l in L: l["kind"] = kind_new(l)
    row = dict(bits=b16s(bt), bits17="".join(map(str, b17)))
    for k, name in enumerate(ENAME): row["bit" + name] = bt[k]
    row["order"] = "".join(map(str, order16(bt)))
    # --- the day (run 1816; exact)
    row["b_E8_simple_root_coords"] = " ".join(map(str, r16['b_E8']))
    row["bb"] = r16['b_norm']
    assert r16['b_norm'] == 30 and r16['day_translation'] and r16['n1fix'] and r16['rigid'] and r16['z_form_ok']
    rd = r16['read_E']; rt = r16['read_tau']
    row["readE"] = " ".join(fs(v) for v in rd)                      # seats E_1..E_7
    row["readTau"] = " ".join(fs(v) for v in rt)                    # tau_1..tau_4
    row["readTau_lowest"] = fs(min(rt))
    row["readTau_kind"] = "whole" if all(Fr(v).denominator == 1 for v in rt) else "half-odd"
    s = sorted(rt); assert [b - a for a, b in zip(s, s[1:])] == [1, 1, 1]
    assert len(set(rd[3:])) == 1
    # --- the shift X' of links 2,3,4
    ta = r16['X_is_tau_a_minus_tau4_plus_n1']
    row["Xshift_z"] = " ".join(map(str, r16['z']))
    row["Xshift_form"] = ("tau_%d - tau_4" % ta[0]) if ta else "other root"
    row["Xshift_a"] = ta[0] if ta else 0
    row["Xshift_oldkind"] = okind_of_vec(r16['z'])
    # --- cuts at ticks 1,2,3 (seat of the stack replaced); total hits in 30 ticks
    cuts = dict(r16['cuts'])
    seq = []
    for k in (1, 2, 3):
        S = cuts.get(k)
        seq.append("-" if not S else str(sorted(set(S) - {5, 6, 7})[0]))
    row["cuts123"] = ",".join(seq)
    row["cuts_hits_in_30"] = len(r16['cuts'])
    assert all(k <= 3 for k, _ in r16['cuts'])
    # --- half a day
    d = r16['c15']
    if any(x is None for x in d):
        row["halfday"] = "not seats to seats"; row["halfday_pair"] = ""
    else:
        ex = [a + 1 for a in range(4) if d[a][0] != a + 1]
        assert all(d[a][1] == -1 for a in range(4) if d[a][0] != a + 1) and len(ex) == 2
        row["halfday"] = "signed exchange of two seats"; row["halfday_pair"] = "%d-%d" % tuple(ex)
    # --- electron, up quark, neutrino of copy 1 (old labels; run 1817)
    e = fam[("e", 1)]; nu = fam[("nu", 1)]; u = fam[("u", 1)]
    assert len(e) == 1 and len(nu) == 1 and len(u) == 3
    row["e1_f"] = e[0][0]; row["e1_return"] = e[0][1]
    row["nu1_f"] = nu[0][0]; row["nu1_return"] = nu[0][1]
    fu = sorted((x[0], x[1]) for x in u)
    row["u1_f_return_3colours"] = " ".join("%d/%d" % x for x in fu)
    row["u1_f_all_same"] = len({x for x in fu}) == 1
    row["u1_return_set"] = "+".join(str(p) for p in sorted({x[1] for x in fu}))
    # --- the three clocks
    Rp = aux["Rp"]
    r2 = sorted(Rp[2]); r3 = sorted(Rp[3]); r5 = sorted(Rp[5])
    row["clock2_roots_oldkind"] = " ".join(okind(r) for r in r2)
    row["clock2_root"] = " ".join(map(str, max((tuple(int(v) for v in R[r]) for r in r2))))      # the root +gamma (the other is -gamma), simple-root coordinates
    row["clock3_roots_oldkind"] = " ".join(sorted(okind(r) for r in r3))
    c5 = Counter(okind_coarse(r) for r in r5)
    row["clock5_n_oldkinds"] = len(c5)
    row["clock5_oldkinds"] = " ".join("%s:%d" % kv for kv in sorted(c5.items()))
    row["clock3_is_colour_A2"] = bool(clk["arm_eq"][3]); row["clock2_is_weak_A1"] = bool(clk["arm_eq"][2]); row["clock5_is_long_arm"] = bool(clk["arm_eq"][5])
    # --- the Weyl element g carrying b to the hub's coweight
    G = aux["G"]; I8 = np.eye(8, dtype=np.int64)
    Gi = np.rint(np.linalg.inv(G)).astype(np.int64)
    row["g_length"] = clk["hub"]["len"]
    # g = reflection-product word; length also = number of positive roots sent negative
    pos = [r for r in range(NR) if (R[r] >= 0).all()]
    glen2 = sum(1 for r in pos if (G @ R[r] < 0).any())
    assert glen2 == row["g_length"], (bt, glen2, row["g_length"])
    row["g_involution"] = bool((G @ G == I8).all())
    row["g_dominant_is_hub_coweight"] = bool(clk["hub"]["is_hub_weight"])
    # --- the tick's frame (run 1826 labels)
    for nm, idx in (("a7", i7), ("a8", i8), ("theta", ith)):
        c = chg(L[idx]); row[nm + "_charges"] = chgs(c); row[nm + "_abs"] = chga(c); row[nm + "_kind"] = L[idx]["kind"]
        row[nm + "_neutral"] = bool(c[0] == 1 and c[1] == 0 and c[2] == 0 and all(v == 0 for v in L[idx]["w"]))
    for nm, Mp in (("s7", S7), ("s8", S8)):
        n = sum(labk(L[r]) == labk(L[Mp[r]]) for r in range(NR))
        row[nm + "_roots_keeping_labels"] = n; row[nm + "_keeps_all"] = (n == NR)
    row["a7_in_turning_A4"] = i7 in D["B"]; row["a8_in_turning_A4"] = i8 in D["B"]
    for cp in (1, 2, 3, 4):
        l = L[E_OLD[cp]]
        row["newkind_oldE%d" % cp] = l["kind"]
        row["newcharges_oldE%d" % cp] = chgs(chg(l)); row["newabs_oldE%d" % cp] = chga(chg(l))
    ROWS.append(row)
    if i % 32 == 0: print(i, "rows", round(time.time() - t0), "s", flush=True)
print("rows done", round(time.time() - t0), "s", flush=True)

# ---------------------------------------------------------------- assertions on special positions against the earlier runs
byb = {r["bits"]: r for r in ROWS}
P = byb["11111111"]
assert P["b_E8_simple_root_coords"] == "-3 -6 -8 -15 -10 -6 -3 -1" or P["b_E8_simple_root_coords"] == "3 6 8 15 10 6 3 1", P["b_E8_simple_root_coords"]
assert P["readE"] == "1 0 -1 -2 -2 -2 -2" and P["cuts123"] == "3,2,1" and P["halfday_pair"] == "1-3"          # 1816
assert (P["e1_f"], P["e1_return"]) in ((-3, 10), (3, 10), (0, 5), (6, 5), (-6, 5))
assert P["g_length"] == 66 and P["g_involution"] is True                                                    # 1825
assert P["Xshift_form"] == "tau_3 - tau_4"
# batch 7 reverse: e_L[1] f=3 p=10 (run 1817)
Rv = byb[b16s(SPEC["reverse storey order (9..1; batch 7 'reverse')"])]
assert Rv["e1_return"] == 10 and abs(Rv["e1_f"]) == 3
assert Counter(r["g_involution"] for r in ROWS)[True] == 2                                                  # 1825: 2 of 256
# 1826's two orders: electron returns after 10; a7 is a quark-pair root (kind Q, Y' = 1/6) in the project's order
assert P["a7_kind"] == "Q"
print("assertions on special positions passed", flush=True)

json.dump(dict(rows=ROWS, special={k: b16s(v) for k, v in SPEC.items()}), open(HERE + "/rows.json", "w"))
print("saved", round(time.time() - t0), "s")
