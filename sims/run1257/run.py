"""Run 1257: growth of a graph of NOR gates that loses nothing. Ones and zeros only.

Tick = 0, bit = 1. No random numbers. Every count is a whole number; shares are written as
count/total and, for reading only, as a float.

A gate is a table out[2x+y] = tuple of output wires (0/1) for inputs (x, y).
"""
import itertools, json, time
from math import gcd
import numpy as np

T0 = time.time()
R = {}

INPUTS = [(0, 0), (0, 1), (1, 0), (1, 1)]
NOR = lambda x, y: int(not (x or y))
# a wire on two inputs as its truth table over INPUTS (a 4-tuple)
TT_X = (0, 0, 1, 1); TT_Y = (0, 1, 0, 1); TT_NOR = (1, 0, 0, 0)
def neg(t): return tuple(1 - v for v in t)
CONST = {(0, 0, 0, 0), (1, 1, 1, 1)}

# ---------------------------------------------------------------- A: one gate
def lossless(table):
    return len(set(table)) == 4

A = {}
for m in (1, 2, 3):
    tot = ok = 0
    okkeeps = []
    for vals in itertools.product(range(2 ** m), repeat=4):
        tot += 1
        keep = [tuple((v >> (m - 1 - b)) & 1 for b in range(m)) for v in vals]
        table = [(NOR(*INPUTS[i]),) + keep[i] for i in range(4)]
        if lossless(table):
            ok += 1
            okkeeps.append(keep)
    A[m] = dict(keeps=tot, lossless=ok)
    if m == 2: keeps2 = okkeeps
    if m == 3: keeps3 = okkeeps

def wires_of(keep, m):
    return [tuple(keep[i][b] for i in range(4)) for b in range(m)]

def copy_kind(wires):
    """wires: list of truth tables of all output wires (NOR included).
    A wire 'copies' if it is constant (a fresh tick or bit in effect), equal or complementary to an
    input, or equal or complementary to another output wire."""
    kinds = set()
    for i, w in enumerate(wires):
        if w in CONST: kinds.add("constant")
        if w in (TT_X, TT_Y, neg(TT_X), neg(TT_Y)): kinds.add("input or its complement")
        for j, u in enumerate(wires):
            if j != i and (w == u or w == neg(u)): kinds.add("another output or its complement")
    return kinds

nocopy2 = []
for keep in keeps2:
    ws = [TT_NOR] + wires_of(keep, 2)
    if not copy_kind(ws): nocopy2.append(ws)
A["m2_copy_free"] = len(nocopy2)
A["m2_copy_free_examples"] = [[["".join(map(str, w)) for w in ws]] for ws in nocopy2[:6]]
nocopy3 = [k for k in keeps3 if not copy_kind([TT_NOR] + wires_of(k, 3))]
A["m3_copy_free"] = len(nocopy3)
# pass-through keep (the floor's norx: inputs pass, NOR on a third wire)
A["m2_passthrough_is_lossless"] = [list(r) for r in [[INPUTS[i][0], INPUTS[i][1]] for i in range(4)]] in [[list(r) for r in k] for k in keeps2]

# (i) = (iii): every lossless 2-in-3-out table extends to a bijection of three wires whose third
# input is a fresh tick. Count extensions for each of the 288 gates (96 keeps x 3 NOR positions).
def ext_count(table):
    # table: 4 distinct 3-tuples = images of (x,y,0); the other 4 inputs (x,y,1) go to the other 4
    rest = 8 - len(set(table))
    return 24 if rest == 4 else 0
gates3 = []
for keep in keeps2:
    for pos in range(3):
        tab = []
        for i in range(4):
            o = list(keep[i]); o.insert(pos, NOR(*INPUTS[i])); tab.append(tuple(o))
        gates3.append((pos, keep, tab))
A["gates_3out_with_NOR_position"] = len(gates3)
A["every_3out_gate_is_a_3wire_bijection_on_fresh_tick"] = all(ext_count(t) == 24 for _, _, t in gates3)

# layer count for strict layers: G -> 3G/2; how many layers it stays whole
def strict_layers(G):
    n = 0
    while G % 2 == 0:
        G = 3 * G // 2; n += 1
    return n
A["strict_layers_from_G"] = {G: strict_layers(G) for G in (1, 2, 4, 6, 8, 12, 16, 1024)}
R["A"] = A

# ---------------------------------------------------------------- layer machinery
def pair_index(W, rule):
    """Return (a, b, left): index arrays of the two inputs of each gate, and the leftover wires
    (carried unchanged to the end of the next layer)."""
    G = W // 2
    if rule == "consecutive":
        a = np.arange(0, 2 * G, 2); b = a + 1; left = np.arange(2 * G, W)
    elif rule == "halves":
        a = np.arange(G); b = a + G; left = np.arange(2 * G, W)
    elif rule == "fold":
        a = np.arange(G); b = W - 1 - a; left = np.arange(G, W - G)
    return a, b, left

def step_tab(layer, tab, rule):
    W = layer.size
    a, b, left = pair_index(W, rule)
    idx = 2 * layer[a] + layer[b]
    out = tab[idx]                       # G x m
    new = np.concatenate([out.reshape(-1), layer[left]])
    nor0 = int(np.count_nonzero(idx != 0))   # gates handing on a tick
    return new, idx, nor0

def local_patterns(layer, idx):
    pairs = len(np.unique(idx)) if idx.size else 0
    if layer.size >= 4:
        w = (layer[:-3] << 3) | (layer[1:-2] << 2) | (layer[2:-1] << 1) | layer[3:]
        win = len(np.unique(w))
    else:
        win = 0
    return pairs, win

def run_layers(tab, rule, start=(0, 0), maxW=200_000, maxL=200, full=False):
    tab = np.array(tab, dtype=np.uint8)
    layer = np.array(start, dtype=np.uint8)
    rows = []
    for n in range(maxL):
        W = int(layer.size)
        if W < 2 or W > maxW: break
        new, idx, nor0 = step_tab(layer, tab, rule)
        bits = int(layer.sum())
        row = [n, W, int(idx.size), bits, nor0]
        if full:
            row += list(local_patterns(layer, idx))
        rows.append(row)
        layer = new
    return rows, layer

def classify(rows):
    sh = [r[3] / r[1] for r in rows]
    last = sh[-8:]
    if all(s in (0.0, 1.0) for s in last[-4:]):
        if len(set(last[-4:])) == 1: return "all alike, still"
        return "all alike, flipping"
    if max(last) - min(last) < 0.01: return "settled, not alike"
    return "other"

# ---------------------------------------------------------------- C1: lossless 3 out, least
RULES = ["consecutive", "halves", "fold"]
scan = []
for gi, (pos, keep, tab) in enumerate(gates3):
    for rule in RULES:
        rows, _ = run_layers(tab, rule, maxW=200_000)
        sh = [r[3] / r[1] for r in rows]
        scan.append(dict(gate=gi, nor_pos=pos, rule=rule, layers=len(rows), final_W=rows[-1][1],
                         final_share=f"{rows[-1][3]}/{rows[-1][1]}", final_share_f=round(sh[-1], 5),
                         last8_range=round(max(sh[-8:]) - min(sh[-8:]), 5), cls=classify(rows)))
from collections import Counter
C1 = dict(configs=len(scan), classes=dict(Counter(s["cls"] for s in scan)))
fs = np.array([s["final_share_f"] for s in scan])
C1["final_share_hist"] = {f"{lo:.1f}-{lo+0.1:.1f}": int(((fs >= lo) & (fs < lo + 0.1 + (1e-9 if lo > 0.85 else 0))).sum()) for lo in np.arange(0, 1.0, 0.1)}
C1["final_share_min_max"] = [float(fs.min()), float(fs.max())]
# distinct limiting shares (rounded) and how many configs settle near 1/3, 1/2, 0.618 etc.
C1["distinct_final_shares_3dp"] = dict(Counter(round(s["final_share_f"], 3) for s in scan).most_common(25))
# named: the floor's pass-through keep (x, y) with NOR last (norx), each pairing rule, deep
def find_gate(pos, keep_rows):
    for gi, (p, k, t) in enumerate(gates3):
        if p == pos and [list(r) for r in k] == keep_rows: return gi
G_NORX = find_gate(2, [[0, 0], [0, 1], [1, 0], [1, 1]])
C1["named_norx_gate_index"] = G_NORX
named = {}
for rule in RULES:
    rows, last = run_layers(gates3[G_NORX][2], rule, maxW=12_000_000, full=True)
    named[rule] = dict(rows_cols="layer, wires, gates, bits, gates handing on a tick, distinct input pairs, distinct 4-windows",
                       rows=rows)
C1["norx_deep"] = named
# copy-free gates: how do they behave
cf_idx = [gi for gi, (p, k, t) in enumerate(gates3) if not copy_kind([TT_NOR] + wires_of(k, 2))]
C1["copy_free_gates"] = len(cf_idx)
C1["copy_free_classes"] = dict(Counter(s["cls"] for s in scan if s["gate"] in cf_idx))
R["C1_lossless_3out"] = C1
R["C1_scan"] = scan

# ---------------------------------------------------------------- C2/C3: our doubling by copies or fresh ticks
def copy_doubling(start=(0, 0), L=20, second="copy"):
    """Layer 0: one NOR on start. Each later gate is fed one wire of the layer before and, as second
    input, its copy ('copy') or a fresh tick ('fresh'); each gate's answer goes on as two wires
    (a copy) so that each output leads to its own NOR."""
    v = np.array([NOR(*start)], dtype=np.uint8)
    rows = [[0, 1, 1, int(v.sum())]]
    for n in range(1, L):
        w = np.repeat(v, 2)                   # two outputs each (a copy)
        partner = w if second == "copy" else np.zeros_like(w)
        v = (1 - (w | partner)).astype(np.uint8)
        rows.append([n, int(w.size), int(v.size), int(v.sum())])
    return rows
R["C2_copy_doubling"] = dict(cols="layer, wires in, gates, bits handed on", rows=copy_doubling(second="copy"))
R["C3_fresh_tick_doubling"] = dict(cols="layer, wires in, gates, bits handed on", rows=copy_doubling(second="fresh"))

# ---------------------------------------------------------------- C4: lossy ring doubling (NOR + one kept bit, each wire to two gates)
def ring_run(keep1, pos, start=(0, 0), maxW=1 << 21, full=False):
    tab = []
    for i in range(4):
        o = [keep1[i]]; o.insert(pos, NOR(*INPUTS[i])); tab.append(o)
    tab = np.array(tab, dtype=np.uint8)
    layer = np.array(start, dtype=np.uint8)
    rows = []
    first = True
    while layer.size <= maxW:
        if first:
            a = np.array([0]); b = np.array([1]); first = False
        else:
            a = np.arange(layer.size); b = (a + 1) % layer.size   # each wire into two gates
        idx = 2 * layer[a] + layer[b]
        row = [len(rows), int(layer.size), int(idx.size), int(layer.sum()), int(np.count_nonzero(idx != 0))]
        if full: row += list(local_patterns(layer, idx))
        rows.append(row)
        layer = tab[idx].reshape(-1)
    return rows
ring = []
for kv in itertools.product((0, 1), repeat=4):
    for pos in (0, 1):
        rows = ring_run(kv, pos)
        ring.append(dict(keep="".join(map(str, kv)), nor_pos=pos, layers=len(rows),
                         final_share=f"{rows[-1][3]}/{rows[-1][1]}", cls=classify(rows),
                         first_all_alike=next((r[0] for r in rows if r[3] in (0, r[1])), None)))
R["C4_lossy_ring_doubling"] = dict(configs=len(ring), classes=dict(Counter(r["cls"] for r in ring)), runs=ring,
                                   keep_x_pos1_rows=ring_run((0, 0, 1, 1), 1, maxW=1 << 23, full=True))

# ---------------------------------------------------------------- C5: lossless 4 out, no copies, consecutive pairing (doubling)
c5 = []
for keep in keeps3:
    ws = [TT_NOR] + wires_of(keep, 3)
    tab = [[NOR(*INPUTS[i])] + list(keep[i]) for i in range(4)]
    rows, _ = run_layers(tab, "consecutive", maxW=1 << 17)
    c5.append(dict(copy_free=not copy_kind(ws), cls=classify(rows), final_share_f=round(rows[-1][3] / rows[-1][1], 4),
                   widths=[r[1] for r in rows[:6]]))
R["C5_lossless_4out_doubling"] = dict(
    gates=len(c5), copy_free=sum(c["copy_free"] for c in c5),
    classes_all=dict(Counter(c["cls"] for c in c5)),
    classes_copy_free=dict(Counter(c["cls"] for c in c5 if c["copy_free"])),
    widths_first_layers=c5[0]["widths"],
    copy_free_final_shares_2dp=dict(Counter(round(c["final_share_f"], 2) for c in c5 if c["copy_free"]).most_common(12)))

# ---------------------------------------------------------------- D: four starts
def distinct_layers_3out(tab, rule, L=18):
    lays = {s: np.array(s, dtype=np.uint8) for s in INPUTS}
    out = []
    t = np.array(tab, dtype=np.uint8)
    for n in range(L):
        Ws = {l.size for l in lays.values()}
        out.append([n, sorted(Ws), len({l.tobytes() + bytes([l.size % 256]) for l in lays.values()})])
        lays = {s: step_tab(l, t, rule)[0] for s, l in lays.items()}
    return out
D = {}
D["norx_consecutive"] = distinct_layers_3out(gates3[G_NORX][2], "consecutive")
# all 288 x 3: min distinct at layer 15 (lossless composition: must be 4)
D["all_3out_min_distinct_layer15"] = min(distinct_layers_3out(t, r, L=16)[-1][2] for _, _, t in gates3 for r in RULES)
def distinct_copy(L=12, second="copy"):
    return [[n, len({tuple(copy_doubling(s, L=n + 1, second=second)[-1]) for s in INPUTS})] for n in range(L)]
# copy doubling: the whole layer is NOR(start) flipped, so compare the layer values themselves
def copy_layer(s, n):
    v = NOR(*s)
    return tuple([v ^ (n % 2)] * (2 ** n))
D["copy_doubling_distinct"] = [[n, len({copy_layer(s, n) for s in INPUTS})] for n in range(8)]
def ring_layers(keep1, pos, s, L):
    tab = []
    for i in range(4):
        o = [keep1[i]]; o.insert(pos, NOR(*INPUTS[i])); tab.append(o)
    tab = np.array(tab, dtype=np.uint8); layer = np.array(s, dtype=np.uint8); first = True
    for _ in range(L):
        if first: a = np.array([0]); b = np.array([1]); first = False
        else: a = np.arange(layer.size); b = (a + 1) % layer.size
        layer = tab[2 * layer[a] + layer[b]].reshape(-1)
    return layer.tobytes()
D["ring_distinct_at_layer12_over_32_configs"] = dict(Counter(
    len({ring_layers(kv, pos, s, 12) for s in INPUTS}) for kv in itertools.product((0, 1), repeat=4) for pos in (0, 1)))
# does the norx-consecutive layer ever repeat as a pattern of shares? the sequence of shares
rows = C1["norx_deep"]["consecutive"]["rows"]
D["norx_consecutive_shares"] = [f"{r[3]}/{r[1]}" for r in rows]
R["D"] = D

# ---------------------------------------------------------------- E: past cones (count of gates behind each gate)
def past_cones(tab, rule, L=14):
    """For each gate of each layer, the number of gates in its past (itself included)."""
    # wire provenance: each wire records the gate id that made it (-1 for the two start ticks)
    t = np.array(tab, dtype=np.uint8); m = t.shape[1]
    layer = np.array((0, 0), dtype=np.uint8); src = [-1, -1]
    cones = []          # cone[g] = set of gate ids
    out = []
    gid = 0
    for n in range(L):
        W = layer.size
        a, b, left = pair_index(W, rule)
        newsrc = []; sizes = []
        for ai, bi in zip(a, b):
            c = {gid}
            for s in (src[ai], src[bi]):
                if s >= 0: c |= cones[s]
            cones.append(c); sizes.append(len(c))
            newsrc += [gid] * m; gid += 1
        newsrc += [src[i] for i in left]
        out.append([n, len(sizes), min(sizes), max(sizes)])
        layer, _, _ = step_tab(layer, t, rule); src = newsrc
    return out
R["E_past_cones_norx"] = {r: past_cones(gates3[G_NORX][2], r) for r in RULES}
R["E_cols"] = "layer, gates, least past cone, largest past cone (gates, itself included)"

# ---------------------------------------------------------------- analysis of the same runs
# (a) the 'other' class of C1: split the last 8 layers into even and odd layers
oth = []
for s in scan:
    if s["cls"] != "other": continue
    rows, _ = run_layers(gates3[s["gate"]][2], s["rule"], maxW=200_000)
    sh = [r[3] / r[1] for r in rows][-8:]
    ev, od = sh[0::2], sh[1::2]
    oth.append(dict(flip=(max(ev) - min(ev) < 0.01 and max(od) - min(od) < 0.01 and abs(sum(ev) / 4 - sum(od) / 4) >= 0.01),
                    drift=round(sh[-1] - sh[0], 4), span=round(max(sh) - min(sh), 4)))
R["C1_other_breakdown"] = dict(n=len(oth), period_two=sum(o["flip"] for o in oth),
                               span_hist=dict(Counter(min(0.3, round(o["span"], 1)) for o in oth)))
# (b) a reading by hand: with the inputs passing through and the NOR on a new wire, and the two
# paired wires taken as unlinked, b' = (2b + (1-b)^2)/3, whose fixed point is (3 - sqrt 5)/2.
fp = (3 - 5 ** 0.5) / 2
R["C1_norx_vs_unlinked_fixed_point"] = {r: [round(x[3] / x[1] - fp, 5) for x in C1["norx_deep"][r]["rows"][-6:]] for r in RULES}
R["C1_norx_fixed_point_by_hand"] = fp
# (c) the copy-free 3-out gates: do they settle, and where (rules separately)
R["C1_copy_free_by_rule"] = {r: dict(Counter(s["cls"] for s in scan if s["gate"] in cf_idx and s["rule"] == r)) for r in RULES}
R["C1_class_by_rule"] = {r: dict(Counter(s["cls"] for s in scan if s["rule"] == r)) for r in RULES}

R["seconds"] = round(time.time() - T0, 1)
json.dump(R, open(__file__.replace("run.py", "results.json"), "w"), indent=1)
print(json.dumps({k: v for k, v in R.items() if k not in ("C1_scan",)}, indent=None)[:200])
print("done", R["seconds"])
