"""Run 1828 part 2: structure of the catalogue (exact tests over all subsets of the eight bits). Reads rows.json."""
import json, os, itertools, re, csv
from collections import Counter, defaultdict
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
D = json.load(open(HERE + "/rows.json")); ROWS = D["rows"]; SPEC = D["special"]
ENAME = "ABCDEFGH"
byb = {r["bits"]: r for r in ROWS}
assert len(ROWS) == 256 and len(byb) == 256
BITCOLS = ["bit" + c for c in ENAME]
ID = {"bits", "bits17", "order"} | set(BITCOLS)
COORD = {"b_E8_simple_root_coords", "Xshift_z"}            # coordinates in a basis; they tell positions apart by construction
cols = [c for c in ROWS[0] if c not in ID]
def bitsof(r): return tuple(int(ch) for ch in r["bits"])
def dec(col, rows=ROWS):
    """minimal subsets of bits S (as index sets) with: value of col is a function of the bits in S"""
    keys = {bitsof(r): r[col] for r in rows}
    good = []
    for m in range(256):
        S = [i for i in range(8) if m >> i & 1]
        d = {}; ok = True
        for bt, v in keys.items():
            kk = tuple(bt[i] for i in S)
            if kk in d and d[kk] != v: ok = False; break
            d.setdefault(kk, v)
        if ok: good.append(frozenset(S))
    mins = [g for g in good if not any(h < g for h in good)]
    return mins
def sname(S): return "".join(ENAME[i] for i in sorted(S)) or "(none)"
DEC = {c: dec(c) for c in cols}
NDIST = {c: len({r[c] for r in ROWS}) for c in cols}
RELEV = {}
for c in cols:
    rel = set()
    for r in ROWS:
        bt = bitsof(r)
        for i in range(8):
            b2 = list(bt); b2[i] = 1 - b2[i]
            if byb["".join(map(str, b2))][c] != r[c]: rel.add(i)
    RELEV[c] = frozenset(rel)
    assert all(RELEV[c] <= m or True for m in DEC[c])
    assert len(DEC[c]) == 1 and DEC[c][0] == RELEV[c], (c, DEC[c], RELEV[c])    # unique minimal set = the bits that matter
# ---- groups of columns (merge the ones that say the same)
groups = defaultdict(list)
for c in cols: groups[(RELEV[c], NDIST[c])].append(c)
def dec_key(keyfun):
    keys = {bitsof(r): keyfun(r) for r in ROWS}
    good = []
    for m in range(256):
        S = [i for i in range(8) if m >> i & 1]
        d = {}; ok = True
        for bt, v in keys.items():
            kk = tuple(bt[i] for i in S)
            if kk in d and d[kk] != v: ok = False; break
            d.setdefault(kk, v)
        if ok: good.append(frozenset(S))
    return [g for g in good if not any(h < g for h in good)]

# ---- property tuple: all columns except identifiers, coordinates and constants
CONST = [c for c in cols if NDIST[c] == 1]
PROP = [c for c in cols if c not in COORD and c not in CONST]
def key(r, cs): return tuple(r[c] for c in cs)
SIGNED = ["a7_charges", "a8_charges", "theta_charges"] + ["newcharges_oldE%d" % k for k in (1, 2, 3, 4)]   # carry the sign conventions (T3', Y')
GCOLS = ["g_length", "g_involution"]
CF = [c for c in PROP if c not in SIGNED and c not in GCOLS]            # convention-free columns
LAYERS = {"L1 convention-free (readings, X' kind, cuts, half day, copy-1 e/nu/u f and return, clocks' kinds, tick-frame kinds and absolute charges)": CF,
          "L2 = L1 + the Weyl element g": CF + GCOLS,
          "L3 = L2 + signed charges (conventions of T3' and Y')": PROP,
          "L4 = all columns incl. coordinates of b and X'": cols}
LAY = {}
for nm, cs_ in LAYERS.items():
    cc = Counter(key(r, cs_) for r in ROWS)
    LAY[nm] = dict(n_cols=len(cs_), n=len(cc), sizes=sorted(Counter(cc.values()).items()), bits=[sname(x) for x in dec_key(lambda r, cs_=cs_: key(r, cs_))])
n_all = len({key(r, cols) for r in ROWS}); n_prop = len({key(r, PROP) for r in ROWS})
cls = Counter(key(r, PROP) for r in ROWS)
class_sizes = Counter(cls.values())
# connected components of the hypergraph (bits joined when some column depends on both)
par = list(range(8))
def f(x):
    while par[x] != x: par[x] = par[par[x]]; x = par[x]
    return x
for c in PROP:
    s = sorted(RELEV[c])
    for a in s[1:]: par[f(a)] = f(s[0])
comp = defaultdict(list)
for i in range(8): comp[f(i)].append(i)
# ---- smallest bit set that decides the whole property tuple, and the dependency matrix
DEC_PROP = dec_key(lambda r: key(r, PROP))
# sub-bundles of the properties (each with the number of distinct values)
BUNDLES = {
    "the day: readings on the seven seats and tau_1..4": ["readE", "readTau"],
    "the shift of links 2,3,4": ["Xshift_form", "Xshift_oldkind"],
    "the cuts at ticks 1,2,3": ["cuts123"],
    "half a day": ["halfday", "halfday_pair"],
    "electron, up quark, neutrino of copy 1": ["e1_f", "e1_return", "nu1_f", "nu1_return", "u1_f_return_3colours"],
    "the three clocks' roots (old-label kinds)": ["clock2_roots_oldkind", "clock3_roots_oldkind", "clock5_oldkinds"],
    "clocks equal the arms (colour A2, weak A1, long arm)": ["clock3_is_colour_A2", "clock2_is_weak_A1", "clock5_is_long_arm"],
    "the Weyl element g": ["g_length", "g_involution"],
    "alpha_7, alpha_8, highest root in the tick's frame (kinds and absolute charges)": ["a7_abs", "a8_abs", "theta_abs", "a7_kind", "a8_kind", "theta_kind"],
    "alpha_7, alpha_8, highest root in the tick's frame (signed charges)": ["a7_charges", "a8_charges", "theta_charges"],
    "alpha_7 kind": ["a7_kind"], "alpha_8 kind": ["a8_kind"], "highest root kind": ["theta_kind"],
    "s_7, s_8 and the force labels": ["s7_roots_keeping_labels", "s8_roots_keeping_labels", "s7_keeps_all", "s8_keeps_all"],
    "old electrons of copies 1..4 in the tick's frame (kinds and absolute charges)": ["newkind_oldE1", "newkind_oldE2", "newkind_oldE3", "newkind_oldE4", "newabs_oldE1", "newabs_oldE2", "newabs_oldE3", "newabs_oldE4"],
    "the 2-clock's root": ["clock2_root"],
}
BUN = {}
for nm, cs_ in BUNDLES.items():
    ds = dec_key(lambda r, cs_=cs_: key(r, cs_))
    BUN[nm] = dict(bits=[sname(s) for s in ds], n=len({key(r, cs_) for r in ROWS}), sizes=sorted(Counter(Counter(key(r, cs_) for r in ROWS).values()).items()))
# ---- inversion c -> c^-1: bits complemented
def comp_bits(s): return "".join("1" if ch == "0" else "0" for ch in s)
num = re.compile(r"-?\d+(?:/\d+)?")
def nums(v): return [Fr(x) for x in num.findall(str(v))]
INV = {}
for c in cols:
    eq = neg = same_ms = 0
    for r in ROWS:
        s = byb[comp_bits(r["bits"])][c]
        if s == r[c]: eq += 1
        a, b_ = nums(r[c]), nums(s)
        if a and len(a) == len(b_) and all(x == -y for x, y in zip(a, b_)): neg += 1
        if a and sorted(a) == sorted(b_): same_ms += 1
    INV[c] = dict(equal=eq, negated=neg, same_numbers_any_order=same_ms)
# charges: colour dimension same, T3, Y, Q negated
def parse_charge(s):
    m = re.match(r"\((\d+),(-?[\d/]+),(-?[\d/]+),(-?[\d/]+)\)", s); return int(m.group(1)), Fr(m.group(2)), Fr(m.group(3)), Fr(m.group(4))
for c in ("a7_charges", "a8_charges", "theta_charges", "newcharges_oldE1", "newcharges_oldE2", "newcharges_oldE3", "newcharges_oldE4"):
    n = 0
    for r in ROWS:
        a = parse_charge(r[c]); b_ = parse_charge(byb[comp_bits(r["bits"])][c])
        if a[0] == b_[0] and all(x == -y for x, y in zip(a[1:], b_[1:])): n += 1
    INV[c]["charges_T3_Y_Q_negated"] = n
# ---- positions with each property
def cube(bs):
    """describe a set of bit tuples as a subcube pattern if it is one, else None"""
    bs = [tuple(int(x) for x in b) for b in bs]
    if not bs: return None
    pat = ""; n = 1
    for i in range(8):
        vals = {b[i] for b in bs}
        if len(vals) == 1: pat += str(list(vals)[0])
        else: pat += "*"; n *= 2
    return pat if n == len(bs) else None
j16 = json.load(open(HERE + "/../run1816/results.json"))
S16 = {k: set(v) for k, v in j16["S"].items()}
PROPS = {
    "X' = tau_3 - tau_4 + n_1 (S1)": lambda r: r["Xshift_form"] == "tau_3 - tau_4",
    "cuts 3,2,1 at ticks 1,2,3 (S2)": lambda r: r["cuts123"] == "3,2,1",
    "half day = signed exchange of seats 1 and 3 (S3, E_2 and E_4 fixed)": lambda r: r["halfday_pair"] == "1-3",
    "readings on seats exactly (1,0,-1,-2,-2,-2,-2) (S4)": lambda r: r["readE"] == "1 0 -1 -2 -2 -2 -2",
    "electron of copy 1 returns after 10": lambda r: r["e1_return"] == 10,
    "electron of copy 1 returns after 5": lambda r: r["e1_return"] == 5,
    "clock of 3 = the colour A2 (old frame)": lambda r: r["clock3_is_colour_A2"],
    "clock of 2 = the weak A1 (old frame)": lambda r: r["clock2_is_weak_A1"],
    "clock of 5 = the long arm (old frame)": lambda r: r["clock5_is_long_arm"],
    "g an involution": lambda r: r["g_involution"],
    "alpha_7 and alpha_8 both neutral (tick's frame)": lambda r: r["a7_neutral"] and r["a8_neutral"],
    "alpha_7 neutral (tick's frame)": lambda r: r["a7_neutral"],
    "alpha_8 neutral (tick's frame)": lambda r: r["a8_neutral"],
    "s_7 keeps all force labels": lambda r: r["s7_keeps_all"],
    "s_8 keeps all force labels": lambda r: r["s8_keeps_all"],
    "alpha_7 or alpha_8 in the turning A4": lambda r: r["a7_in_turning_A4"] or r["a8_in_turning_A4"],
    "alpha_7 of kind Q (3,2,Y'=1/6) and alpha_8 of kind Q": lambda r: r["a7_kind"] == "Q" and r["a8_kind"] == "Q",
}
def cover(bs):
    """prime subcubes (patterns with *) covering exactly the set"""
    cur = {b for b in bs}; primes = set()
    while cur:
        nxt = set(); used = set()
        for a in cur:
            for i in range(len(a)):
                if a[i] != "*":
                    o = a[:i] + ("1" if a[i] == "0" else "0") + a[i + 1:]
                    if o in cur: nxt.add(a[:i] + "*" + a[i + 1:]); used.add(a); used.add(o)
        primes |= cur - used; cur = nxt
    return sorted(primes)
POSP = {}
for nm, fn in PROPS.items():
    hit = [r["bits"] for r in ROWS if fn(r)]
    POSP[nm] = dict(n=len(hit), cube=cube(hit), bits=hit if len(hit) <= 16 else None, primes=cover(hit) if len(hit) > 16 else None)
# S1..S7 of run 1816, literal, recomputed from the table where the table has them, else from 1816's lists
all_table = [r["bits"] for r in ROWS if PROPS["X' = tau_3 - tau_4 + n_1 (S1)"](r) and PROPS["cuts 3,2,1 at ticks 1,2,3 (S2)"](r)
             and PROPS["half day = signed exchange of seats 1 and 3 (S3, E_2 and E_4 fixed)"](r) and PROPS["readings on seats exactly (1,0,-1,-2,-2,-2,-2) (S4)"](r)]
S5, S6, S7 = [S16[k] for k in S16 if k.startswith(("S5", "S6", "S7"))]
EVERY = sorted(set(all_table) & S5 & S6 & S7)
S16_all = sorted(set.intersection(*S16.values()))
assert EVERY == S16_all
# what else holds on those 8 (new columns)
ev_cols = {c: Counter(byb[b][c] for b in EVERY) for c in ("e1_return", "e1_f", "clock3_is_colour_A2", "clock2_is_weak_A1", "clock5_is_long_arm", "g_involution", "g_length", "a7_kind", "a8_kind", "a7_charges", "a8_charges", "newkind_oldE1", "newkind_oldE2", "newkind_oldE3", "newkind_oldE4", "s7_roots_keeping_labels", "s8_roots_keeping_labels", "clock2_roots_oldkind", "clock3_roots_oldkind", "clock5_oldkinds")}
# ---- constant columns, and columns constant over the special set etc.
SP = {nm: b for nm, b in SPEC.items()}
SPROWS = {nm: byb[b] for nm, b in SPEC.items()}
summary = dict(layers=LAY, n_cols=len(cols), n_prop_cols=len(PROP), const_cols=CONST, n_distinct_all=n_all, n_distinct_prop=n_prop, class_sizes=sorted(class_sizes.items()),
               DEC_PROP=[sname(s) for s in DEC_PROP], components=[sname(v) for v in comp.values()],
               dec={c: dict(bits=sname(RELEV[c]), n=NDIST[c]) for c in cols}, groups={"%s | %d values" % (sname(k[0]), k[1]): v for k, v in groups.items()},
               bundles=BUN, inversion=INV, positions=POSP, every=EVERY, ev_cols={c: dict(v) for c, v in ev_cols.items()}, special=SP,
               a7a8_kinds=dict(Counter((r["a7_kind"], r["a8_kind"]) for r in ROWS).most_common()) if False else {str(k): v for k, v in Counter((r["a7_kind"], r["a8_kind"]) for r in ROWS).most_common()},
               a7_charges=dict(Counter(r["a7_charges"] for r in ROWS)), a8_charges=dict(Counter(r["a8_charges"] for r in ROWS)), theta_charges=dict(Counter(r["theta_charges"] for r in ROWS)),
               s7_keep=dict(Counter(r["s7_roots_keeping_labels"] for r in ROWS)), s8_keep=dict(Counter(r["s8_roots_keeping_labels"] for r in ROWS)),
               e_newkind={c: dict(Counter(r[c] for r in ROWS)) for c in ("newkind_oldE1", "newkind_oldE2", "newkind_oldE3", "newkind_oldE4")},
               g_len=dict(sorted(Counter(r["g_length"] for r in ROWS).items())), Xform=dict(Counter(r["Xshift_form"] for r in ROWS)),
               Xold=dict(Counter(r["Xshift_oldkind"] for r in ROWS)), halfday=dict(Counter((r["halfday"], r["halfday_pair"]) for r in ROWS).most_common()) if False else {str(k): v for k, v in Counter((r["halfday"], r["halfday_pair"]) for r in ROWS).items()},
               e1=dict(Counter((r["e1_f"], r["e1_return"]) for r in ROWS)) if False else {str(k): v for k, v in Counter((r["e1_f"], r["e1_return"]) for r in ROWS).items()},
               u1_ret=dict(Counter(r["u1_return_set"] for r in ROWS)), u1_same=dict(Counter(r["u1_f_all_same"] for r in ROWS)),
               nu1={str(k): v for k, v in Counter((r["nu1_f"], r["nu1_return"]) for r in ROWS).items()},
               readTau_lowest=dict(Counter(r["readTau_lowest"] for r in ROWS)), readTau_kind=dict(Counter(r["readTau_kind"] for r in ROWS)),
               cuts=dict(Counter(r["cuts123"] for r in ROWS)),
               clk3=dict(Counter(r["clock3_roots_oldkind"] for r in ROWS).most_common(12)), clk2=dict(Counter(r["clock2_roots_oldkind"] for r in ROWS).most_common(12)),
               clk5n=dict(Counter(r["clock5_n_oldkinds"] for r in ROWS)))
json.dump(summary, open(HERE + "/structure.json", "w"), indent=1, default=str)
if __name__ == "__main__":
    print("columns", len(cols), "const", CONST)
    print("distinct all columns:", n_all, "; property columns:", n_prop, "; class sizes (size,count):", sorted(class_sizes.items()))
    for nm, v in LAY.items(): print("LAYER", nm, v)
    print("decide property tuple:", [sname(s) for s in DEC_PROP], "components:", [sname(v) for v in comp.values()])
    for g, cs_ in sorted(groups.items(), key=lambda kv: (len(kv[0][0]), sname(kv[0][0]))): print(" ", sname(g[0]), g[1], cs_)
    for nm, v in BUN.items(): print("BUNDLE", nm, v)
    for nm, v in POSP.items(): print("POS", nm, v)
    print("every:", EVERY); print(ev_cols)
    for c, v in INV.items(): print("INV", c, v)
    for k in ("a7_charges", "a8_charges", "theta_charges", "a7a8_kinds", "s7_keep", "s8_keep", "e_newkind", "g_len", "Xform", "Xold", "halfday", "e1", "u1_ret", "u1_same", "nu1", "cuts", "clk3", "clk2", "clk5n"): print(k, summary[k])
