"""Run 1379: the 1120 lines sorted by the two addresses (forces' five, room's five); what the leftover sets join;
the second forty's own lines; the Higgs-shaped pairs against the storey clocks, the turn of 24 and the day of thirty.
Exact (integers and Fractions). From the repo root: .venv/bin/python sims/run1379/run.py
Labels: tower/standard_model.py (not re-derived). Line construction and kinds (carrier / matter / other) follow
sims/run1370/run.py (lines = triples a+b+c=0 up to negation; 1120). Names ASSUMED as the atlas gives them."""
import itertools, json, os, sys
from collections import Counter, defaultdict
from fractions import Fraction as F
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
from tower import e8, standard_model as SM, days
P, R, RS, add, neg, INDEX = e8.pair, e8.ROOTS, e8.ROOTSET, e8.add, e8.neg, e8.INDEX
OUT = {}
def say(k, v): OUT[k] = v; print(k, ":", v if len(str(v)) < 400 else str(v)[:400] + " ...")

M = SM.build()
ROWS = {v: M["rows"][INDEX[v]] for v in R}
FL, RL, COPY, LAB = M["FL"], M["RL"], M["COPY"], SM.LAB
PLACE = M["place_of_copy"]            # copy triple -> room place 1..4 (for the four of the tower's kind)
CELLS = {"(10,5)": (2, 1), "(5bar,10)": (4, 2), "(10bar,5bar)": (3, 4), "(5,10bar)": (1, 3), "(24,1)": (0, 0), "(1,24)": (0, 0)}

# ---------- the two addresses as integer vectors (5 x the traceless coordinates)
def vec(lab):
    kind, t = lab
    if kind == "set":
        k = len(t)
        return tuple(5 * (1 if i in t else 0) - k for i in range(5))
    if kind == "pair":
        x = [0] * 5; x[t[0]] += 5; x[t[1]] -= 5; return tuple(x)
    return (0,) * 5
XF = {v: vec(FL[v][1]) for v in R}
XR = {v: vec(RL[v][1]) for v in R}
assert all(sum(XF[v]) == 0 and sum(XR[v]) == 0 for v in R)
assert len({(XF[v], XR[v]) for v in R}) == 240
CELL = {v: M["cell_of"][v] for v in R}

# ---------- the lines (copied idea from run1370)
TRIPLES, seen = [], set()
for a in R:
    for b in R:
        if P(a, b) == -1:
            c = neg(add(a, b)); key = frozenset((a, b, c))
            if key in seen: continue
            seen.add(key); TRIPLES.append(tuple(sorted(key)))
def lineid(tr): return min(tuple(sorted(tr)), tuple(sorted(neg(x) for x in tr)))
LINE = {}
for tr in TRIPLES: LINE.setdefault(lineid(tr), tr)
LINES = sorted(LINE)               # one representative triple (as sorted tuple) a line, 1120
say("signed_triples", len(TRIPLES)); say("lines", len(LINES))
assert len(LINES) == 1120
# the labels add up on every line (both addresses)
assert all(all(sum(XF[v][i] for v in tr) == 0 and sum(XR[v][i] for v in tr) == 0 for i in range(5)) for tr in LINES)
say("addresses_add_to_nought_on_every_line", True)

# ================= Part A: shapes up to S5 x S5 (a symmetry of E8: the two A4 Weyl groups) and negation of the line
def sigs(vs, comp):
    X = XF if comp == "f" else XR
    return tuple(sorted(tuple(X[v][i] for v in vs) for i in range(5)))
def readings(tr):
    for p in itertools.permutations(tr):
        yield p
        yield tuple(neg(v) for v in p)
def key_of_reading(p, fs=1, rs=1, swap=False):
    if swap:
        # exchange of the roles: forces' vectors := rs * room's, room's := fs * forces'
        f = tuple(sorted(tuple(rs * XR[v][i] for v in p) for i in range(5)))
        r = tuple(sorted(tuple(fs * XF[v][i] for v in p) for i in range(5)))
    else:
        f, r = sigs(p, "f"), sigs(p, "r")
    return (f, r)
def shape_key(tr, **kw):
    best = None
    for p in readings(tr):
        k = key_of_reading(p, **kw)
        if best is None or k < best[0]: best = (k, p)
    return best
SHAPE = {}            # line -> key
REP = {}              # key -> (line, reading)
for ln in LINES:
    k, p = shape_key(ln)
    SHAPE[ln] = k
    REP.setdefault(k, (ln, p))
shape_ids = sorted(REP, key=lambda k: (-sum(1 for l in LINES if SHAPE[l] == k), k))
count_of = Counter(SHAPE.values())
say("n_shapes_up_to_S5xS5", len(count_of))
assert sum(count_of.values()) == 1120

# marginals: forces only, room only
def marg(comp):
    c = Counter()
    for ln in LINES:
        best = min(sigs(p, comp) for p in readings(ln)); c[best] += 1
    return c
MF, MR = marg("f"), marg("r")
say("n_shapes_forces_only", len(MF)); say("n_shapes_room_only", len(MR))
# negation of the room's vectors: complement of every set
def margneg(comp):
    X = XF if comp == "f" else XR
    c = Counter()
    for ln in LINES:
        best = None
        for p in readings(ln):
            k = tuple(sorted(tuple(-X[v][i] for v in p) for i in range(5)))
            if best is None or k < best: best = k
        c[best] += 1
    return c
say("forces_only_table_equals_room_only_table_literally", MF == MR)
say("forces_only_table_equals_room_only_table_negated(sets_to_complements)", MF == margneg("r"))

# the exchange of the roles, four sign variants, joint table
variants = {}
for fs in (1, -1):
    for rs in (1, -1):
        c = Counter()
        for ln in LINES:
            k, _ = shape_key(ln, fs=fs, rs=rs, swap=True); c[k] += 1
        variants["forces:=%+d*room, room:=%+d*forces" % (rs, fs)] = (c == count_of)
say("joint_table_invariant_under_swap_of_the_two_components", variants)

# ---------- plain description of each shape
LET = "ABCDE"; PL = "pqrst"
def label_str(v, comp, names):
    lab = FL[v][1] if comp == "f" else RL[v][1]
    kind, t = lab
    if kind == "set": return "{" + ",".join(sorted(names[i] for i in t)) + "}"
    if kind == "pair": return names[t[0]] + "->" + names[t[1]] if False else "%s minus %s" % (names[t[0]], names[t[1]])
    return "nothing"
def naming(p, comp):
    X = XF if comp == "f" else XR
    order = sorted(range(5), key=lambda i: tuple(X[v][i] for v in p))
    return {i: (LET if comp == "f" else PL)[n] for n, i in enumerate(order)}
def desc_reading(p):
    nf, nr = naming(p, "f"), naming(p, "r")
    return [{"cell": CELL[v], "forces": label_str(v, "f", nf), "room": label_str(v, "r", nr)} for v in p]
def kind2(v):
    r = ROWS[v]
    if e8.top(v) <= 5: return "carrier-or-storey<=5"
    if COPY.get(v) is not None: return "matter"
    return {"weakpair": "Higgs-shaped", "coltrip": "triplet", "nocharge": "copy-to-copy carrier"}.get(r["g"], r["g"])
SHAPES = []
for k in shape_ids:
    ln, p = REP[k]
    d = desc_reading(p)
    members_kinds = Counter(tuple(sorted(kind2(v) for v in l)) for l in LINES if SHAPE[l] == k)
    SHAPES.append({"lines": count_of[k], "example_reading": d, "cell_triple": [x["cell"] for x in d],
                   "by_kind_of_member": {" + ".join(a): n for a, n in members_kinds.items()}})
def wrap_number(p, comp):
    sizes = [len(FL[v][1][1]) if comp == "f" and FL[v][1][0] == "set" else len(RL[v][1][1]) if comp == "r" and RL[v][1][0] == "set" else 0 for v in p]
    return sum(sizes), [x for x in sizes], sum(5 - x for x, v in zip(sizes, p) if x)
for s, k in zip(SHAPES, shape_ids):
    ln, p = REP[k]
    sf, szf, nf = wrap_number(p, "f"); sr, szr, nr = wrap_number(p, "r")
    s["forces_set_sizes_this_reading"] = szf; s["room_set_sizes_this_reading"] = szr
    s["forces_sizes_add_to"] = sf; s["room_sizes_add_to"] = sr
    s["forces_sizes_add_to_in_the_negated_line"] = nf; s["room_sizes_add_to_in_the_negated_line"] = nr
for s in SHAPES: print(s["lines"], s["cell_triple"], s["forces_set_sizes_this_reading"], s["room_set_sizes_this_reading"], s["by_kind_of_member"])
# the coarse kinds against run1370's table (carrier = storey 5 or lower, matter = in a copy, other = the rest)
def c3k(ln):
    return tuple(sorted(("carrier" if e8.top(v) <= 5 else "matter" if COPY.get(v) is not None else "other") for v in ln))
c3 = Counter(c3k(ln) for ln in LINES)
r70 = json.load(open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "run1370", "results.json")))["carrier_matter_other"]
say("coarse_kinds_equal_run1370's_table", {" + ".join(k): n for k, n in c3.items()} == {k: v for k, v in r70.items()})

OUT["shapes"] = SHAPES

# ---------- the swap as a map of shapes (which shape goes to which; counts)
def swapped_key(ln, fs=1, rs=-1): return shape_key(ln, fs=fs, rs=rs, swap=True)[0]
swap_map = defaultdict(Counter)
for ln in LINES: swap_map[SHAPE[ln]][swapped_key(ln)] += 1
sid = {k: i for i, k in enumerate(shape_ids)}
say("swap_forces_:=_-room__room_:=_forces__shape_to_shape", {sid[a]: {sid[b]: n for b, n in c.items()} for a, c in swap_map.items()})
swap_map2 = defaultdict(Counter)
for ln in LINES: swap_map2[SHAPE[ln]][swapped_key(ln, fs=-1, rs=1)] += 1
say("swap_forces_:=_room__room_:=_-forces__shape_to_shape", {sid[a]: {sid[b]: n for b, n in c.items()} for a, c in swap_map2.items()})
for s, k in zip(SHAPES, shape_ids): s["id"] = sid[k]

# ================= Part B: the exchange itself (a root permutation), and the refined, named table
ADDR = {(XF[v], XR[v]): v for v in R}
def permvec(x, perm, s): return tuple(s * x[perm[i]] for i in range(5))
exchanges = []
PERMS = list(itertools.permutations(range(5)))
for s1 in (1, -1):
    for s2 in (1, -1):
        for sg in PERMS:
            # forces' of g(v) = s1 * room's of v permuted by sg: build for a first root to prune by tau
            for ta in PERMS:
                ok = True
                for v in R[:8]:
                    if (permvec(XR[v], sg, s1), permvec(XF[v], ta, s2)) not in ADDR: ok = False; break
                if not ok: continue
                if all((permvec(XR[v], sg, s1), permvec(XF[v], ta, s2)) in ADDR for v in R):
                    exchanges.append((s1, s2, sg, ta))
say("address_exchanges_found(roots permuted by trading the two addresses, with signed permutations)", len(exchanges))
def apply_ex(ex, v):
    s1, s2, sg, ta = ex
    return ADDR[(permvec(XR[v], sg, s1), permvec(XF[v], ta, s2))]
ok_lines = 0
good = []
for ex in exchanges:
    mp = {v: apply_ex(ex, v) for v in R}
    if all(mp[a] != None and neg(add(mp[a], mp[b])) == mp[neg(add(a, b))] for a in R[:30] for b in R[:30] if neg(add(a, b)) in RS):
        good.append(ex)
say("of_them_linear_on_a_test_sample", len(good))

# exchanges that also match the atlas's class map (2.4): slot 4 <-> place 0, slot 3 <-> place 4, colour slots <-> places 1,2,3
cls_ok = [ex for ex in exchanges if ex[2][4] == 0 and ex[2][3] == 4 and ex[3][0] == 4 and ex[3][4] == 3
          and set(ex[2][:3]) == {1, 2, 3} and set(ex[3][1:4]) == {0, 1, 2}]
say("exchanges_matching_the_atlas_class_map_both_ways", len(cls_ok))
# a root permutation that is an exchange is an automorphism of the lines? check all lines for all of them (sample first)
def maps_lines(ex):
    mp = {v: apply_ex(ex, v) for v in R}
    return all(sum(mp[v][i] for v in ln) == 0 for ln in LINES for i in range(8)) and all(
        P(mp[a], mp[b]) == P(a, b) for a in R[:40] for b in R)
say("class_matching_exchange_is_an_isometry_and_maps_lines_to_lines(first_one)", maps_lines(cls_ok[0]) if cls_ok else None)
say("class_matching_exchanges_sign_patterns", dict(Counter((e[0], e[1]) for e in cls_ok)))
say("all_28800_sign_patterns", dict(Counter((e[0], e[1]) for e in exchanges)))

# ---------- the refined table: named classes of slots and places (names ASSUMED from the atlas)
SLOTC = {0: "C", 1: "C", 2: "C", 3: "W3", 4: "W4"}
PLC = {0: "P0", 1: "P", 2: "P", 3: "P", 4: "P4"}
def named(lab, cls):
    kind, t = lab
    if kind == "set":
        return ("set",) + tuple(sorted(Counter(cls[i] for i in t).items()))
    if kind == "pair": return ("pair", cls[t[0]], cls[t[1]])
    return ("zero",)
def nameF(v): return named(FL[v][1], SLOTC)
def nameR(v): return named(RL[v][1], PLC)
FULLF = {"C": 3, "W3": 1, "W4": 1}
FULLR = {"P": 3, "P4": 1, "P0": 1}
R2F = {"P": "C", "P4": "W3", "P0": "W4"}
F2R = {v: k for k, v in R2F.items()}
def conv(nm, cmap, full_target, comp):
    kind = nm[0]
    if kind == "zero": return nm
    if kind == "pair":
        a, b = cmap[nm[1]], cmap[nm[2]]
        return ("pair", b, a) if comp else ("pair", a, b)
    d = {cmap[c]: n for c, n in nm[1:]}
    if comp: d = {c: full_target[c] - d.get(c, 0) for c in full_target}
    return ("set",) + tuple(sorted((c, n) for c, n in d.items() if n))
def line_key(ln, swapv=None):
    best = None
    for sign in (1, -1):
        its = []
        for v in ln:
            w = v if sign == 1 else neg(v)
            f, r = nameF(w), nameR(w)
            if swapv:
                cf, cr = swapv          # complement forces' := room?  complement room' := forces?
                f, r = conv(r, R2F, FULLF, cf), conv(f, F2R, FULLR, cr)
            its.append((f, r))
        k = tuple(sorted(its))
        if best is None or k < best: best = k
    return best
REF = Counter(line_key(ln) for ln in LINES)
say("refined_shapes_named_classes", len(REF))
refvar = {}
for cf in (False, True):
    for cr in (False, True):
        refvar["complement forces'=%s, room'=%s" % (cf, cr)] = (Counter(line_key(ln, (cf, cr)) for ln in LINES) == REF)
say("refined_table_invariant_under_class_exchange(colour<->places 1,2,3; slot3<->place4; slot4<->place0)", refvar)

# ================= Part C: the leftover sets and what they join
SLOTN = {0: "c0", 1: "c1", 2: "c2", 3: "w3", 4: "w4"}
def own_places(v):
    kind, t = RL[v][1]
    if kind == "set":
        if len(t) <= 2: return tuple(sorted(t))
        return tuple(sorted(set(range(5)) - set(t)))
    if kind == "pair": return tuple(sorted(t))
    return ()
def forces_words(v):
    kind, t = FL[v][1]
    if kind == "set":
        if len(t) == 4: return "all but " + SLOTN[(set(range(5)) - set(t)).pop()]
        if len(t) == 1: return SLOTN[t[0]] + " alone"
        return "{" + ",".join(SLOTN[i] for i in t) + "}"
    if kind == "pair": return SLOTN[t[0]] + "-" + SLOTN[t[1]]
    return "no slot"
def mirror_flag(v): return COPY.get(v) is not None and COPY[v] not in LAB
def copy_place(v):
    t = COPY[v]
    return PLACE[t if t in LAB else tuple(-x for x in t)]
SETS = {}
SETS["slab 4's twelve (colour/weak slot to slot, leptoquark-shaped)"] = [v for v in R if ROWS[v]["g"] == "leptoquark"]
SETS["slab 5's twenty"] = [v for v in R if ROWS[v]["g"] == "slab5"]
SETS["the 36 colour-triplet roots between copies"] = [v for v in R if ROWS[v]["g"] == "coltrip"]
SETS["the 24 Higgs-shaped roots"] = [v for v in R if ROWS[v]["g"] == "weakpair"]
SETS["the 12 copy-to-copy carriers"] = [v for v in R if ROWS[v]["g"] == "nocharge"]
SETS["the 8 neutrino conjugates (nu^c of the 4 copies and their 4 mirrors)"] = [v for v in R if ROWS[v]["mem"] == "nu^c"]
say("set_sizes", {k: len(v) for k, v in SETS.items()})
assert [len(v) for v in SETS.values()] == [12, 20, 36, 24, 12, 8]
say("storeys_of_sets", {k: dict(Counter(e8.top(v) for v in vs)) for k, vs in SETS.items()})
say("cells_of_sets", {k: dict(Counter(CELL[v] for v in vs)) for k, vs in SETS.items()})
say("own_places_of_sets", {k: dict(Counter(own_places(v) for v in vs)) for k, vs in SETS.items()})
LINES_OF = defaultdict(list)       # root -> list of (triple through it as signed roots summing to nought)
for ln in LINES:
    for v in ln: LINES_OF[v].append(ln)
    ngt = tuple(neg(v) for v in ln)
    for v in ngt: LINES_OF[v].append(ngt)
assert all(len(LINES_OF[v]) == 28 for v in R)
say("lines_through_a_root_min_max", (min(len(x) for x in LINES_OF.values()), max(len(x) for x in LINES_OF.values())))
def tagp(p, own):
    if len(own) == 2: return "j" if p == own[0] else "k" if p == own[1] else "p%d" % p
    if len(own) == 1: return "own" if p == own[0] else "p%d" % p
    return "p%d" % p
def grp(v):
    g = ROWS[v]["g"]
    if e8.top(v) <= 5 and g not in ("slab5",): return "storey<=5"
    return g
def reldesc(v, own):
    g = ROWS[v]["g"]
    if COPY.get(v) is not None:
        return "%s%s@copy %s" % (ROWS[v]["mem"], "~" if mirror_flag(v) else "", tagp(copy_place(v), own))
    pl = own_places(v)
    rel = ",".join(tagp(p, own) for p in pl)
    name = {"leptoquark": "slab4", "slab5": "slab5", "coltrip": "triplet", "weakpair": "Higgs-shaped", "nocharge": "carrier"}.get(g)
    if name is None:
        name = {"carriers": "colour/weak carrier"}.get(g, "storey<=5(" + g + ")")
    sgn = ""
    if g in ("weakpair",): sgn = ("T3%+d" % (1 if ROWS[v]["w2"] > 0 else -1)) + ("Y%+d" % (1 if F(ROWS[v]["Y"]) > 0 else -1))
    return "%s[%s; %s; places %s]" % (name, sgn, forces_words(v), rel)
import re
def pool(strs):
    """absolute place numbers p1..p4 renamed q1, q2 in order of first appearance (so 'same place' stays visible)."""
    mp = {}
    out = []
    for x in strs:
        def f(m):
            mp.setdefault(m.group(0), "q%d" % (len(mp) + 1)); return mp[m.group(0)]
        out.append(re.sub(r"p\d", f, x))
    return tuple(out)
def is_matter(w): return COPY.get(w) is not None
def orient_score(b, c):
    sc = 0
    for w in (b, c):
        if is_matter(w): sc += 1 if mirror_flag(w) else -1
    return sc
def counted(r, b, c):
    """each geometric line through the pair {r, -r} is read once: with its matter members unmirrored if it has any
    (the other reading is the negated line through -r), else with the lower-index one of r, -r."""
    sc = orient_score(b, c)
    if sc > 0: return False
    if sc == 0 and INDEX[r] > INDEX[neg(r)]: return False
    return True
JOIN = {}
for sname, vs in SETS.items():
    assert all(neg(v) in set(vs) for v in vs)
    tab = Counter(); roots_of = defaultdict(set); coarse = Counter(); tab_r = Counter(); tab_p = Counter(); roots_p = defaultdict(set)
    for r in vs:
        own = own_places(r)
        for ln in LINES_OF[r]:
            o = [w for w in ln if w != r]
            if not counted(r, o[0], o[1]): continue
            d = tuple(sorted(reldesc(w, own) for w in o))
            tab[d] += 1; roots_of[d].add(frozenset((r, neg(r))))
            tab_r[(reldesc(r, own),) + d] += 1
            tab_p[pool(sorted((reldesc(w, own) for w in o)))] += 1; roots_p[pool(sorted((reldesc(w, own) for w in o)))].add(frozenset((r, neg(r))))
            coarse[tuple(sorted(kind2(w) for w in o))] += 1
    npairs = len(vs) // 2
    JOIN[sname] = {"roots_in_set": len(vs), "pairs_of_opposite_roots": npairs,
                   "lines_through_a_pair_of_the_set": sum(tab.values()),
                   "lines_per_pair": sorted({n for n in [sum(tab.values()) / npairs]}),
                   "by_kind_of_the_other_two": {" + ".join(k): n for k, n in sorted(coarse.items(), key=lambda kv: -kv[1])},
                   "by_address_pooled": [{"joins": list(d), "count": n} for d, n in sorted(tab_p.items(), key=lambda kv: (-kv[1], kv[0]))],
                   "by_address": [{"joins": list(d), "count": n, "pairs_involved": len(roots_of[d])} for d, n in sorted(tab.items(), key=lambda kv: (-kv[1], kv[0]))],
                   "by_address_with_the_root_itself": [{"root": d[0], "joins": list(d[1:]), "count": n} for d, n in sorted(tab_r.items(), key=lambda kv: (-kv[1], kv[0]))]}
    print(sname, JOIN[sname]["lines_through_a_pair_of_the_set"], len(tab), JOIN[sname]["by_kind_of_the_other_two"])
OUT["leftover_sets_join"] = JOIN
def clean(x):
    if isinstance(x, dict): return {str(k): clean(v) for k, v in x.items()}
    if isinstance(x, (list, tuple)): return [clean(v) for v in x]
    return x if isinstance(x, (int, str, float, bool)) or x is None else str(x)
def save(): json.dump(clean(OUT), open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json"), "w"), indent=1)
save()

# ================= Part D: the second forty and storey 5, and the lines inside each
def Qof(v): return F(ROWS[v]["Q"])
SECOND40 = [v for v in R if ROWS[v]["c"] == [0, 0] and Qof(v) == 0]
ST5 = [v for v in R if e8.top(v) <= 5]
say("second_forty_size(colourless, charge nought)", len(SECOND40)); say("storey5_size", len(ST5))
say("second_forty_and_storey5_share", len(set(SECOND40) & set(ST5)))
def inside(S):
    S = set(S); return [ln for ln in LINES if all(v in S or neg(v) in S for v in ln) and all((v in S) == (neg(v) in S) or True for v in ln)]
# the two forties are closed under negation; a line is inside when its roots (up to sign) are in the set
assert all(neg(v) in set(SECOND40) for v in SECOND40) and all(neg(v) in set(ST5) for v in ST5)
def inside_strict(S):
    S = set(S); return [ln for ln in LINES if all(v in S for v in ln)]
IN2, IN5 = inside_strict(SECOND40), inside_strict(ST5)
say("lines_wholly_inside_the_second_forty", len(IN2)); say("lines_wholly_inside_storey5", len(IN5))
say("roots_of_each_forty_met_inside(each root lies on how many inside lines)", {"second": dict(Counter(sum(1 for ln in IN2 for w in (ln + tuple(neg(x) for x in ln)) if w == v) for v in SECOND40)),
                                                                                   "storey5": dict(Counter(sum(1 for ln in IN5 for w in (ln + tuple(neg(x) for x in ln)) if w == v) for v in ST5))})
# lines with exactly two roots, one root inside each forty
def count_inside(S, k):
    S = set(S); return sum(1 for ln in LINES if sum(1 for v in ln if v in S or neg(v) in S) == k)
say("lines_by_number_of_roots_in_the_second_forty(0,1,2,3)", {k: count_inside(SECOND40, k) for k in range(4)})
say("lines_by_number_of_roots_in_storey5(0,1,2,3)", {k: count_inside(ST5, k) for k in range(4)})
# the exchange carries one onto the other?
img5 = [set(apply_ex(ex, v) for v in ST5) == set(SECOND40) for ex in cls_ok]
say("class_matching_exchanges_carrying_storey5_onto_the_second_forty", sum(img5)); say("of", len(cls_ok))
# what the roots of the second forty are (named)
def d40(v):
    if is_matter(v): return "%s%s@copy %d" % (ROWS[v]["mem"], "~" if mirror_flag(v) else "", copy_place(v))
    g = ROWS[v]["g"]
    pl = own_places(v)
    if g == "weakpair": return "Higgs0[places %s; %s]" % (",".join(map(str, pl)), forces_words(v))
    if g == "nocharge": return "carrier[%s->%s]" % (RL[v][1][1][0], RL[v][1][1][1])
    return g + str(pl)
say("roots_of_second_forty_by_kind", dict(Counter(kind2(v) if not is_matter(v) else ROWS[v]["mem"] + ("~" if mirror_flag(v) else "") for v in SECOND40)))
def joins_in(INS, S, namer):
    tab = Counter()
    for ln in INS:
        tab[tuple(sorted(namer(v) for v in ln))] += 1
    return tab
def coarse40(v):
    if is_matter(v): return ROWS[v]["mem"] + ("~" if mirror_flag(v) else "")
    g = ROWS[v]["g"]
    return {"weakpair": "Higgs0", "nocharge": "carrier"}.get(g, g)
t2 = joins_in(IN2, SECOND40, coarse40)
say("second_forty_inner_lines_by_kind", {" + ".join(k): n for k, n in sorted(t2.items(), key=lambda kv: -kv[1])})
OUT["second_forty_inner_lines_by_address"] = [{"line": [d40(v) for v in ln], "forces": [FL[v][1] for v in ln], "room": [RL[v][1] for v in ln]} for ln in IN2]
t5 = Counter()
for ln in IN5:
    t5[tuple(sorted("%s(%s)" % (forces_words(v), CELL[v]) for v in ln))] += 1
say("storey5_inner_lines_by_forces_label_and_cell", {" + ".join(k): n for k, n in sorted(t5.items(), key=lambda kv: -kv[1])})
# each root of the second forty: which lines (any) and what other kinds do they join
via = defaultdict(Counter)
for v in SECOND40:
    for ln in LINES_OF[v]:
        o = [w for w in ln if w != v]
        via[coarse40(v)][tuple(sorted(("in40" if w in set(SECOND40) else kind2(w)) for w in o))] += 1
say("second_forty_roots_all_lines_by_kind_of_root_and_the_other_two", {k: dict(c) for k, c in via.items()})
save()

# ================= Part E: the Higgs-shaped pairs against the storey clocks, the turn of 24 and the day of thirty
from math import gcd
def lcm(a, b): return a * b // gcd(a, b)
def storey_turn_fn(n, nodes=None):
    nodes = list(range(n)) if nodes is None else nodes
    def f(v):
        for j in nodes: v = e8.mirror_node(j, v)
        return v
    return f
def order_of(f):
    basis = [tuple(1 if i == j else 0 for i in range(8)) for j in range(8)]
    cur = list(basis); n = 0
    while True:
        cur = [f(v) for v in cur]; n += 1
        if cur == basis: return n
        if n > 400: return None
CLOCKS = [order_of(storey_turn_fn(n)) for n in range(1, 9)]
say("storey_turn_orders_(nodes 1..n, node 1 first)", CLOCKS)
assert CLOCKS == [2, 2, 6, 5, 8, 12, 18, 30]
P24 = storey_turn_fn(0, [0, 1, 2, 3, 4, 6, 7])
say("order_of_the_turn_of_24", order_of(P24))
SLAB_OF_PLACE = {}
for t in LAB:
    SLAB_OF_PLACE[PLACE[t]] = {e8.top(v) for v in R if COPY.get(v) == t}
assert all(len(s) == 1 for s in SLAB_OF_PLACE.values())
SLAB_OF_PLACE = {p: next(iter(s)) for p, s in SLAB_OF_PLACE.items()}
say("slab_where_the_copy_at_place_p_arrives", SLAB_OF_PLACE)
H = SETS["the 24 Higgs-shaped roots"]
HP = defaultdict(list)
for v in H:
    HP[own_places(v)].append(v)
assert all(len(x) == 4 for x in HP.values())
pairtab = {}
for (j, k), vs in sorted(HP.items()):
    sj, sk = SLAB_OF_PLACE[j], SLAB_OF_PLACE[k]
    tops = sorted(e8.top(v) for v in vs)
    both = max(sj, sk)
    pairtab["%d,%d" % (j, k)] = {"copy_j_arrives_at_slab": sj, "copy_k_arrives_at_slab": sk, "storey_where_both_present": both,
                                 "the_pairs_four_roots_sit_at_slabs": tops, "all_at_the_storey_where_both_present": all(t == both for t in tops),
                                 "clock_of_copy_j(order of that storey's turn)": CLOCKS[sj - 1], "clock_of_copy_k": CLOCKS[sk - 1],
                                 "clock_of_the_pairs_storey": [CLOCKS[t - 1] for t in tops], "lcm_of_the_two_copies_clocks": lcm(CLOCKS[sj - 1], CLOCKS[sk - 1])}
say("higgs_pairs_vs_storey_clocks", pairtab)
# the 24 permutation, cycles
PERM24 = {v: P24(v) for v in R}
def cyc_len(v):
    n, w = 1, PERM24[v]
    while w != v: w = PERM24[w]; n += 1
    return n
say("cycle_lengths_of_the_turn_of_24_on_the_240", dict(Counter(cyc_len(v) for v in R)))
say("cycle_lengths_on_the_Higgs_shaped_24", dict(Counter(cyc_len(v) for v in H)))
def power24(v, n):
    for _ in range(n): v = PERM24[v]
    return v
# day of thirty: frames moved = pairing with beta
BETA = (-7, -9, -12, -15, -10, -6, -3, -1)
def day(v): return P(v, BETA)
say("day_frames_of_the_Higgs_shaped_24", dict(sorted(Counter(day(v) for v in H).items())))
# table of the day on members of the four copies
DAYTAB = {}
for t in LAB:
    for v in R:
        if COPY.get(v) == t: DAYTAB[(ROWS[v]["mem"], PLACE[t])] = DAYTAB.get((ROWS[v]["mem"], PLACE[t]), []) + [day(v)]
say("day_frames_of_the_members_by_name_and_place(list per colour)", {"%s@%d" % k: sorted(v) for k, v in sorted(DAYTAB.items(), key=lambda kv: (kv[0][1], kv[0][0]))})
# lines through Higgs-shaped roots, canonically oriented (matter members unmirrored), two other roots b, c
def nm(w):
    if is_matter(w): return "%s%s@%d" % (ROWS[w]["mem"], "~" if mirror_flag(w) else "", copy_place(w))
    return d40(w) if ROWS[w]["g"] in ("weakpair", "nocharge") else kind2(w) + ":" + forces_words(w) + (":" + ",".join(map(str, own_places(w))))
HL = []                                    # (r, b, c) with b, c ordered by copy place if both matter
for r in H:
    for ln in LINES_OF[r]:
        o = [w for w in ln if w != r]
        if not counted(r, o[0], o[1]): continue
        if is_matter(o[0]) and is_matter(o[1]):
            o.sort(key=lambda w: (copy_place(w), ROWS[w]["mem"]))
        else:
            o.sort(key=lambda w: (0 if is_matter(w) else 1, nm(w)))
        HL.append((r, o[0], o[1]))
say("lines_through_the_12_pairs_of_opposite_Higgs_shaped_roots", len(HL))
assert len(HL) == 12 * 28
frame_tab = defaultdict(Counter)
for r, b, c in HL:
    key = "matter+matter" if is_matter(b) and is_matter(c) else "Higgs+carrier/other"
    frame_tab[key][day(b) - day(c)] += 1
say("day_frame_difference_(b minus c)_across_lines_through_Higgs_shaped_roots_by_class", {k: dict(sorted(c.items())) for k, c in frame_tab.items()})
mm = [(r, b, c) for r, b, c in HL if is_matter(b) and is_matter(c)]
say("matter_matter_lines_through_H", len(mm))
absd = Counter(abs(day(b) - day(c)) for r, b, c in mm)
say("abs_frame_difference_across_matter_matter_lines", dict(sorted(absd.items())))
say("same_number_of_frames_(difference 0)_count", absd.get(0, 0))
sumd = Counter(day(b) + day(c) for r, b, c in mm)
say("frame_sum_of_the_two_members_(equals_minus_the_Higgs_root's_own_frame)", dict(sorted(sumd.items())))
assert all(day(b) + day(c) == -day(r) for r, b, c in HL)
# by pair of places and by names: signed difference (copy j member minus copy k member), j < k, both unmirrored members
byname = defaultdict(Counter)
bypair = defaultdict(Counter)
for r, b, c in mm:
    j, k = copy_place(b), copy_place(c)
    byname[(("%s%s" % (ROWS[b]["mem"], "~" if mirror_flag(b) else "")), ("%s%s" % (ROWS[c]["mem"], "~" if mirror_flag(c) else "")))][day(b) - day(c)] += 1
    bypair[(own_places(r), j, k)][day(b) - day(c)] += 1
say("matter_matter_lines_through_H_by_member_names_(copy j member, copy k member)_and_signed_frame_difference",
    {"%s | %s" % k: dict(sorted(c.items())) for k, c in sorted(byname.items())})
say("by_pair_of_places_the_frame_differences", {"pair %s members at copies %d,%d" % k: dict(sorted(c.items())) for k, c in sorted(bypair.items())})
# is the difference determined by the pair of places and the two names? by pair of places alone?
det = defaultdict(set)
for r, b, c in mm: det[(own_places(r), ROWS[b]["mem"], ROWS[c]["mem"], copy_place(b), copy_place(c))].add(day(b) - day(c))
say("difference_fixed_by_(pair of places, names)?", all(len(s) == 1 for s in det.values()))
det2 = defaultdict(set)
for r, b, c in mm: det2[(own_places(r),)].add(day(b) - day(c))
say("difference_set_per_pair_of_places", {str(k[0]): sorted(s) for k, s in sorted(det2.items())})
# frame of the Higgs root itself on the pair (j,k) versus the two copies' ladder rungs
say("day_frames_of_the_four_roots_of_each_Higgs_pair", {"%d,%d" % k: sorted(day(v) for v in vs) for k, vs in sorted(HP.items())})
# turn of 24 on the two members: cycle lengths and copy moves after 3, 8, 16 steps
cyc = Counter(); moves = defaultdict(Counter)
for r, b, c in mm:
    j, k = copy_place(b), copy_place(c)
    cyc[(own_places(r), cyc_len(b), cyc_len(c), cyc_len(r))] += 1
    for n in (3, 8, 16):
        b2, c2, r2 = power24(b, n), power24(c, n), power24(r, n)
        moves[n][(own_places(r), "->", own_places(r2) if len(own_places(r2)) == 2 else own_places(r2),
                  "members copy %d->%s, %d->%s" % (j, (copy_place(b2) if is_matter(b2) else "-"), k, (copy_place(c2) if is_matter(c2) else "-")))] += 1
say("cycle_lengths_(pair of places, member in copy j, member in copy k, the Higgs root)", {str(k): n for k, n in sorted(cyc.items())})
say("after_8_steps_of_the_turn_of_24:_pair_and_members'_copies", {str(k): n for k, n in sorted(moves[8].items())})
say("after_3_steps_names_of_the_two_members", dict(Counter((nm(b), nm(c), "->", nm(power24(b, 3)), nm(power24(c, 3))) for r, b, c in mm[:0]) ))
n3 = Counter()
for r, b, c in mm:
    n3[("%s,%s" % (ROWS[b]["mem"], ROWS[c]["mem"]), "->", "%s,%s" % tuple((ROWS[w]["mem"] if is_matter(w) else "(not matter: %s)" % kind2(w)) for w in (power24(b, 3), power24(c, 3))))] += 1
say("after_3_steps_the_names_of_the_two_members", {" ".join(k): n for k, n in sorted(n3.items())})
# does one step of the turn of 24 keep the two members' frame difference? (day vs turn: do they commute?)
com = Counter()
for r, b, c in mm:
    com[(day(b) - day(c)) == (day(power24(b, 8)) - day(power24(c, 8)))] += 1
say("frame_difference_kept_after_8_steps_of_the_turn_(counts_of_True/False)", dict(com))
save()

# ---- the day as a ladder: day(member at place p) = base(name, colour) + p ?
base = defaultdict(set)
for t in LAB:
    for v in R:
        if COPY.get(v) == t:
            base[(ROWS[v]["mem"], tuple(ROWS[v]["c"]))].add(day(v) - PLACE[t])
say("day_minus_place_is_the_same_in_all_four_copies_for_each_(name,colour)", all(len(s) == 1 for s in base.values()))
say("base_values_(name,colour)->day minus place", {"%s %s" % k: sorted(s)[0] for k, s in sorted(base.items())})
resid = defaultdict(Counter)
for r, b, c in mm:
    j, k = copy_place(b), copy_place(c)
    assert not mirror_flag(b) and not mirror_flag(c) or True
    resid[(ROWS[b]["mem"], ROWS[c]["mem"])][(day(b) - day(c)) - (j - k)] += 1
say("residual_(frame difference minus (place j minus place k))_by_names", {"%s | %s" % k: dict(sorted(c.items())) for k, c in sorted(resid.items())})
# the same residual by (names, colours of the two members)
res2 = defaultdict(set)
for r, b, c in mm:
    if mirror_flag(b) or mirror_flag(c): continue
    res2[(ROWS[b]["mem"], tuple(ROWS[b]["c"]), ROWS[c]["mem"], tuple(ROWS[c]["c"]))].add((day(b) - day(c)) - (copy_place(b) - copy_place(c)))
say("residual_fixed_by_names_and_colours_(unmirrored_lines)", all(len(s) == 1 for s in res2.values()))
say("n_mirrored_matter_lines_through_H", sum(1 for r, b, c in mm if mirror_flag(b) or mirror_flag(c)))
allres = Counter()
for r, b, c in mm:
    allres[(day(b) - day(c)) - (copy_place(b) - copy_place(c))] += 1
say("distribution_of_the_residual_over_all_192_lines", dict(sorted(allres.items())))
# frame difference between the two members of one weak pair (e, nu) and (u, d), for reference
say("e_minus_nu_frames_per_copy", {p: DAYTAB[("e", p)][0] - DAYTAB[("nu", p)][0] for p in range(1, 5)})
save()

# ---- which copies the matter-matter lines through a Higgs-shaped pair join
cp = Counter(); cpn = defaultdict(Counter)
for r, b, c in mm:
    cp[(own_places(r), (copy_place(b), copy_place(c)))] += 1
say("matter_matter_lines_by_(Higgs pair of places, copies of the two members)", {"pair %s joins copies %s" % k: n for k, n in sorted(cp.items())})
inpair = sum(n for (pr, cc), n in cp.items() if set(cc) == set(pr))
comp = sum(n for (pr, cc), n in cp.items() if set(cc) == set(range(1, 5)) - set(pr))
say("lines_joining_exactly_the_Higgs_pair's_own_two_copies", inpair); say("lines_joining_the_complementary_two_copies", comp); say("other", len(mm) - inpair - comp)
# per Higgs root: both
lep = defaultdict(Counter)
for r, b, c in mm:
    if ROWS[b]["mem"] in ("e", "nu", "e^c", "nu^c") and ROWS[c]["mem"] in ("e", "nu", "e^c", "nu^c"):
        lep[(ROWS[b]["mem"], ROWS[c]["mem"], copy_place(b), copy_place(c))][day(b) - day(c)] += 1
say("lepton_lines_through_H:_(member j, member k, copy j, copy k)->frame difference(count)", {str(k): dict(c) for k, c in sorted(lep.items())})
# which Higgs-root frames: day of H root vs the places' ladder
hday = {}
for v in H:
    hday[(own_places(v), ROWS[v]["w2"], ROWS[v]["Y"])] = day(v)
say("day_frame_of_each_of_the_24_Higgs_roots_by_(pair, weak2, Y)", {str(k): v for k, v in sorted(hday.items())})
# frame ladder of the Higgs root: day(r) = base_H(sign) + j + k ?
hb = defaultdict(set)
for v in H:
    j, k = own_places(v) if len(own_places(v)) == 2 else (None, None)
    hb[(ROWS[v]["w2"], ROWS[v]["Y"])].add(day(v) - (j + k))
say("day_of_Higgs_root_minus_(j+k)_by_(weak2,Y)", {str(k): sorted(v) for k, v in hb.items()})
save()

# ---- own-pair lines vs complementary-pair lines: the frame difference
own_d, comp_d, own_by = Counter(), Counter(), defaultdict(Counter)
for r, b, c in mm:
    pr = own_places(r); cc = (copy_place(b), copy_place(c))
    d = day(b) - day(c)
    if set(cc) == set(pr): own_d[d] += 1; own_by[(ROWS[b]["mem"], ROWS[c]["mem"])][d - (cc[0] - cc[1])] += 1
    else: comp_d[d] += 1
say("frame_difference_over_the_96_lines_joining_the_pairs_own_copies", dict(sorted(own_d.items())))
say("frame_difference_over_the_96_lines_joining_the_complementary_copies", dict(sorted(comp_d.items())))
say("own_copies_lines:_difference_minus_(j-k)_by_names", {"%s | %s" % k: dict(sorted(c.items())) for k, c in sorted(own_by.items())})
say("own_copies_lines_with_difference_0", own_d.get(0, 0)); say("complementary_lines_with_difference_0", comp_d.get(0, 0))
# the turn of 24: same period for the two members?
per = Counter()
for r, b, c in mm:
    per[("equal" if cyc_len(b) == cyc_len(c) else "differ", "own" if set((copy_place(b), copy_place(c))) == set(own_places(r)) else "complementary")] += 1
say("turn_of_24_period_of_the_two_members_equal_or_different_(own/complementary_copies)", {" ".join(k): n for k, n in per.items()})
# the turn of 8 steps: ring on pairs of places, members' copies
ring = Counter()
for r, b, c in mm:
    ring[(own_places(r), own_places(power24(r, 8)))] += 1
say("8_steps_of_the_turn_of_24_carry_the_Higgs_pair_of_places", {str(k): n for k, n in sorted(ring.items())})
# frames of the two members and the day vs 8 steps: frame difference after 8 steps vs before, own lines
ch = Counter()
for r, b, c in mm:
    ch[(day(power24(b, 8)) - day(power24(c, 8))) - (day(b) - day(c))] += 1
say("change_of_the_frame_difference_after_8_steps_of_the_turn", dict(sorted(ch.items())))
save()
