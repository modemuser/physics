"""run1369: the 240 roots and 8 wires of E8 sorted by the standard model's labels. Exact (Fractions).
Run from the repo root: .venv/bin/python sims/run1369/run.py
PUT IN (labels): E8 and its node order; node 1 and node 3 colour, node 2 weak; hypercharge reading A
(CRY-012/125); electric charge = T3 + hypercharge (CRY-028); the frame of eight wires (CRY-024);
the tower's four copies (Families.lab) as 'the sixteen' against their mirrors."""
import json, sys, itertools
from fractions import Fraction as F
from collections import defaultdict, Counter
sys.path.insert(0, '.')
from tower import e8, charges, wires

R = e8.ROOTS
n1, n2, n3 = e8.node(0), e8.node(1), e8.node(2)
P = e8.pair

# ---- labels ----
def colour(v): return (P(v, n1), P(v, n3))          # Dynkin labels of the colour triangle (nodes 1, 3)
def weak2(v): return P(v, n2)                       # twice T3
def T3(v): return F(P(v, n2), 2)
def hyper(v): return charges.hyper_A(v)
def elec(v): return charges.electric(v)

# hypercharge is a pairing with a vector of storey 4 blind to nodes 1,2,3 (check, exact)
def solve_Y():
    # y = sum_i c_i node_i (i<4), pair(y, node_j)=0 for j=0,1,2
    import sympy
    c = sympy.symbols('c0:4')
    y = list(c) + [0]*4
    eqs = [sum(y[i]*e8.CARTAN[i][j] for i in range(8)) for j in (0, 1, 2)]
    sol = sympy.solve(eqs, c[:3], dict=True)[0]
    return sol
try:
    import sympy
    sol = solve_Y()
    print("Y direction (c3 free):", sol)
except Exception as ex:
    print("no sympy", ex)
Yvec = (-2, -2, -2, 3, 0, 0, 0, 0)  # multiple of (-2,-2,-2,3,3)? checked below by pairing
# Hub: blind to nodes 1,2,3 within storey 4 : find by hand
for cand in [(2,0,0,0)]:
    pass
# direct search of the direction in storey 4 blind to nodes 1,2,3
import numpy as np
A = np.array(e8.CARTAN, dtype=float)
# y in span of nodes 1..4: (A y)_j = 0 for j=0,1,2
M = A[:3, :4]
u, s, vt = np.linalg.svd(M)
y4 = vt[-1]; y4 = y4 / np.abs(y4[np.abs(y4) > 1e-9]).min()
Y_dir = tuple(F(round(x*6), 6) for x in y4) + (0,)*4
ratios = set()
for v in R:
    pv = P(v, Y_dir)
    h = hyper(v)
    ratios.add((h / pv) if pv != 0 else ('zero-ok' if h == 0 else 'BAD'))
print("Y_dir", Y_dir, "hyper = const * pair(v,Y)? ratios:", ratios)
assert ratios == {F(-1, 3), 'zero-ok'} or ratios == {F(-1, 3)}

# ---- storey, slab, hub level, blocks ----
def storey(v): return e8.top(v)
W = {v: wires.to_wires(v) for v in R}
first4 = [v for v in R if all(W[v][k] == 0 for k in range(4, 8))]
second4 = [v for v in R if all(W[v][k] == 0 for k in range(4))]
print("first four", len(first4), "second four", len(second4),
      "first four = support nodes 2..5:", set(first4) == {v for v in R if v[0] == 0 and all(v[k] == 0 for k in (5, 6, 7))})
assert len(first4) == 24 and len(second4) == 24
in4 = set(first4) | set(second4)
# three blocks of 64: orbits of the 192 under mirrors in the 48 roots of the two fours
rest = [v for v in R if v not in in4]
cls = {}
for v in rest:
    if v in cls: continue
    orb = {v}; todo = [v]
    while todo:
        x = todo.pop()
        for r in in4:
            y = e8.mirror_root(r, x)
            y = tuple(int(t) for t in y)
            if y not in orb: orb.add(y); todo.append(y)
    k = len(cls and set(cls.values()))
    for x in orb: cls[x] = None
    for x in orb: cls[x] = ('orb', min(orb))
orbs = sorted(set(cls.values()), key=lambda o: R.index(o[1]) if False else e8.INDEX[o[1]])
# order: block 0 = the orbit of node 1's root (the chi), others by first root in the list
b0 = cls[e8.node(0)]
others = [o for o in orbs if o != b0]
order = [b0] + others
BLOCK = {}
for v in R:
    if v in first4: BLOCK[v] = 'first four'
    elif v in second4: BLOCK[v] = 'second four'
    else: BLOCK[v] = 'block %d' % order.index(cls[v])
print("blocks", Counter(BLOCK.values()))

# ---- copies of the sixteen ----
trip = lambda v: (v[5], v[6], v[7])
cnt = Counter(trip(v) for v in R)
copies = sorted(t for t, c in cnt.items() if c == 16)
LAB = [(1, 0, 0), (1, 1, 0), (1, 1, 1), (-3, -2, -1)]   # tower's four (Families.lab): the sixteen
print("copies", copies)
assert len(copies) == 8 and all(t in copies for t in LAB)
COPY = {v: trip(v) for v in R if trip(v) in copies}
def kind_of(t): return 'sixteen' if t in LAB else 'mirror'
# kind: the tower's four copies (Families.lab) are 'the sixteen'; the others their mirrors (checked: the
# mirror copy is exactly the negatives). The five-sign product of CRY-193 needs Lean's frames F_v0, S_v0
# (not the roof wires); it is not recomputed here except on slab 6 (tower/sixteen.py).
for t in copies:
    assert {tuple(-x for x in v) for v in R if COPY.get(v) == t} == {v for v in R if COPY.get(v) == tuple(-x for x in t)}
def hublevel(v): return v[3]

# ---- room: commutant of colour, weak, hypercharge ----
def neutral(v): return colour(v) == (0, 0) and weak2(v) == 0 and hyper(v) == 0
room = [v for v in R if neutral(v)]
print("room roots", len(room), Counter(storey(v) for v in room))
# simple roots of the room by a generic functional
import random
g = (F(1), F(3, 7), F(5, 11), F(7, 13), F(11, 17), F(13, 19), F(17, 23), F(19, 29))
pos = [v for v in room if sum(a*b for a, b in zip(v, g)) > 0]
posset = set(pos)
simple = [v for v in pos if not any(tuple(a-b for a, b in zip(v, w)) in posset for w in pos)]
print("room simple roots", simple)
assert len(simple) == 4
# put the four simple roots in chain order (adjacent = pairing -1), end with the smaller index first
adj = {i: [j for j in range(4) if j != i and P(simple[i], simple[j]) == -1] for i in range(4)}
ends = [i for i in range(4) if len(adj[i]) == 1]
chain = [min(ends)]
while len(chain) < 4:
    chain.append(next(j for j in adj[chain[-1]] if j not in chain))
simple = [simple[i] for i in chain]
print("room chain", simple)
def roomw(v): return tuple(P(v, s) for s in simple)   # Dynkin labels of the room's group

# ---- weights of irreps by Gelfand-Tsetlin ----
def gt_weights(shape):
    n = len(shape)
    out = Counter()
    def rec(row, acc):
        if len(row) == 1:
            sums = acc + [row[0]]
            # weight n_i = (row sum of level i) - (row sum of level i-1)
            ws = [sums[0]] + [sums[i] - sums[i-1] for i in range(1, n)]
            out[tuple(ws)] += 1
            return
        # next row interlaces
        ranges = [range(row[i+1], row[i]+1) for i in range(len(row)-1)]
        for nxt in itertools.product(*ranges):
            rec(list(nxt), acc + [sum(row)])
    # acc holds sums at levels n.. ; build properly instead
    def go(row, sums_top_down):
        if len(row) == 0:
            return
        pass
    # simple recursive: weight = differences of consecutive row sums
    res = Counter()
    def rec2(row, sums):
        sums = sums + [sum(row)]
        if len(row) == 1:
            s = sums[::-1]  # level1..level n
            ws = [s[0]] + [s[i]-s[i-1] for i in range(1, len(s))]
            res[tuple(ws)] += 1
            return
        ranges = [range(row[i+1], row[i]+1) for i in range(len(row)-1)]
        for nxt in itertools.product(*ranges):
            rec2(list(nxt), sums)
    rec2(list(shape), [])
    return res
def dynkin(ws): return tuple(ws[i]-ws[i+1] for i in range(len(ws)-1))
def shape_of(lab):
    return [sum(lab[i:]) for i in range(len(lab))] + [0]
_cache = {}
def irrep_weights(lab):
    lab = tuple(lab)
    if lab not in _cache:
        w = gt_weights(shape_of(lab))
        d = Counter()
        for k, m in w.items(): d[dynkin(k)] += m
        _cache[lab] = d
    return _cache[lab]
def dimof(lab): return sum(irrep_weights(lab).values())
assert dimof((1, 1)) == 8 and dimof((1, 0, 0, 0)) == 5 and dimof((0, 1, 0, 0)) == 10 and dimof((1,0,0,1)) == 24

# ---- peeling the 248 under colour x weak x hypercharge x room ----
def fullw(v): return colour(v) + (weak2(v), hyper(v)) + roomw(v)
weights = Counter(fullw(v) for v in R)
weights[(0, 0, 0, 0, 0, 0, 0, 0)] += 8          # the eight wires
assert all(m == 1 for k, m in weights.items() if any(k)) 
def prodweights(irr):
    c, w, y, s = irr            # c=(a,b) colour labels, w weak label, y hyper, s room labels (4)
    out = Counter()
    for wc, mc in irrep_weights(c).items():
        for ww, mw in irrep_weights((w,)).items():
            for ws, ms in irrep_weights(s).items():
                out[wc + ww + (y,) + ws] += mc * mw * ms
    return out
def height(k):
    a, b, w, y = k[0], k[1], k[2], k[3]
    # not used for dominance of Y: Y is inert. room height by rho-dual of A4: sum_i i(5-i)/2 c_i
    return F(a + b) + F(w, 2) + sum(F((i+1)*(4-i), 2) * k[4 + 1 + i] for i in range(4)) if False else None
def hgt(k):
    a, b, w = k[0], k[1], k[2]
    c = k[4:8]
    return F(a + b) + F(w, 2) + sum(F((i+1)*(4-i), 2) * c[i] for i in range(4))
pieces = []
rem = Counter(weights)
while True:
    dom = [k for k, m in rem.items() if m > 0 and k[0] >= 0 and k[1] >= 0 and k[2] >= 0 and all(x >= 0 for x in k[4:8])]
    if not dom:
        break
    k = max(dom, key=lambda k: (hgt(k), k))
    m = rem[k]
    irr = ((k[0], k[1]), k[2], k[3], tuple(k[4:8]))
    pw = prodweights(irr)
    for kk, mm in pw.items():
        rem[kk] -= m * mm
        assert rem[kk] >= 0, ("negative", irr, kk)
    pieces.append((irr, m))
assert all(m == 0 for m in rem.values())
tot = sum(m * sum(prodweights(i).values()) for i, m in pieces)
print("pieces under colour x weak x hyper x room:", tot)
for irr, m in pieces:
    print(irr, "x", m, "dim", sum(prodweights(irr).values()))

# ---- names ----
def fr(x):
    x = F(x)
    return str(x.numerator) if x.denominator == 1 else "%d/%d" % (x.numerator, x.denominator)
CNAME = {(0, 0): "1", (1, 0): "3", (0, 1): "3bar", (1, 1): "8", (2, 0): "6", (0, 2): "6bar"}
CPLAIN = {"1": "colour singlet", "3": "colour triplet", "3bar": "colour anti-triplet", "8": "colour octet"}
WPLAIN = {1: "weak singlet", 2: "weak doublet", 3: "weak triplet"}
def csize(c): return CNAME[tuple(c)]
def shorthand(c, w, y): return "(%s,%d)_{%s}" % (csize(c), w + 1, fr(y))
def plain(c, w, y):
    return "%s, %s, hypercharge %s" % (CPLAIN[csize(c)], WPLAIN[w + 1], fr(y))
KNOWN = {  # textbook names of one generation (a naming, put in; Up's own table in tower/sixteen.py)
    ((1, 0), 1, F(1, 6)): "quark doublet (u, d)",
    ((0, 1), 0, F(-2, 3)): "up antiquark (u^c)",
    ((0, 1), 0, F(1, 3)): "down antiquark (d^c)",
    ((0, 0), 1, F(-1, 2)): "lepton doublet (nu, e)",
    ((0, 0), 0, F(1)): "positron (e^c)",
    ((0, 0), 0, F(0)): "singlet (nu^c, or any neutral)",
    ((1, 0), 1, F(-5, 6)): "leptoquark carrier X,Y (3,2)",
    ((0, 1), 1, F(5, 6)): "leptoquark carrier X,Y conjugate",
}
# ---- assign every root to its piece and its room weight ----
piece_of_w = {}
pw_all = []
for pi, (irr, m) in enumerate(pieces):
    pw = prodweights(irr)
    pw_all.append(pw)
    for k, mm in pw.items():
        if any(k):
            assert k not in piece_of_w
            piece_of_w[k] = pi
assert all(fullw(v) in piece_of_w for v in R if any(fullw(v)))
assert not any(not any(fullw(v)) for v in R)
inst = {}   # (piece, room weight) -> root list
for v in R:
    k = fullw(v)
    inst.setdefault((piece_of_w[k], roomw(v)), []).append(v)
# wires: zero full weight states of each piece, per (piece, room weight 0)
wire_count = {}
for pi, pw in enumerate(pw_all):
    z = pw.get((0, 0, 0, 0, 0, 0, 0, 0)) if False else None
for pi, (irr, m) in enumerate(pieces):
    pw = pw_all[pi]
    zero = tuple(0 for _ in range(8))
    # zero full weight needs hypercharge 0: key has Y at position 3
    z = pw.get(zero, 0)
    if z: wire_count[pi] = z
assert sum(wire_count.values()) == 8, wire_count
print("wires per piece", wire_count)

# instances, with the wires added as instances with no roots where the room weight is nought
instances = []
for (pi, nu), roots in sorted(inst.items(), key=lambda kv: (kv[0][0], kv[0][1])):
    instances.append({"piece": pi, "nu": nu, "roots": roots, "wires": 0})
def inst_for(pi, nu):
    for i in instances:
        if i["piece"] == pi and i["nu"] == nu: return i
    return None
for pi, z in wire_count.items():
    i = inst_for(pi, (0, 0, 0, 0))
    if i is None:
        i = {"piece": pi, "nu": (0, 0, 0, 0), "roots": [], "wires": 0}; instances.append(i)
    i["wires"] += z
# the room adjoint has 4 wires as ONE state of weight nought four times: they are four singlet instances
for i in list(instances):
    irr = pieces[i["piece"]][0]
    c, w, y, sroom = irr
    i["rep"] = (tuple(c), w, F(y))
    i["dim"] = len(i["roots"]) + i["wires"]
print("instances", len(instances), "states", sum(i["dim"] for i in instances))

# split the room's four wires into four singlet instances
new = []
for i in instances:
    if not i["roots"] and i["wires"] > 1:
        for _ in range(i["wires"]):
            new.append(dict(i, wires=1, dim=1))
    else:
        new.append(i)
instances = new
print("instances after splitting wires:", len(instances), "states", sum(i["dim"] for i in instances))
assert sum(i["dim"] for i in instances) == 248 and len(instances) == 99

# ---- which instance is what ----
def role(i):
    irr = pieces[i["piece"]][0]
    c, w, y, sroom = irr
    # the standard model's own carriers: the adjoint pieces with trivial room rep: (8,1)0, (1,3)0, (1,1)0 at room weight nought
    if tuple(sroom) == (0, 0, 0, 0) and ((tuple(c), w, F(y)) in [((1, 1), 0, F(0)), ((0, 0), 2, F(0)), ((0, 0), 0, F(0))]):
        return "carrier"
    return None
copy_of_root = COPY
def copies_of(i): return sorted({COPY.get(v) for v in i["roots"]}, key=lambda t: (t is None, t))
for i in instances:
    cs = copies_of(i)
    i["copies"] = cs
    if role(i) == "carrier":
        i["kind"] = "carrier"
    elif i["roots"] and all(t is not None for t in cs):
        i["kind"] = "matter"
    else:
        i["kind"] = "other"
    i["partial_copy"] = bool(i["roots"]) and (any(t is not None for t in cs) and any(t is None for t in cs))
    i["multi_copy"] = len([t for t in cs if t is not None]) > 1
print("instances straddling a copy edge:", sum(i["partial_copy"] for i in instances), " in several copies:", sum(i["multi_copy"] for i in instances))
print("kinds:", Counter(i["kind"] for i in instances))
# does the matter of a copy fill whole copies? each copy's 16 roots as 6 instances
for t in copies:
    ins = [i for i in instances if t in i["copies"]]
    print(t, kind_of(t), [(shorthand(*i["rep"]), len(i["roots"])) for i in ins], sum(len(i["roots"]) for i in ins))

# ---- per-root rows ----
for n, i in enumerate(instances): i["id"] = n
inst_of_root = {}
for i in instances:
    for v in i["roots"]: inst_of_root[v] = i
def state_name(v, i):
    t = COPY.get(v)
    if t is None: return ""
    rep = i["rep"]; T = T3(v)
    base = {((1, 0), 1, F(1, 6)): ("u", "d"), ((0, 0), 1, F(-1, 2)): ("nu", "e"),
            ((0, 1), 0, F(-2, 3)): ("u^c",)*2, ((0, 1), 0, F(1, 3)): ("d^c",)*2,
            ((0, 0), 0, F(1)): ("e^c",)*2, ((0, 0), 0, F(0)): ("nu^c",)*2,
            ((0, 1), 1, F(-1, 6)): ("d-bar", "u-bar"), ((0, 1), 1, F(1, 6)): ("d-bar", "u-bar")}
    if kind_of(t) == "sixteen":
        k = (rep[0], rep[1], rep[2])
        if k in base: return base[k][0 if T >= 0 else 1]
        return ""
    return "mirror: conjugate of " + str(rep[0]) 
rows = []
for v in R:
    i = inst_of_root[v]
    c = colour(v)
    t = COPY.get(v)
    rows.append({
        "id": e8.INDEX[v], "root": list(v), "storey": storey(v), "slab": storey(v), "hub_level": hublevel(v),
        "block": BLOCK[v], "colour": list(c), "weak2": weak2(v), "T3": fr(T3(v)), "Y": fr(hyper(v)), "Q": fr(elec(v)),
        "multiplet": shorthand(*i["rep"]), "multiplet_id": i["id"], "room_weight": list(i["nu"]),
        "copy": list(t) if t else None, "copy_kind": kind_of(t) if t else None,
        "state": state_name(v, i), "kind": i["kind"]})
# wires
wire_rows = []
wi = 0
for i in instances:
    if i["wires"]:
        for _ in range(i["wires"]):
            role_w = ("colour wire" if i["rep"][0] == (1, 1) else "weak wire" if i["rep"][1] == 2 else
                      "hypercharge wire" if i["rep"] == ((0, 0), 0, F(0)) and pieces[i["piece"]][0][3] == (0, 0, 0, 0) else "room wire")
            wire_rows.append({"wire": wi, "role": role_w, "multiplet": shorthand(*i["rep"]), "multiplet_id": i["id"], "kind": i["kind"]}); wi += 1
assert len(wire_rows) == 8
print("wires:", Counter(w["role"] for w in wire_rows))

# ---- charge sums ----
def tot(vs, f): return sum((f(v) for v in vs), F(0))
print("sum of electric charge / hyper / T3 over the 240:", tot(R, elec), tot(R, hyper), tot(R, T3))
for t in copies:
    vs = [v for v in R if COPY.get(v) == t]
    assert tot(vs, elec) == 0 and tot(vs, hyper) == 0 and tot(vs, T3) == 0, t
print("each copy of 16 adds to nought in Q, Y, T3: yes (all 8)")
sumQ_inst = Counter()
for i in instances: sumQ_inst[(shorthand(*i["rep"]))] += 0
# charge of each multiplet = dim * Y (T3 sums to nought, wires charge nought)
assert all(tot(i["roots"], T3) == 0 for i in instances)
assert all(tot(i["roots"], elec) == F(len(i["roots"])) * i["rep"][2] for i in instances)
# adds to nought over the 48 matter multiplets together, over conjugate pairs, over all
assert sum(F(len(i["roots"])) * i["rep"][2] for i in instances) == 0

# ---- multiplet types ----
types = {}
for i in instances:
    types.setdefault(i["rep"], []).append(i)
def kinds_summary(lst):
    c = Counter()
    for i in lst:
        if i["kind"] == "matter":
            t = i["copies"][0]
            c["matter in a sixteen" if kind_of(t) == "sixteen" else "matter in a mirror sixteen"] += 1
        else: c[i["kind"]] += 1
    return dict(c)
mult = []
for rep, lst in sorted(types.items(), key=lambda kv: (-sum(i["dim"] for i in kv[1]), str(kv[0]))):
    stor = sorted({storey(v) for i in lst for v in i["roots"]})
    blks = Counter(BLOCK[v] for i in lst for v in i["roots"])
    first = {}
    c = rep[0]
    mult.append({
        "name_plain": plain(c, rep[1], rep[2]) + (" (%s)" % KNOWN[rep] if rep in KNOWN else ""),
        "shorthand": shorthand(*rep), "count": len(lst), "states_each": lst[0]["dim"] if len({i['dim'] for i in lst}) == 1 else sorted({i["dim"] for i in lst}),
        "roots_total": sum(len(i["roots"]) for i in lst), "wires_total": sum(i["wires"] for i in lst),
        "charges": sorted({fr(elec(v)) for i in lst for v in i["roots"]}) or ["0"],
        "storeys": stor, "blocks": dict(blks), "kind": ("carrier" if all(i["kind"] == "carrier" for i in lst) else
                  "matter" if all(i["kind"] == "matter" for i in lst) else "mixed"),
        "kinds_of_instances": kinds_summary(lst)})
print("\nMULTIPLET TYPES")
for m in mult:
    print(m["shorthand"], m["count"], "x", m["states_each"], "roots", m["roots_total"], "wires", m["wires_total"], m["kinds_of_instances"], "storeys", m["storeys"], m["blocks"], m["charges"])
assert sum(m["roots_total"] + m["wires_total"] for m in mult) == 248

# ---- by storey ----
by_storey = []
for n in range(1, 9):
    comp = Counter(); new = Counter(); newroots = len(e8.slab(n))
    for i in instances:
        if not i["roots"]: continue
        tops = [storey(v) for v in i["roots"]]
        if max(tops) <= n: comp[shorthand(*i["rep"])] += 1
        if min(tops) == n: new[shorthand(*i["rep"])] += 1
    # complete matter: sixteens complete
    sixteens_complete = [t for t in copies if all(storey(v) <= n for v in R if COPY.get(v) == t)]
    by_storey.append({"storey": n, "new_roots": newroots, "complete_instances_total": sum(comp.values()),
                      "complete_by_type": dict(comp), "first_appearing_by_type": dict(new),
                      "copies_complete": [list(t) for t in sixteens_complete],
                      "copies_started": [list(t) for t in copies if any(storey(v) <= n for v in R if COPY.get(v) == t)]})
for b in by_storey:
    print(b["storey"], "slab", b["new_roots"], "complete", b["complete_instances_total"], b["complete_by_type"], "first:", b["first_appearing_by_type"], "copies complete", b["copies_complete"])

# ---- the room ----
CM = [[P(a, b) for b in simple] for a in simple]
print("room Cartan matrix", CM)
room_rows = []
trans = Counter()
for r in room:
    for v in R:
        w = tuple(a + b for a, b in zip(v, r))
        if e8.is_root(w):
            t0, t1 = COPY.get(v), COPY.get(w)
            if t0 is not None:
                trans[(kind_of(t0), "same copy" if t1 == t0 else ("other copy of the same kind" if t1 is not None and kind_of(t1) == kind_of(t0) else ("mirror kind" if t1 is not None else "out of the copies")))] += 1
print("room generators (add a room root) acting on roots of copies:", dict(trans))
# which room roots lie in a copy
room_in_copy = [(v, COPY[v]) for v in room if v in COPY]
print("room roots lying in a copy:", len(room_in_copy), Counter(kind_of(t) for _, t in room_in_copy))
# for each room root r, reflection s_r image of copies
refl = Counter()
for r in room:
    for t in copies:
        imgs = {COPY.get(tuple(int(x) for x in e8.mirror_root(r, v))) for v in R if COPY.get(v) == t}
        if imgs == {t}: refl["fixed"] += 1
        elif len(imgs) == 1 and None not in imgs:
            tt = next(iter(imgs)); refl["to another copy of the same kind" if kind_of(tt) == kind_of(t) else "to a mirror-kind copy"] += 1
        else: refl["split / out of copies"] += 1
print("reflection in a room root, per (root, copy):", dict(refl))
# room weights (SU(5)' labels) of the copies' instances: the copy as a weight of the multiplicity space
for t in copies:
    ins = [i for i in instances if t in i["copies"]]
    print(t, kind_of(t), [(shorthand(*i["rep"]), i["nu"]) for i in ins])
# which piece each copy's instances belong to
print("pieces of copy (1,0,0):", [(pieces[i["piece"]][0]) for i in instances if (1, 0, 0) in i["copies"]])


# ---- what else: plain kinds of the 48 'other' instances ----
def plain_kind(i):
    rep = i["rep"]
    if i["kind"] == "carrier": return "the standard model's own carriers"
    if i["kind"] == "matter": return "matter of the sixteens"
    c, w, y = rep
    if w == 1 and csize(c) in ("3", "3bar") and abs(y) == F(5, 6): return "carriers that would turn a quark into a lepton (leptoquarks)"
    if c == (0, 0) and w == 1 and abs(y) == F(1, 2): return "colour singlet weak doublets with a lepton doublet's or a Higgs doublet's charges, outside the sixteens"
    if c == (0, 0) and w == 0 and y == 0: return "no charge under all three forces (singlets)"
    if csize(c) in ("3", "3bar") and w == 0 and abs(y) == F(1, 3): return "colour triplets, weak singlets at one third (the shape of d^c and of the SU(5) Higgs triplet), outside the sixteens"
    return "matter-shaped multiplets with no copy of the sixteen (the fifth weight of the room's five)"
groups = {}
for i in instances:
    g = plain_kind(i)
    d = groups.setdefault(g, {"instances": 0, "roots": 0, "wires": 0, "reps": Counter(), "storeys": set(), "blocks": Counter(), "ids": []})
    d["instances"] += 1; d["roots"] += len(i["roots"]); d["wires"] += i["wires"]; d["reps"][shorthand(*i["rep"])] += 1
    d["storeys"].update(storey(v) for v in i["roots"]); d["blocks"].update(BLOCK[v] for v in i["roots"]); d["ids"].append(i["id"])
for g, d in groups.items():
    print(g, "|", d["instances"], "instances", d["roots"], "roots", d["wires"], "wires", dict(d["reps"]), sorted(d["storeys"]), dict(d["blocks"]))
assert sum(d["roots"] + d["wires"] for d in groups.values()) == 248

# hub levels per type
for m in mult:
    pass
# room detail
room_detail = {
    "rank": 4, "roots": len(room), "root_system": "A4 (Cartan matrix of the chain of four simple roots below; 20 = 4*5 roots, all one length)",
    "cartan_matrix": CM, "simple_roots": [list(x) for x in simple],
    "roots_by_first_storey": dict(Counter(storey(v) for v in room)),
    "roots_by_block": dict(Counter(BLOCK[v] for v in room)),
    "roots_in_copies": {"sixteen": sum(1 for _, t in room_in_copy if kind_of(t) == "sixteen"), "mirror": sum(1 for _, t in room_in_copy if kind_of(t) == "mirror")},
    "wires": 4,
    "e8_under_forces_and_room": [{"colour_weak_hyper": shorthand(pieces[k][0][0], pieces[k][0][1], pieces[k][0][2]), "room_rep_dynkin": list(pieces[k][0][3]),
        "room_dim": dimof(pieces[k][0][3]), "dim": sum(prodweights(pieces[k][0]).values())} for k in range(len(pieces))],
    "adding_a_room_root_to_roots_of_copies": {"%s -> %s" % k: v for k, v in trans.items()},
    "reflection_in_a_room_root_per_root_and_copy": dict(refl),
    "copies_room_weights": {str(t): [{"mult": shorthand(*i["rep"]), "room_weight": list(i["nu"])} for i in instances if t in i["copies"]] for t in copies},
}
out = {
 "run": 1369,
 "searched": "registry find (room commutant SU(5); decomposition standard model E8; Higgs doublet; multiplet) and seen.py (Higgs; 5bar 10 SU(5) x SU(5)): no complete table of the 248 under the labels on the clean crystal; CRY-012/125 (hypercharge), CRY-013, 054, 193 (sixteen, copies), CRY-019/038 (room), CRY-042 (hub levels), CRY-061/120/122 (blocks of 64) are the pieces this puts in one place.",
 "put_in": [
   "E8 and its node order (CRY-026)",
   "colour label = pairings of a root with node 1 and with node 3 (Dynkin labels of the colour triangle); 'triplet' is the one containing the quark doublet of the tower's sixteen (CRY-027)",
   "weak label = pairing with node 2 (twice T3; T3 = half of it = first ceiling less half the hub's ceiling) (CRY-027)",
   "hypercharge = reading A (CRY-012, CRY-125): ceiling 4 less five sixths of the hub's ceiling = minus a third of the pairing with the direction of storey 4 blind to nodes 1, 2, 3 (checked on all 240)",
   "electric charge = T3 + hypercharge (CRY-028)",
   "the tower's four copies (Families.lab) are called the sixteen, their mirrors the others; which is called left is a convention (CRY-013)",
   "the roof's frame for first four and second four (CRY-024); the three blocks of 64 as the orbits of the 192 under the two fours' mirrors, block 0 the one holding node 1's root (CRY-061)",
   "the room's simple roots: chosen by a fixed generic functional (a choice of positive roots; a convention)",
   "names (quark doublet, lepton doublet, Higgs-like) are textbook names of charges, a reading"],
 "predictions": open('sims/run1369/lab_notes.md').read().split('## Predicted before')[1].split('##')[0].strip(),
 "multiplets": mult,
 "what_else_groups": {g: {"instances": d["instances"], "roots": d["roots"], "wires": d["wires"], "multiplets": dict(d["reps"]), "storeys": sorted(d["storeys"]), "blocks": dict(d["blocks"]), "instance_ids": d["ids"]} for g, d in groups.items()},
 "by_storey": by_storey,
 "the_room": room_detail,
 "instances": [{"id": i["id"], "multiplet": shorthand(*i["rep"]), "kind": i["kind"], "group": plain_kind(i),
                "copy": (list(i["copies"][0]) if i["kind"] == "matter" else None),
                "copy_kind": (kind_of(i["copies"][0]) if i["kind"] == "matter" else None),
                "dim": i["dim"], "roots": [e8.INDEX[v] for v in i["roots"]], "wires": i["wires"],
                "room_weight": list(i["nu"]), "storeys": sorted({storey(v) for v in i["roots"]}), "hub_levels": sorted({hublevel(v) for v in i["roots"]})} for i in instances],
 "roots": rows, "wires": wire_rows,
 "sums": {"states": 248, "roots": 240, "wires": 8, "instances": 99,
          "charge_sum_over_all_240": {"T3": "0", "Y": "0", "Q": "0"}, "each_copy_of_16_adds_to_nought_in_Q_Y_T3": True,
          "multiplet_charge_is_dim_times_Y_and_adds_to_nought_over_the_248": True},
 "failed_predictions": [],
 "slips": ["First try of the copies' kind through the roof's eight wires failed: the roof wires are not +-1/2 on half of each copy (the five-sign product of CRY-193 uses Lean's frames F_v0, S_v0). Kind is taken from the tower's four copies instead and the mirror relation is checked by negatives.",
           "First peeling failed because the room's four simple roots were not put in chain order; fixed by ordering the chain by pairing -1."],
}
json.dump(out, open('notes/storeys/the-240-sorted.json', 'w'), indent=1, default=str)
json.dump({k: out[k] for k in ("run", "sums", "multiplets", "what_else_groups")}, open('sims/run1369/results.json', 'w'), indent=1, default=str)
print("written")
