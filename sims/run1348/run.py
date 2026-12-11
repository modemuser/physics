"""Run 1348: are the put-in choices one choice? Orbits of each choice under E8's mirrors,
what the chain of storeys leaves, and pairwise fixings. Exact: integer matrices for group
elements (acting on node coordinates), permutations of the 240 roots for group orders (sympy
Schreier-Sims). The group (order 696,729,600) is never enumerated: orbit-stabiliser, Schreier
generators, orders checked exactly. Run: nice -n 15 .venv/bin/python sims/run1348/run.py
"""
import sys, json, random, time, itertools
sys.path.insert(0, "<local-path>")
import numpy as np
from fractions import Fraction as F
from sympy.combinatorics import Permutation, PermutationGroup
from tower import e8, wires, sixteen, days

OUT = "<local-path>"
random.seed(1348)
T0 = time.time()
LOG = []


def say(*a):
    s = " ".join(str(x) for x in a)
    print(f"[{time.time()-T0:7.1f}s] {s}", flush=True)
    LOG.append(s)


# ---------------- the roots and the group
R = np.array(e8.ROOTS, dtype=np.int64)
KEYMUL = np.array([15 ** k for k in range(8)], dtype=np.int64)
KEYS = (R + 7) @ KEYMUL
KORD = np.argsort(KEYS)
KSORT = KEYS[KORD]
IDX = e8.INDEX


def perm_of(M):
    img = R @ M.T
    k = (img + 7) @ KEYMUL
    pos = np.searchsorted(KSORT, k)
    assert (KSORT[pos] == k).all()
    return KORD[pos]


class Gen:
    def __init__(self, M, Minv=None):
        self.M = np.array(M, dtype=np.int64)
        if Minv is None:
            Minv = np.rint(np.linalg.inv(self.M.astype(float))).astype(np.int64)
            assert (Minv @ self.M == np.eye(8, dtype=np.int64)).all()
        self.Minv = Minv
        self.perm = perm_of(self.M)
        self.pl = self.perm.tolist()


MIR = []
for j in range(8):
    M = np.array(e8.mat_of(lambda v, j=j: e8.mirror_node(j, v)), dtype=np.int64)
    MIR.append(Gen(M, M))
WORDER = 696729600


def sym_order(perms):
    return PermutationGroup([Permutation(list(map(int, p))) for p in perms]).order()


assert sym_order([g.perm for g in MIR]) == WORDER
say("W order confirmed by exact permutation-group count:", WORDER)

# ---------------- generic orbit and stabiliser
def orbit(obj0, gens, act, keep=False, cap=None):
    t = {obj0: (np.eye(8, dtype=np.int16), np.eye(8, dtype=np.int16))} if keep else {obj0: None}
    todo = [obj0]
    while todo:
        x = todo.pop()
        for g in gens:
            y = act(g, x)
            if y not in t:
                if keep:
                    tx, txi = t[x]
                    t[y] = ((g.M @ tx.astype(np.int64)).astype(np.int16),
                            (txi.astype(np.int64) @ g.Minv).astype(np.int16))
                else:
                    t[y] = None
                todo.append(y)
                if cap and len(t) > cap:
                    raise RuntimeError("orbit too large")
    return t


def stab(gens, order, obj0, act, tries=4000):
    """orbit size, generators of the stabiliser of obj0 in the group (given by gens, of known
    order), its order. Schreier generators in random order until the exact order is reached."""
    t = orbit(obj0, gens, act, keep=True)
    n = len(t)
    assert order % n == 0
    target = order // n
    if target == 1:
        return n, [], 1
    cand = [(x, gi) for x in t for gi in range(len(gens))]
    random.shuffle(cand)
    out, seen, grp, cur = [], set(), None, 1
    for (x, gi) in cand[:200000]:
        g = gens[gi]
        y = act(g, x)
        tx, txi = t[x]
        ty, tyi = t[y]
        S = tyi.astype(np.int64) @ g.M @ tx.astype(np.int64)
        if (S == np.eye(8, dtype=np.int64)).all():
            continue
        h = Gen(S)
        key = tuple(h.pl)
        if key in seen:
            continue
        seen.add(key)
        if grp is not None and grp.contains(Permutation(h.pl)):
            continue
        out.append(h)
        grp = PermutationGroup([Permutation(k.pl) for k in out])
        cur = grp.order()
        if cur == target:
            break
    assert cur == target, (cur, target)
    return n, out, target


# ---------------- actions
def act_set(g, s):
    pl = g.pl
    return frozenset(pl[i] for i in s)


def act_tuple(g, o):
    return tuple(act_any(g, c) for c in o)


def act_any(g, o):
    if isinstance(o, frozenset):
        if o and isinstance(next(iter(o)), frozenset):
            return frozenset(act_set(g, c) for c in o)
        return act_set(g, o)
    if isinstance(o, tuple):
        return act_tuple(g, o)
    raise TypeError


def act_vec(g, u):  # u: tuple of ints (a vector in node coordinates)
    return tuple(int(a) for a in g.M @ np.array(u, dtype=np.int64))


def norm_line(u):
    v = tuple(int(a) for a in u)
    w = tuple(-a for a in v)
    return max(v, w)


def act_frame(g, fr):
    return frozenset(norm_line(g.M @ np.array(u, dtype=np.int64)) for u in fr)


def act_root(g, i):
    return g.pl[i]


# ---------------- the objects (the tower's own choices)
ri = lambda v: IDX[tuple(v)]
n0 = e8.node
OBJ = {}
KIND = {}  # which action
# (a) colour (nodes 1,3) and weak (node 2)
col = frozenset(i for i, v in enumerate(e8.ROOTS) if all(v[k] == 0 for k in (1, 3, 4, 5, 6, 7)))
weak = frozenset({ri(n0(1)), ri(e8.neg(n0(1)))})
assert len(col) == 6
OBJ["a"] = (col, weak); KIND["a"] = act_any
# (b) the five wires of storey 5 cut into colour three | one | one
S5 = e8.storey(5)
wire_sets = []
for i in range(5):
    wire_sets.append(frozenset(ri(v) for v in S5 if wires.five(v)[i] != 0))
assert all(len(w) == 16 for w in wire_sets)
OBJ["b"] = (frozenset(wire_sets[:3]), wire_sets[3], wire_sets[4]); KIND["b"] = act_any
OBJ["b_D5"] = frozenset(ri(v) for v in S5); KIND["b_D5"] = act_set
# (c) the frame of eight wires (Bourbaki's, the tower's)
OBJ["c"] = frozenset(norm_line(u) for u in wires.UP); KIND["c"] = act_frame
# (d) the sixteen: upper half of slab 6
OBJ["d"] = frozenset(ri(v) for v in sixteen.UP); KIND["d"] = act_set
assert len(OBJ["d"]) == 16
# (e) hypercharge, two readings, as vectors u with f(v) = pair(u, v); six times, to be whole
CI = np.array(__import__("sympy").Matrix(e8.CARTAN).inv().tolist(), dtype=object)
def wt(k):
    return tuple(int(x) for x in CI[:, k])
w4, w5 = wt(3), wt(4)
assert all(e8.pair(v, w4) == v[3] and e8.pair(v, w5) == v[4] for v in e8.ROOTS)
UB = tuple(-5 * a for a in w4)                              # 6 * hyper_B
UA = tuple(6 * b - 5 * a for a, b in zip(w4, w5))           # 6 * hyper_A
for v in e8.ROOTS:
    assert F(e8.pair(UB, v), 6) == F(-5, 6) * v[3]
OBJ["eA"] = UA; KIND["eA"] = act_vec
OBJ["eB"] = UB; KIND["eB"] = act_vec
# (f) the day: the shift by the top root
OBJ["f"] = ri(e8.THETA); KIND["f"] = act_root
# (g) the chi: the first node's root, and its line
OBJ["g"] = ri(n0(0)); KIND["g"] = act_root
OBJ["g_line"] = frozenset({ri(n0(0)), ri(e8.neg(n0(0)))}); KIND["g_line"] = act_set
CHAIN = [frozenset(ri(v) for v in e8.storey(n)) for n in range(1, 8)]
NAMES = {"a": "which nodes are colour and weak (A2 of nodes 1,3 with A1 of node 2)",
         "b": "five wires of storey 5 cut into colour three, one, one (ordered 3|1|1)",
         "b_D5": "the D5 of storey 5 alone (no cut)",
         "c": "the frame of eight wires at the roof", "d": "the sixteen: upper half of slab 6",
         "eA": "hypercharge reading A (a vector), tower's", "eB": "hypercharge reading B (the ceiling of node 4)",
         "f": "the day: the shift by the top root", "g": "the chi: the root of node 1",
         "g_line": "the chi as a line (root and opposite)"}

RES = {"orbits": [], "after_chain": [], "pairs": [], "log": LOG}


def save():
    json.dump(RES, open(OUT, "w"), indent=1, default=str)


# ---------------- 1. orbits under W
WG = MIR
for k in ["g", "g_line", "f", "c", "a", "d", "b_D5", "eB", "eA", "b"]:
    t0 = time.time()
    t = orbit(OBJ[k], WG, KIND[k])
    n = len(t)
    assert WORDER % n == 0
    RES["orbits"].append({"choice": k, "object": NAMES[k], "orbit_size": n, "stabiliser_order": WORDER // n,
                          "method": "breadth-first search under the eight node mirrors; stabiliser = |W| / orbit"})
    say("orbit under W:", k, n, f"({time.time()-t0:.0f}s)")
    if k == "d":
        ORB_D = list(t)
    if k == "c":
        ORB_C = list(t)
    save()

# the chain
t0 = time.time()
G, order = WG, WORDER
chain_orbits = []
for n in range(7, 0, -1):
    o, G, order = stab(G, order, CHAIN[n - 1], act_set)
    chain_orbits.append((n, o, order))
    if not G:
        G = []
    say(f"chain: S{n} has {o} images under the group kept so far; stabiliser order now {order}")
GCH = G
CHORDER = order
RES["orbits"].append({"choice": "chain", "object": "the flag S1<...<S7<S8=E8 of storeys as sets of roots",
                      "orbit_size": WORDER // CHORDER, "stabiliser_order": CHORDER,
                      "method": "Schreier chain of stabilisers (S7 first), orders checked exactly with sympy; |W| / stabiliser",
                      "steps": chain_orbits})
RES["orbits"].append({"choice": "ordered base (the order of nodes with the nodes)", "object": "the eight simple roots in order",
                      "orbit_size": WORDER, "stabiliser_order": 1,
                      "method": "W acts faithfully on the span, so fixing eight independent vectors fixes the element: orbit = |W|"})
say("chain stabiliser order", CHORDER, "orbit of the chain", WORDER // CHORDER, f"({time.time()-t0:.0f}s)")
save()

# alike orderings of the nodes by Dynkin type sequence (an upper count of alike chains of one base)
NE = e8.EDGES
def sig(sub):
    sub = set(sub)
    comps, seen = [], set()
    for s in sub:
        if s in seen:
            continue
        stack, c = [s], set([s])
        while stack:
            a = stack.pop()
            for (x, y) in NE:
                for (p, q) in ((x, y), (y, x)):
                    if p == a and q in sub and q not in c:
                        c.add(q); stack.append(q)
        seen |= c
        comps.append(len(c))
    return tuple(sorted(comps))
def seqtype(order_):
    return tuple(sig(order_[:n]) for n in range(1, 9))
tower_seq = seqtype(tuple(range(1, 9)))
alike_orders = sum(1 for p in itertools.permutations(range(1, 9)) if seqtype(p) == tower_seq)
RES["orderings_same_type_sequence"] = {"of": 40320, "same_component_sizes_at_every_storey": alike_orders,
                                       "note": "an upper count of alike node orders for one base: component sizes of each prefix equal the tower's; whether each is also conjugate to the tower's chain is not tested"}
say("node orders with the tower's sequence of component sizes:", alike_orders, "of 40320")

# ---------------- 2. what the chain leaves
GRP_CH = GCH
def orb_under(gens, k, cap=None):
    return orbit(OBJ[k], gens, KIND[k], cap=cap)

for k in ["a", "b_D5", "b", "c", "d", "eA", "eB", "f", "g", "g_line"]:
    t = orb_under(GRP_CH, k)
    RES["after_chain"].append({"choice": k, "left": len(t), "object": NAMES[k]})
    say("after the chain:", k, "alike choices left:", len(t))
save()

# classes of candidates under the chain's stabiliser
def classes(cands, act, gens):
    cands = list(cands); seen = set(); out = []
    for c in cands:
        if c in seen:
            continue
        t = orbit(c, gens, act)
        seen |= set(t)
        out.append(len(t))
    return sorted(out, reverse=True)

CAND = {}
# frames: all 135
sq4, frames = wires.all_frames()
good = [f for f in frames if len(f) == 8 and wires.is_frame(f, 8)]
assert len(good) == 135
FR = [frozenset(norm_line(u) for u in f) for f in good]
ALIGNED = [fr for fr, f in zip(FR, good) if wires.aligned(f)]
assert len(ALIGNED) == 3 and OBJ["c"] in ALIGNED
RES["classes_after_chain"] = {}
cl = classes(FR, act_frame, GRP_CH)
RES["classes_after_chain"]["c: the 135 frames, orbit sizes under the chain's stabiliser"] = cl
tower_c = orb_under(GRP_CH, "c")
RES["classes_after_chain"]["c: the 3 aligned frames, orbit of the tower's under the chain's stabiliser"] = {
    "orbit_size": len(tower_c), "equals_the_aligned_three": set(tower_c) == set(ALIGNED)}
cl = classes(range(240), act_root, GRP_CH)
RES["classes_after_chain"]["f/g: the 240 roots, orbit sizes under the chain's stabiliser"] = cl
cand_d = [s for s in ORB_D if s <= frozenset(ri(v) for v in e8.slab(6))]
RES["classes_after_chain"]["d: the sixteen-sets of the W-orbit lying inside slab 6, orbit sizes under the chain's stabiliser"] = {
    "number_inside_slab_6": len(cand_d), "classes": classes(cand_d, act_set, GRP_CH)}
say("classes after the chain:", json.dumps(RES["classes_after_chain"], default=str)[:600])
save()

# ---------------- 3. pairs: fix X (under all of W), then what is left of Y
def pairs_under(label, base_gens, base_order, ks):
    for X in ks:
        t0 = time.time()
        o, GX, ox = stab(base_gens, base_order, OBJ[X], KIND[X])
        row = {"fix": label + X if label else X, "stabiliser_order": ox, "left": {}}
        for Y in ks:
            if Y == X:
                continue
            if ox == 1:
                row["left"][Y] = 1
                continue
            try:
                row["left"][Y] = len(orbit(OBJ[Y], GX, KIND[Y]))
            except Exception as e:
                row["left"][Y] = f"error {e}"
        RES["pairs"].append(row)
        say("pair", row["fix"], "stabiliser", ox, row["left"], f"({time.time()-t0:.0f}s)")
        save()

KS = ["a", "b", "c", "d", "eA", "eB", "f", "g"]
# chain plus one further thing
pairs_under("chain+", GRP_CH, CHORDER, KS)
# one thing alone (inside all of W), the cheap ones first
pairs_under("", WG, WORDER, ["c", "d", "g", "f", "a", "eA", "eB", "b"])
RES["done"] = True
save()
say("done")
