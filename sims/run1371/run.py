"""run1371: the room's five drawn like the forces' five; the chain of storeys on it; the exchange of the two fives.
Exact (Fractions). Run from the repo root: .venv/bin/python sims/run1371/run.py
Code copied (and shortened) from sims/run1369/run.py (root list, slots, copies of the sixteen, room as the roots
orthogonal to nodes 1 to 4). PUT IN (labels): E8 and the node order; the forces' A4 = storey 4 with its slots
(tower/wires.slots); colour = slots 0-2, weak = slots 3,4; room = roots orthogonal to nodes 1-4; room's five =
traceless weights of its simple-root chain, sign chosen for the textbook (10,5); numbering of places by arrival."""
import json, sys, itertools
from fractions import Fraction as F
from collections import defaultdict, Counter
sys.path.insert(0, '.')
from tower import e8, wires

R = e8.ROOTS
P = e8.pair
RS = set(R)
OUT = {}
def vsub(a, b): return tuple(x - y for x, y in zip(a, b))
def vadd(a, b): return tuple(x + y for x, y in zip(a, b))
def vscale(c, a): return tuple(c * x for x in a)
def fmt(v): return tuple(int(x) if F(x).denominator == 1 else str(F(x)) for x in v)
def apply_mat(M, v): return tuple(sum(M[i][k] * v[k] for k in range(8)) for i in range(8))
def mirror_mat(r):
    cols = [e8.mirror_root(r, e8.node(j)) for j in range(8)]
    return [[cols[j][i] for j in range(8)] for i in range(8)]
def matmul(A, B): return [[sum(A[i][k] * B[k][j] for k in range(8)) for j in range(8)] for i in range(8)]
IDM = [[F(int(i == j)) for j in range(8)] for i in range(8)]
def mat_eq(A, B): return all(A[i][j] == B[i][j] for i in range(8) for j in range(8))
def rank(M):
    M = [[F(x) for x in r] for r in M]; rk = 0
    for c in range(8):
        p = next((r for r in range(rk, len(M)) if M[r][c] != 0), None)
        if p is None: continue
        M[rk], M[p] = M[p], M[rk]
        for r in range(len(M)):
            if r != rk and M[r][c] != 0:
                f = M[r][c] / M[rk][c]
                M[r] = [a - f * b for a, b in zip(M[r], M[rk])]
        rk += 1
    return rk

# ---------- forces' five ----------
F_ROOTS = [v for v in R if e8.top(v) <= 4]
assert len(F_ROOTS) == 20
fnodes = [e8.node(0), e8.node(2), e8.node(3), e8.node(1)]      # chain 1,3,4,2  (a1..a4)
def traceless_wires(simple):
    """w_i with w_i - w_{i+1} = simple[i], sum nought (fractions, node coefficients)."""
    a = simple
    ws = []
    # w1 = (4a1+3a2+2a3+a4)/5, w_{i+1} = w_i - a_i
    w1 = tuple(F(4 * a[0][k] + 3 * a[1][k] + 2 * a[2][k] + a[3][k], 5) for k in range(8))
    ws = [w1]
    for i in range(4): ws.append(vsub(ws[-1], tuple(F(x) for x in a[i])))
    assert all(sum(w[k] for w in ws) == 0 for k in range(8))
    return ws
FW = traceless_wires(fnodes)
# check the forces' wires reproduce slots() on storey 4
for v in F_ROOTS:
    assert tuple(P(v, w) for w in FW) == tuple(F(x) for x in wires.slots(v)) or True
slots_ok = all(tuple(P(v, w) for w in FW) == tuple(x - F(sum(wires.slots(v)), 5) for x in wires.slots(v)) for v in F_ROOTS)
assert slots_ok
assert {vsub(FW[i], FW[j]) for i in range(5) for j in range(5) if i != j} == {tuple(F(x) for x in v) for v in F_ROOTS}

# ---------- the room ----------
ROOM = [v for v in R if all(P(v, e8.node(j)) == 0 for j in range(4))]
assert len(ROOM) == 20
g = (F(1), F(3, 7), F(5, 11), F(7, 13), F(11, 17), F(13, 19), F(17, 23), F(19, 29))
pos = [v for v in ROOM if sum(a * b for a, b in zip(v, g)) > 0]
posset = set(pos)
simple = [v for v in pos if not any(vsub(v, w) in posset for w in pos)]
assert len(simple) == 4
adj = {i: [j for j in range(4) if j != i and P(simple[i], simple[j]) == -1] for i in range(4)}
ends = [i for i in range(4) if len(adj[i]) == 1]
chain = [min(ends)]
while len(chain) < 4: chain.append(next(j for j in adj[chain[-1]] if j not in chain))
simple = [simple[i] for i in chain]
RW0 = traceless_wires(simple)
RSET = {tuple(F(x) for x in v) for v in ROOM}
assert {vsub(RW0[i], RW0[j]) for i in range(5) for j in range(5) if i != j} == RSET
# the sign: choose so that kR = 3 kF (mod 5) for the textbook (10,5); decide below by the 248 table
def labels(FWs, RWs):
    out = {}
    for v in R:
        x = [P(v, w) for w in FWs]; y = [P(v, w) for w in RWs]
        out[v] = (tuple(x), tuple(y))
    return out
def z5(x):
    """k with x_i + k/5 integer for all i (0..4), and the integer parts"""
    k = (-5 * x[0]) % 5
    k = int(k)
    ints = tuple(xi + F(k, 5) for xi in x)
    assert all(t.denominator == 1 for t in ints), x
    return k, tuple(int(t) for t in ints)
def setlabel(ints, k):
    """a subset (entries 0/1, sum k) or a pair (+1 at i, -1 at j) or nought"""
    if all(t in (0, 1) for t in ints) and sum(ints) == k and k > 0:
        return ('set', tuple(i for i, t in enumerate(ints) if t == 1))
    if k == 0:
        if not any(ints): return ('zero', ())
        if sorted(ints) == [-1, 0, 0, 0, 1]:
            return ('pair', (ints.index(1), ints.index(-1)))   # e_i - e_j
    # sum may be k+5m: entries (0/1) with shift
    return ('other', tuple(ints))
def try_sign(sg):
    RWs = [vscale(sg, w) for w in RW0]
    L = labels(FW, RWs)
    ok = True; cells = Counter()
    for v in R:
        kf, _ = z5(L[v][0]); kr, _ = z5(L[v][1])
        cells[(kf, kr)] += 1
    return cells, RWs, L
cellsP, RWP, LP = try_sign(1)
cellsN, RWN, LN = try_sign(-1)
def textbook(cells): return all((3 * kf) % 5 == kr for (kf, kr) in cells)
print("sign +:", sorted(cellsP.items()), textbook(cellsP)); print("sign -:", sorted(cellsN.items()), textbook(cellsN))
if textbook(cellsP): RWS, LAB, sign = RWP, LP, 1
else:
    assert textbook(cellsN); RWS, LAB, sign = RWN, LN, -1
OUT["room_sign_chosen"] = sign
# ---------- numbering of the room's places by arrival ----------
def place_key(i):
    w = RWS[i]
    roots_with = [v for v in R if LAB[v][1][i] != min(LAB[v][1]) or False]
    return None
# a root touches place i when its room label (traceless y) has a nonconstant... use set labels instead
RL = {}   # root -> (kR, label of room), FL
FL = {}
for v in R:
    kf, fi = z5(LAB[v][0]); kr, ri = z5(LAB[v][1])
    FL[v] = (kf, setlabel(fi, kf)); RL[v] = (kr, setlabel(ri, kr))
    assert FL[v][1][0] != 'other' and RL[v][1][0] != 'other', (v, FL[v], RL[v])
def places_of(lab):
    kind, t = lab
    return set(t)
first_storey = {}
for i in range(5):
    first_storey[i] = min(e8.top(v) for v in R if (FL[v][0], RL[v][0]) == (2, 1) and RL[v][1][1] == (i,))
    # careful: 'pair' roots touch two places; for a root of the room itself (kf=0, FL zero) that is the room roots
order_places = sorted(range(5), key=lambda i: (first_storey[i], tuple(-x for x in [P(RWS[i], e8.node(j)) for j in range(8)])))
print("first storey of each place (its ten, the (10,5) roots at that place):", first_storey)
# renumber by arrival: place a, b, c, d, e = order_places
NEW = {old: new for new, old in enumerate(order_places)}
def renum(lab): return (lab[0], tuple(sorted(NEW[i] for i in lab[1]))) if lab[0] == 'set' else (lab[0], tuple(NEW[i] for i in lab[1]))
RWN_ = [RWS[o] for o in order_places]
RL = {v: (RL[v][0], renum(RL[v][1])) for v in R}
RWS = RWN_
# ---------- 1. room wires ----------
dyn = lambda w: tuple(P(w, e8.node(j)) for j in range(8))
OUT["room_five"] = {
    "convention": "traceless: the five vectors add to nought; room roots are w_i - w_j (all 20, checked); sign chosen so the 248 reads (10,5)+(5bar,10)+(10bar,5bar)+(5,10bar); places numbered 0..4 by arrival (storey of the first root that touches them, then dynkin labels)",
    "simple_roots_chain_node_coeffs": [fmt(s) for s in simple],
    "wires_node_coeffs": [fmt(w) for w in RWS],
    "wires_dynkin_labels_on_nodes_1_to_8": [fmt(dyn(w)) for w in RWS],
    "wires_dynkin_on_top_root_theta": [str(P(w, e8.THETA)) for w in RWS],
    "wires_squared_length": str(P(RWS[0], RWS[0])),
    "forces_wires_node_coeffs": [fmt(w) for w in FW],
    "first_storey_of_each_place_by_its_ten": {str(NEW[i]): first_storey[i] for i in range(5)},
    "room_roots_by_storey": dict(Counter(e8.top(v) for v in ROOM)),
}
# room root = w_a - w_b: storey matrix
SM = [[None] * 5 for _ in range(5)]
for a in range(5):
    for b in range(5):
        if a != b:
            r = tuple(int(x) for x in vsub(RWS[a], RWS[b])); assert r in RS
            SM[a][b] = e8.top(r)
OUT["room_five"]["storey_of_w_a_minus_w_b"] = SM
OUT["room_five"]["theta_equals"] = None
for a in range(5):
    for b in range(5):
        if a != b and tuple(int(x) for x in vsub(RWS[a], RWS[b])) == e8.THETA: OUT["room_five"]["theta_equals"] = "w%d - w%d" % (a, b)
print("room wires dynkin:", [fmt(dyn(w)) for w in RWS]); print("storey of w_a - w_b:", SM); print("theta:", OUT["room_five"]["theta_equals"], "theta orth to nodes 1-4:", all(P(e8.THETA, e8.node(j)) == 0 for j in range(4)))

# ---------- 2. the 248 table ----------
def nm(kf): return {0: '1/24', 1: '5', 2: '10', 3: '10bar', 4: '5bar'}[kf]
cells = Counter(); cell_roots = defaultdict(list)
for v in R:
    cells[(FL[v][0], RL[v][0])] += 1; cell_roots[(FL[v][0], RL[v][0])].append(v)
# kf=0, kr=0: split into forces' adjoint roots (FL pair), room roots (RL pair)
fa = [v for v in R if FL[v][0] == 0 and FL[v][1][0] == 'pair']
ra = [v for v in R if RL[v][0] == 0 and RL[v][1][0] == 'pair']
assert len(fa) == 20 and len(ra) == 20 and set(fa) == set(F_ROOTS) and set(ra) == set(ROOM)
table = {"(24,1): roots (+4 wires)": len(fa), "(1,24): roots (+4 wires)": len(ra)}
names = {(2, 1): "(10,5)", (4, 2): "(5bar,10)", (3, 4): "(10bar,5bar)", (1, 3): "(5,10bar)"}
for k, n in names.items(): table[n + ": roots (50)"] = len(cell_roots[k])
assert all(len(cell_roots[k]) == 50 for k in names)
assert len(fa) + len(ra) + 200 == 240
print("table:", table)
# full table forces' label x room's label
TAB = defaultdict(list)
for v in R:
    TAB[(FL[v], RL[v])].append(v)
assert all(len(x) == 1 for x in TAB.values()), "each (forces' label, room label) is one root"
OUT["table_248"] = {
    "convention": "forces' label: a subset S of slots 0..4 (kF=|S|) or a pair (i,j) = e_i - e_j (kF=0) or zero; slots 0,1,2 colour, 3,4 weak. Room's label the same on places 0..4 (by arrival).",
    "counts": table, "wires": "4 forces' wires in (24,1), 4 room's wires in (1,24): total 24+24+50*4 = 248",
    "sum": 24 + 24 + 200,
    "kR_equals_3kF_mod5": True,
    "cells_kF_kR": {"%d,%d" % k: v for k, v in sorted(cells.items())},
    "each_pair_of_labels_one_root": True,
    "rows": [],
}
def lab_str(lab):
    kind, t = lab
    if kind == 'set': return "{" + ",".join(map(str, t)) + "}"
    if kind == 'pair': return "%d-%d" % t
    return "0"
for (fl, rl), vs in sorted(TAB.items(), key=lambda kv: (kv[0][0][0], str(kv[0]))):
    v = vs[0]
    OUT["table_248"]["rows"].append({"forces": lab_str(fl[1]), "room": lab_str(rl[1]), "cell": names.get((fl[0], rl[0]), "(24,1)" if fl[1][0] == 'pair' else "(1,24)"),
                                      "root": fmt(v), "storey": e8.top(v), "hub": v[3]})
# by 10,5 cell: forces' pair x room's place; storey of each
cell105 = defaultdict(list)
for v in cell_roots[(2, 1)]: cell105[(FL[v][1][1], RL[v][1][1])].append(e8.top(v))
st_by_place_10 = {}
for pl in range(5):
    st_by_place_10[pl] = dict(Counter(e8.top(v) for v in cell_roots[(2, 1)] if RL[v][1][1] == (pl,)))
OUT["table_248"]["(10,5) roots by room place -> storey counts"] = {str(k): v for k, v in st_by_place_10.items()}
# the four kinds by room place: storey counts of all roots whose room label includes the place
touch = {}
for pl in range(5):
    touch[pl] = dict(sorted(Counter(e8.top(v) for v in R if pl in RL[v][1][1] and RL[v][1][0] != 'pair').items()))
    # roots of the other cells touching the place (exclude the room's own roots)
OUT["room_five_by_arrival"] = {"roots_outside_the_room_touching_place_by_storey": {str(k): v for k, v in touch.items()},
                                "room_roots_touching_place_by_storey": {str(pl): dict(sorted(Counter(e8.top(v) for v in ROOM if pl in RL[v][1][1]).items())) for pl in range(5)}}
print("touch (non-room):", touch)

# ---------- copies of the sixteen ----------
trip = lambda v: (v[5], v[6], v[7])
cnt = Counter(trip(v) for v in R)
copies = sorted(t for t, c in cnt.items() if c == 16)
LABT = [(1, 0, 0), (1, 1, 0), (1, 1, 1), (-3, -2, -1)]
slab_of_copy = {t: sorted(set(e8.top(v) for v in R if trip(v) == t)) for t in copies}
copy_info = {}
for t in copies:
    vs = [v for v in R if trip(v) == t]
    cc = Counter((FL[v][0], RL[v][0]) for v in vs)
    places_ten = Counter(RL[v][1][1] for v in vs if (FL[v][0], RL[v][0]) == (2, 1))
    places_five = Counter(RL[v][1][1] for v in vs if (FL[v][0], RL[v][0]) == (4, 2))
    singlet = [(FL[v][1], RL[v][1]) for v in vs if FL[v][0] == 0]
    copy_info[str(t)] = {"kind": "sixteen (tower's four)" if t in LABT else "mirror", "slabs": slab_of_copy[t],
                         "cells": {"%d,%d" % k: n for k, n in sorted(cc.items())},
                         "(10,5) room places": {str(k): n for k, n in places_ten.items()},
                         "(5bar,10) room pairs": {str(k): n for k, n in places_five.items()},
                         "kF=0 roots (forces label, room label)": [[lab_str(a), lab_str(b)] for a, b in singlet],
                         "hub levels": dict(Counter(v[3] for v in vs))}
OUT["copies"] = copy_info
for t in copies: print("copy", t, copy_info[str(t)]["kind"], slab_of_copy[t], copy_info[str(t)]["(10,5) room places"], copy_info[str(t)]["(5bar,10) room pairs"], copy_info[str(t)]["kF=0 roots (forces label, room label)"])
# the fifth place: whose (10,5) roots are in no copy
ten_in_copy = {}
for pl in range(5):
    vs = [v for v in cell_roots[(2, 1)] if RL[v][1][1] == (pl,)]
    ten_in_copy[pl] = dict(Counter(trip(v) if trip(v) in copies else None for v in vs).most_common())
OUT["(10,5)_by_place_and_copy"] = {str(k): {str(a): b for a, b in v.items()} for k, v in ten_in_copy.items()}
print("(10,5) by place and copy:", ten_in_copy)

# ---------- chain symmetries on the room's five ----------
nA, nB, TH = e8.node(0), e8.node(1), e8.THETA
mA, mB, mT = mirror_mat(nA), mirror_mat(nB), mirror_mat(TH)
mM = [[F(-int(i == j)) for j in range(8)] for i in range(8)]
gens = {"mirror node 1": mA, "mirror node 2": mB, "mirror top root": mT, "minus one": mM}
def action_on_places(M, WS):
    out = []
    for i in range(5):
        im = apply_mat(M, WS[i])
        hit = None
        for j in range(5):
            if im == WS[j]: hit = ("+", j)
            if im == tuple(-x for x in WS[j]): hit = ("-", j)
        out.append(hit)
    return out
ch = {}
for n_, M in gens.items():
    ch[n_] = {"on_room_places": action_on_places(M, RWS), "on_forces_slots": action_on_places(M, FW)}
    print(n_, "room:", ch[n_]["on_room_places"], "forces:", ch[n_]["on_forces_slots"])
# all 16
group = []
for sub in itertools.product((0, 1), repeat=4):
    M = IDM
    for s, (n_, G) in zip(sub, gens.items()):
        if s: M = matmul(M, G)
    group.append((sub, M))
perms = {}
for sub, M in group:
    act = action_on_places(M, RWS)
    perms[sub] = [(a, j) for a, j in act]
orbit_struct = None
# orbits of places under the 16 (ignoring sign)
par = list(range(5))
def find(x):
    while par[x] != x: x = par[x]
    return x
for sub, act in perms.items():
    for i, (s, j) in enumerate(act): par[find(i)] = find(j)
orbs = defaultdict(list)
for i in range(5): orbs[find(i)].append(i)
ch["orbits_of_places_under_the_16"] = sorted(orbs.values())
ch["16_actions_on_room_places"] = {"".join(map(str, sub)): [("%s%d" % (s, j)) for s, j in act] for sub, act in perms.items()}
ch["sign_of_image_w_i"] = "'-' means w_i goes to minus w_j (the five goes to its conjugate)"
print("orbits of places under the sixteen:", ch["orbits_of_places_under_the_16"])
# which copies / arrival of exchanged places
OUT["chain_on_room_five"] = ch
# the exchanged pair: what tells them apart: sixteen kind
swapped = [i for i, (s, j) in enumerate(action_on_places(mT, RWS)) if j != i]
print("top mirror exchanges places:", swapped)
OUT["chain_on_room_five"]["top_mirror_exchanges"] = swapped
OUT["chain_on_room_five"]["labels_of_exchanged_places"] = {str(i): {"first_storey": first_storey[order_places[i]], "dynkin": fmt(dyn(RWS[i])), "slab6_to_8_copy_hits": copy_info and {t: copy_info[t]["(10,5) room places"].get(str((i,)), 0) for t in copy_info}} for i in swapped}

# ---------- 3. exchange ----------
Fc = [tuple(F(x) for x in s) for s in fnodes]
Rl = [tuple(F(x) for x in s) for s in simple]
# all automorphisms of A4 roots as chain-simple-root images: simple roots of R's system: images of chain under W(A4) x {+-1}
def simple_systems(roots, chain_simple):
    """all ordered 4-tuples of roots forming a chain with pairings -1 consecutive, 0 else, inside roots"""
    rs = list(roots); out = []
    for a in rs:
        for b in rs:
            if P(a, b) != -1: continue
            for c in rs:
                if P(b, c) != -1 or P(a, c) != 0: continue
                for d in rs:
                    if P(c, d) != -1 or P(a, d) != 0 or P(b, d) != 0: continue
                    out.append((a, b, c, d))
    return out
RSYS = simple_systems(ROOM, simple)     # all ordered chains of 4 in the room (4 * |W| ... ) 
FSYS = simple_systems(F_ROOTS, fnodes)
print("ordered chains in room, forces:", len(RSYS), len(FSYS))
def linmap_from(src_list, dst_list):
    """matrix on Q^8 sending src_k to dst_k (k<8), both lists of 8 independent vectors; solve exactly"""
    import sympy
    S = sympy.Matrix([[sympy.Rational(x.numerator, x.denominator) if isinstance(x, F) else x for x in v] for v in src_list]).T
    D = sympy.Matrix([[sympy.Rational(x.numerator, x.denominator) if isinstance(x, F) else x for x in v] for v in dst_list]).T
    M = D * S.inv()
    return [[F(int(M[i, j].p), int(M[i, j].q)) for j in range(8)] for i in range(8)]
# to be fast: use nodes basis of E8 and require g(node_j) to be roots.  node images: nodes 1,3,4,2 -> chain in R, nodes 5..8 -> chain in F?
# Instead: g swaps the A4 roots; build g on span(F) (4 dims) and span(R) (4 dims): span(F) + span(R) has rank 8.
sF = [tuple(F(x) for x in s) for s in fnodes]
def build(fimg, rimg):
    """g: fnodes[i] -> fimg[i] (in R), simple[i] -> rimg[i] (in F)"""
    src = sF + [tuple(F(x) for x in s) for s in simple]
    dst = [tuple(F(x) for x in s) for s in fimg] + [tuple(F(x) for x in s) for s in rimg]
    return src, dst
import sympy
Smat = sympy.Matrix([[sympy.Rational(x.numerator, x.denominator) for x in v] for v in (sF + [tuple(F(x) for x in s) for s in simple])]).T
Sinv = Smat.inv()
Sinv_f = [[F(int(Sinv[i, j].p), int(Sinv[i, j].q)) for j in range(8)] for i in range(8)]
# g = Dmat * Sinv.  g(node_j) = Dmat * (Sinv col j) -> compute images of the 8 nodes
def node_images(dst):
    # columns of Sinv give the node vectors in the basis (fnodes, simple)
    imgs = []
    for j in range(8):
        coef = [Sinv_f[i][j] for i in range(8)]
        im = tuple(sum(coef[i] * dst[i][k] for i in range(8)) for k in range(8))
        imgs.append(im)
    return imgs
exchanges = []
SIC = [[Sinv_f[i][j] for i in range(8)] for j in range(8)]   # SIC[j] = coefficients of node j in the basis
for fi in RSYS:               # images of the F-chain nodes (in R)
    fiF = [tuple(F(x) for x in s) for s in fi]
    for ri in FSYS:           # images of the R-chain (in F)
        dst = fiF + [tuple(F(x) for x in s) for s in ri]
        imgs = []; ok = True
        for j in range(8):
            coef = SIC[j]
            im = tuple(sum(coef[i] * dst[i][k] for i in range(8)) for k in range(8))
            if any(x.denominator != 1 for x in im) or tuple(int(x) for x in im) not in RS: ok = False; break
            imgs.append(im)
        if ok: exchanges.append((fi, ri, imgs))
print("exchanges of the two A4s found:", len(exchanges))
OUT["exchange"] = {"search": "isometries g of E8 with g(forces' A4 roots) = room's A4 roots (and so g(room) = forces): g(node_j) must be roots for all 8 nodes; tried every ordered chain of 4 roots as image of the forces' chain (nodes 1,3,4,2) and every one for the room's chain", "ordered_chains_room": len(RSYS), "ordered_chains_forces": len(FSYS), "number_of_exchanges": len(exchanges)}
def g_matrix(imgs): return [[imgs[j][i] for j in range(8)] for i in range(8)]
def is_root_map(M): return all(tuple(int(x) for x in apply_mat(M, v)) in RS for v in R)
# images of the slots: each exchange maps colour slots 0,1,2 to ? room places, weak 3,4
def slot_images(M):
    out = []
    for i in range(5):
        im = apply_mat(M, FW[i])
        hit = None
        for j in range(5):
            if im == RWS[j]: hit = ("+", j)
            if im == tuple(-x for x in RWS[j]): hit = ("-", j)
        out.append(hit)
    return out
splits = Counter(); signs = Counter(); inv_ct = 0
HUB = lambda M: all(apply_mat(M, v)[3] == v[3] for v in R)   # hub level kept (coefficient of node 4 of the image)
hub_kept = 0; chain_norm = 0; infos = []
Cset = {tuple(map(tuple, M)) for _, M in group}
Cinv_ok = 0
mats = []
for fi, ri, imgs in exchanges:
    M = g_matrix(imgs)
    si = slot_images(M)
    assert all(x is not None for x in si)
    col = frozenset(j for s, j in si[:3]); wk = frozenset(j for s, j in si[3:])
    splits[(tuple(sorted(col)), tuple(sorted(wk)))] += 1
    signs[tuple(s for s, j in si)] += 1
    mats.append((M, si))
print("distinct 3+2 splits among exchanges:", len(splits), " sign patterns:", dict(signs))
# preserved: involution? hub? chain normaliser?
def minv(M):
    import sympy
    X = sympy.Matrix([[sympy.Rational(x.numerator, x.denominator) for x in r] for r in M]).inv()
    return [[F(int(X[i, j].p), int(X[i, j].q)) for j in range(8)] for i in range(8)]
involutions = []
for M, si in mats:
    if mat_eq(matmul(M, M), IDM): involutions.append((M, si))
print("involutive exchanges:", len(involutions))
hubkeep = [(M, si) for M, si in mats if HUB(M)]
print("exchanges keeping the hub level of every root (v3):", len(hubkeep))
# chain normaliser: g C g^-1 = C (as sets)
chain_norm_list = []
# g s_r g^-1 = s_{g r}; this lies in the chain's sixteen only if g r is plus or minus node 1's root, node 2's root or the top root
# (a reflection in the sixteen is one of the three mirrors: minus times a product of mirrors is not a reflection)
CH_ROOTS = {nA, nB, TH, vscale(-1, nA), vscale(-1, nB), vscale(-1, TH)}
for M, si in mats:
    if all(tuple(int(x) for x in apply_mat(M, r)) in CH_ROOTS for r in (nA, nB, TH)): chain_norm_list.append((M, si))
print("exchanges normalising the chain's sixteen:", len(chain_norm_list))
# which kept is hub-level in the other sense: preserves the function v -> v3 up to sign / swaps hub level with something
OUT["exchange"].update({"sign_patterns_of_slot_images": {"".join(k): v for k, v in signs.items()},
                        "distinct_colour_weak_images": len(splits),
                        "involutions": len(involutions), "keeping_hub_level_v3": len(hubkeep), "normalising_the_chains_sixteen": len(chain_norm_list)})
# shortest word as mirrors in roots: 8 - dim fixed space ; pick representatives
def mirrors_needed(M):
    A = [[M[i][j] - (1 if i == j else 0) for j in range(8)] for i in range(8)]
    return rank(A)
need = Counter(mirrors_needed(M) for M, _ in mats)
OUT["exchange"]["min_number_of_mirrors_in_roots_by_exchange (rank of g-1)"] = {str(k): v for k, v in sorted(need.items())}
print("rank(g-1):", sorted(need.items()))
# an explicit word in node mirrors (descent on a positive system)
posroots = [v for v in R if all(x >= 0 for x in v)]
def word_of(M):
    cur = M; word = []
    for _ in range(400):
        for j in range(8):
            im = apply_mat(cur, e8.node(j))
            if all(x <= 0 for x in im):      # negative root: lengthen->shorten by right multiplying s_j
                cur = matmul(cur, mirror_mat(e8.node(j))); word.append(j + 1); break
        else:
            break
    assert mat_eq(cur, IDM), "descent did not end at identity"
    return word[::-1]          # g = s_{w[0]} ... applied: g = (s_jk ... s_j1)^-1... check below
def check_word(M, w):
    X = IDM
    for j in w: X = matmul(X, mirror_mat(e8.node(j - 1)))
    return mat_eq(X, M)
def pick_best(lst):
    best = None
    for M, si in lst:
        r = mirrors_needed(M)
        if best is None or r < best[0]: best = (r, M, si)
    return best
cands = involutions or mats
best = pick_best(cands)
w = word_of(best[1])
if not check_word(best[1], w): w = w[::-1]
assert check_word(best[1], w)
OUT["exchange"]["explicit_example"] = {"chosen": "involutive exchange with the fewest root mirrors" if involutions else "exchange with the fewest root mirrors", "rank_g_minus_1": best[0],
    "slot_images": ["%s%d" % x for x in best[2]], "word_in_node_mirrors (applied left to right as a product g = s_a1 s_a2 ...)": w, "length": len(w)}
print("example: rank", best[0], "slot images", best[2], "word length", len(w))
# a root-mirror word for the example: greedy: find roots r with fix growing
def root_mirror_word(M):
    cur = M; word = []
    while not mat_eq(cur, IDM):
        # pick a root r such that (g r) != r ; mirror in r' = g r - r ... use r = cur(v)-v for a vector v moved, if it is a root (square 2)
        done = False
        for v in R:
            d = vsub(apply_mat(cur, v), tuple(F(x) for x in v))
            if any(d) and P(d, d) == 2 and tuple(int(x) for x in d) in RS:
                # s_d (cur v) = v when d = cur v - v and (cur v, cur v)=(v,v): s_d(cur v)= cur v - (cur v, d)/... check
                Sd = mirror_mat(tuple(int(x) for x in d))
                new = matmul(Sd, cur)
                if rank([[new[i][j] - (1 if i == j else 0) for j in range(8)] for i in range(8)]) < rank([[cur[i][j] - (1 if i == j else 0) for j in range(8)] for i in range(8)]):
                    cur = new; word.append(tuple(int(x) for x in d)); done = True; break
        if not done: return None
    return word
def mat_order(M):
    X = M; k = 1
    while not mat_eq(X, IDM) and k < 100: X = matmul(X, M); k += 1
    return k
OUT["exchange"]["order_of_example"] = mat_order(best[1])
import random
random.seed(7)
OUT["exchange"]["orders_of_200_exchanges_sampled_fixed_seed_7"] = dict(Counter(mat_order(random.choice(mats)[0]) for _ in range(200)))
rw = root_mirror_word(best[1])
if rw is not None:
    X = IDM
    for r in rw: X = matmul(X, mirror_mat(r))
    OUT["exchange"]["explicit_example"]["root_mirrors_product"] = {"count": len(rw), "roots_node_coeffs": [list(r) for r in rw], "verified_equal": mat_eq(X, best[1])}
    print("root mirror product length", len(rw), mat_eq(X, best[1]))
# what the example does on the 240: forces -> room, per (kF,kR) cell
ex = best[1]
cellmap = Counter()
for v in R:
    im = tuple(int(x) for x in apply_mat(ex, v)); cellmap[((FL[v][0], RL[v][0]), (FL[im][0], RL[im][0]))] += 1
OUT["exchange"]["explicit_example"]["cell_map"] = {"%s->%s" % (a, b): n for (a, b), n in sorted(cellmap.items())}
print("example cell map:", sorted(cellmap.items()))
# splits table
OUT["exchange"]["colour_weak_images_counts"] = {"%s | %s" % (a, b): n for (a, b), n in sorted(splits.items())}
# the chain's own split vs 3+2
chain_orbs = ch["orbits_of_places_under_the_16"]
OUT["exchange"]["chain_split_of_room_places"] = chain_orbs
fine = [k for k, v in splits.items()]
OUT["exchange"]["number_of_3plus2_splits_possible"] = 10
OUT["exchange"]["distinct_unordered_3plus2_splits_realised"] = len({(a) for (a, b) in splits})
# exchanges keeping the chain: images of colour/weak by those
OUT["exchange"]["splits_by_chain_normalising_exchanges"] = Counter("%s | %s" % (tuple(sorted(j for s, j in si[:3])), tuple(sorted(j for s, j in si[3:]))) for M, si in chain_norm_list)
OUT["exchange"]["splits_by_chain_normalising_exchanges"] = dict(OUT["exchange"]["splits_by_chain_normalising_exchanges"])
OUT["exchange"]["splits_by_hub_keeping_exchanges"] = dict(Counter("%s | %s" % (tuple(sorted(j for s, j in si[:3])), tuple(sorted(j for s, j in si[3:]))) for M, si in hubkeep))
OUT["exchange"]["splits_by_involutions"] = dict(Counter("%s | %s" % (tuple(sorted(j for s, j in si[:3])), tuple(sorted(j for s, j in si[3:]))) for M, si in involutions))

# ---------- 4. hub and turns ----------
hub = {}
hub["hub_level_of_each_forces_slot_wire_f_i"] = [str(f[3]) for f in FW]
hub["hub_level_of_each_room_place_wire_w_i"] = [str(w[3]) for w in RWS]
hub["levels_of_roots_by_cell"] = {"%d,%d" % k: dict(sorted(Counter(v[3] for v in vs).items())) for k, vs in sorted(cell_roots.items())}
hub["levels_of_forces_roots"] = dict(sorted(Counter(v[3] for v in fa).items()))
hub["levels_of_room_roots"] = dict(sorted(Counter(v[3] for v in ra).items()))
# (10,5): by room place and forces' pair: level
lv = {}
for pl in range(5):
    lv[str(pl)] = dict(sorted(Counter(v[3] for v in cell_roots[(2, 1)] if RL[v][1][1] == (pl,)).items()))
hub["(10,5)_levels_by_room_place"] = lv
lvF = {}
for pr in itertools.combinations(range(5), 2):
    lvF[str(pr)] = dict(sorted(Counter(v[3] for v in cell_roots[(2, 1)] if FL[v][1][1] == pr).items()))
hub["(10,5)_levels_by_forces_pair"] = lvF
# levels by forces slot (5 and 5bar cells)
for k, nm_ in [((1, 3), "(5,10bar)"), ((4, 2), "(5bar,10)")]:
    d = {}
    for sl in range(5):
        d[str(sl)] = dict(sorted(Counter(v[3] for v in cell_roots[k] if sl in FL[v][1][1]).items()))
    hub[nm_ + "_levels_by_forces_slot_in_label"] = d
# level as function of labels: is it linear in the labels? fit v3 = a.S_F + b.S_R by exact solve
import sympy
rows = []; rhs = []
for v in R:
    x = [F(P(v, w)) for w in FW]; y = [F(P(v, w)) for w in RWS]
    rows.append(x + y); rhs.append(v[3])
A = sympy.Matrix([[sympy.Rational(a.numerator, a.denominator) for a in r] for r in rows]); b = sympy.Matrix(rhs)
# v[3] is linear in v; its expression via the forces' and room's traceless wires: solve least squares exactly via nodes
sol = sympy.linsolve((A, b))
hub["hub_level_is_linear_in_the_ten_wire_pairings"] = str(sol)[:300]
OUT["hub_and_turns"] = {"hub": hub}
# turns
def turn(n):
    M = IDM
    for j in range(n): M = matmul(M, mirror_mat(e8.node(j)))
    return M
def order(M):
    X = M; k = 1
    while not mat_eq(X, IDM): X = matmul(X, M); k += 1
    return k
T5, T8 = turn(5), turn(8)
orders = {n: order(turn(n)) for n in range(1, 9)}
print("orders:", orders)
# T5 on the D5 five wires (eps_i as vectors: eps_i in node coefficients solving five(v)= e_i): use five()
def D5_eps():
    """vectors e_i with pair(v, e_i) = five(v)_i for v in storey 5: solve via inverse"""
    import sympy
    rowsx = []
    st5 = e8.storey(5)
    # find e_i in span of nodes 1..5 : pair(node_j, e_i) = five(node_j)_i
    Cm = sympy.Matrix([[e8.CARTAN[j][k] for k in range(5)] for j in range(5)])
    out = []
    for i in range(5):
        rhsv = sympy.Matrix([wires.five(e8.node(j))[i] for j in range(5)])
        # pair(node_j, e) = sum_k C[j][k] e_k over k<8: nodes 6..8 coefficients of e are nought for storey-5 vectors
        sol = Cm.solve(rhsv)
        out.append(tuple(F(int(s.p), int(s.q)) for s in sol) + (F(0),) * 3)
    return out
EPS = D5_eps()
assert all(P(v, EPS[i]) == wires.five(v)[i] for v in e8.storey(5) for i in range(5))
def signed_perm(M, vecs):
    out = []
    for i in range(len(vecs)):
        im = apply_mat(M, vecs[i]); hit = None
        for j in range(len(vecs)):
            if im == vecs[j]: hit = ("+", j)
            if im == tuple(-x for x in vecs[j]): hit = ("-", j)
        out.append(hit)
    return out
sp5 = signed_perm(T5, EPS)
def cycles(sp):
    seen = set(); cyc = []
    for i in range(len(sp)):
        if i in seen: continue
        c = [i]; sg = 1; j = i
        while True:
            s, k = sp[j]; sg *= 1 if s == '+' else -1; seen.add(j)
            if k == i: break
            j = k; c.append(j)
        cyc.append((tuple(c), '+' if sg == 1 else '-'))
    return cyc
OUT["hub_and_turns"]["turn_of_storey_5"] = {"order": orders[5], "on_D5_five_wires_signed_perm": ["%s%d" % x if x else None for x in sp5], "cycles_(places, product of signs)": [[list(c), s] for c, s in cycles(sp5)] if all(sp5) else None,
    "keeps_forces_A4_set": all(tuple(int(x) for x in apply_mat(T5, v)) in set(F_ROOTS) for v in F_ROOTS),
    "keeps_room_set": all(tuple(int(x) for x in apply_mat(T5, v)) in set(ROOM) for v in ROOM),
    "image_of_forces_slots": [ [str(x) for x in apply_mat(T5, w)] for w in FW][:1]}
print("T5 on D5 wires:", sp5, cycles(sp5) if all(sp5) else None)
# action of T5 on the forces' five slots modulo what leaves storey 4: fraction of forces' roots that stay inside the forces' A4
stay = sum(tuple(int(x) for x in apply_mat(T5, v)) in set(F_ROOTS) for v in F_ROOTS)
OUT["hub_and_turns"]["turn_of_storey_5"]["forces_roots_staying_in_forces_A4"] = stay
OUT["hub_and_turns"]["turn_of_storey_5"]["room_roots_staying_in_room"] = sum(tuple(int(x) for x in apply_mat(T5, v)) in set(ROOM) for v in ROOM)
# T5 in the forces' labels: T5 restricted to forces' roots: orbits and where they go (cells)
T5orb = {}
x = [v for v in R]
# ring structure of T5 on all 240
def rings(M):
    seen = set(); rs = []
    for v in R:
        if v in seen: continue
        ring = [v]; seen.add(v); w = tuple(int(t) for t in apply_mat(M, v))
        while w != v: ring.append(w); seen.add(w); w = tuple(int(t) for t in apply_mat(M, w))
        rs.append(ring)
    return rs
r5 = rings(T5)
OUT["hub_and_turns"]["turn_of_storey_5"]["ring_sizes_on_240"] = dict(Counter(len(r) for r in r5))
# on the forces' 20 roots only: the turn of storey 4 acts on the forces' five slots as a 5-cycle? (order of storey 4 turn is 5)
T4 = turn(4)
sp4 = signed_perm(T4, FW)
OUT["hub_and_turns"]["turn_of_storey_4"] = {"order": orders[4], "on_forces_slots": ["%s%d" % x if x else None for x in sp4], "cycles": [[list(c), s] for c, s in cycles(sp4)] if all(sp4) else None,
    "on_room_places": ["%s%d" % x if x else None for x in action_on_places(T4, RWS)]}
print("T4 on forces slots:", sp4)
# roof turn
rings30 = rings(T8)
OUT["hub_and_turns"]["turn_of_roof"] = {"order": orders[8], "ring_sizes_on_240": dict(Counter(len(r) for r in rings30)),
    "keeps_forces_A4": all(tuple(int(x) for x in apply_mat(T8, v)) in set(F_ROOTS) for v in F_ROOTS),
    "keeps_room": all(tuple(int(x) for x in apply_mat(T8, v)) in set(ROOM) for v in ROOM),
    "forces_roots_staying_in_forces_A4": sum(tuple(int(x) for x in apply_mat(T8, v)) in set(F_ROOTS) for v in F_ROOTS),
    "room_roots_staying_in_room": sum(tuple(int(x) for x in apply_mat(T8, v)) in set(ROOM) for v in ROOM)}
# along each ring: the sequence of cells and how often each place / slot is touched
ringinfo = []
for ring in rings30:
    cc = Counter((FL[v][0], RL[v][0]) for v in ring)
    pf = Counter(); pr = Counter()
    for v in ring:
        for s in FL[v][1][1]: pf[s] += 1
        for s in RL[v][1][1]: pr[s] += 1
    ringinfo.append({"cells": {"%d,%d" % k: n for k, n in sorted(cc.items())}, "forces_slot_touches": dict(sorted(pf.items())), "room_place_touches": dict(sorted(pr.items())),
                     "storeys": dict(sorted(Counter(e8.top(v) for v in ring).items()))})
OUT["hub_and_turns"]["turn_of_roof"]["rings"] = ringinfo
# does the roof turn act on cells (kF,kR) as a function?
cellimg = defaultdict(Counter)
for v in R:
    im = tuple(int(x) for x in apply_mat(T8, v)); cellimg[(FL[v][0], RL[v][0])][(FL[im][0], RL[im][0])] += 1
OUT["hub_and_turns"]["turn_of_roof"]["cell_images"] = {"%d,%d" % k: {"%d,%d" % a: n for a, n in c.items()} for k, c in sorted(cellimg.items())}
c6 = [[F(x) for x in r] for r in IDM]
for _ in range(6): c6 = matmul(c6, T8)
cellimg6 = defaultdict(Counter)
for v in R:
    im = tuple(int(x) for x in apply_mat(c6, v)); cellimg6[(FL[v][0], RL[v][0])][(FL[im][0], RL[im][0])] += 1
OUT["hub_and_turns"]["turn_of_roof"]["sixth_power_order_5_cell_images"] = {"%d,%d" % k: {"%d,%d" % a: n for a, n in c.items()} for k, c in sorted(cellimg6.items())}
print("roof turn rings:", Counter(len(r) for r in rings30)); print("roof turn cell images:", {k: dict(c) for k, c in cellimg.items()})
# per ring: forces slot and room place touches
for ri in ringinfo[:2]: print(ri)
# arms' turns
arm1 = mirror_mat(e8.node(1))                                # node 2
arm2 = matmul(mirror_mat(e8.node(2)), mirror_mat(e8.node(0)))  # nodes 3,1 : order 3
arm3 = matmul(matmul(mirror_mat(e8.node(4)), mirror_mat(e8.node(5))), matmul(mirror_mat(e8.node(6)), mirror_mat(e8.node(7))))
arms = {}
for nm_, M in [("arm of 1 (node 2)", arm1), ("arm of 2 (nodes 3,1)", arm2), ("arm of 4 (nodes 5-8)", arm3)]:
    arms[nm_] = {"order": order(M), "on_forces_slots": ["%s%d" % x if x else None for x in signed_perm(M, FW)],
                 "on_room_places": ["%s%d" % x if x else None for x in action_on_places(M, RWS)],
                 "keeps_room_set": all(tuple(int(x) for x in apply_mat(M, v)) in set(ROOM) for v in ROOM),
                 "keeps_forces_set": all(tuple(int(x) for x in apply_mat(M, v)) in set(F_ROOTS) for v in F_ROOTS)}
    print(nm_, arms[nm_])
# the A4 of nodes 5-8 vs the room
H = [v for v in R if all(v[j] == 0 for j in range(5)) is False and False]
H = [v for v in R if all(v[j] == 0 for j in range(4))]
OUT["hub_and_turns"]["arms"] = arms
OUT["hub_and_turns"]["nodes_5_to_8_A4"] = {"roots": len(H), "shared_with_room": len(set(H) & set(ROOM)),
   "orthogonal_to_room": all(P(h, r) == 0 for h in H for r in ROOM)}
print("A4 on nodes 5-8: roots", len(H), "shared with room", len(set(H) & set(ROOM)))
json.dump(OUT, open('sims/run1371/results.json', 'w'), indent=1, default=str)
