"""Run 1402: the stack (E9) drawn by shape. Exact, whole numbers. One round.

PUT IN: E8 and the tower's node order; the closing node as ninth (on node 8); a thing is (root of E8,
whole frame number) or a pure frame step k delta (k not nought); frame = the closing node's coefficient;
"meets" = pairs to minus one; a nine-turn = mirrors 1..8 then the closing one (the tower's numbering, one
order of 256); names from tower/standard_model.py (notes/ATLAS.md).
"""
import json
import os
import sys
from collections import Counter, defaultdict, deque
from fractions import Fraction as F

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
from tower import e8, stack as S, standard_model as sm  # noqa: E402

R = e8.ROOTS
IDX = e8.INDEX
N = len(R)
A = np.array(R, dtype=np.int64)
C = np.array(e8.CARTAN, dtype=np.int64)
G = A @ C @ A.T                                   # all pairings of the 240
OPP = [IDX[e8.neg(a)] for a in R]
TH = IDX[e8.THETA]
out = {}

# ------------------------------------------------------------------ names
d = sm.build()
THREE = [(1, 0, 0), (1, 1, 0), (1, 1, 1)]
FOURTH = (-3, -2, -1)


def kind(i):
    r = d["rows"][i]
    g = r["g"]
    if g == "carriers":
        return "colour's six" if r["name"].startswith("colour") else "the weak pair"
    if g == "leptoquark":
        return "leptoquark-shaped twelve (slab 4)"
    if g == "slab5":
        return "matter-like twenty (slab 5)"
    if g == "weakpair":
        return "Higgs-shaped"
    if g == "coltrip":
        return "triplets of the tens"
    if g == "nocharge":
        return "carriers between copies"
    c = d["COPY"][R[i]]
    if c in THREE:
        return "the three copies"
    if c == FOURTH:
        return "the fourth copy"
    if tuple(-x for x in c) in THREE:
        return "mirrors of the three copies"
    return "mirror of the fourth copy"


KIND = [kind(i) for i in range(N)]
KINDS = ["colour's six", "the weak pair", "leptoquark-shaped twelve (slab 4)", "matter-like twenty (slab 5)",
         "the three copies", "the fourth copy", "mirrors of the three copies", "mirror of the fourth copy",
         "Higgs-shaped", "triplets of the tens", "carriers between copies"]
kc = Counter(KIND)
assert sum(kc.values()) == 240 and set(kc) == set(KINDS)
out["kinds_per_frame"] = {k: kc[k] for k in KINDS}

# ------------------------------------------------------------------ 1. things
DELTA = S.DELTA
things = {}
rows = []
for n in range(-3, 4):
    vs = [S.of_pair(a, n) for a in R]
    assert all(S.form(S.C9, v) == 2 for v in vs)
    pos = sum(1 for v in vs if all(x >= 0 for x in v))
    neg = sum(1 for v in vs if all(x <= 0 for x in v))
    hs = [sum(v) for v in vs]
    supp = Counter(sum(1 for x in v if x != 0) for v in vs)
    nodes_here = [j + 1 for j in range(9) for v in vs if v == tuple(1 if i == j else 0 for i in range(9))]
    rows.append({"frame": n, "things": len(set(vs)), "all nine numbers not below nought": pos,
                 "all nine not above nought": neg, "mixed signs": 240 - pos - neg,
                 "least sum of the nine numbers": min(hs), "greatest": max(hs),
                 "things using all nine nodes": supp[9], "nodes of the diagram at this frame": nodes_here})
out["things_per_frame"] = rows
out["frame_step"] = {"vector": list(DELTA), "sum": sum(DELTA), "length": S.form(S.C9, DELTA),
                     "pairs to nought with every thing": all(S.form(S.C9, DELTA, S.of_pair(a, 2)) == 0 for a in R)}
closing9 = tuple([0] * 8 + [1])
out["nine_nodes"] = [{"node": j + 1, "frame": 0, "kind": KIND[IDX[e8.node(j)]], "name": d["rows"][IDX[e8.node(j)]]["name"]}
                     for j in range(8)]
ci = IDX[S.w_of(closing9)]
assert R[ci] == e8.CLOSING
out["nine_nodes"].append({"node": 9, "frame": 1, "kind": KIND[ci], "name": d["rows"][ci]["name"]})

# distance: the form on a difference
dist = {}
for gap in range(0, 4):
    cnt = Counter()
    for a in R:                                   # every base thing; partner at frame gap
        for b in R:
            v = S.of_pair(a, 0)
            w = S.of_pair(b, gap)
            pass
    # exact and fast: form(v - w) = 4 - 2 (a, b), whatever the gap
    vals = 4 - 2 * G
    per_thing = [Counter(int(x) for x in vals[i]) for i in range(N)]
    assert all(p == per_thing[0] for p in per_thing)
    dist[str(gap)] = {str(k): per_thing[0][k] for k in sorted(per_thing[0])}
# spot check with nine-vectors
import random
rnd = random.Random(1402)                          # a choice of test pairs, not chance in the model
for _ in range(2000):
    i, j = rnd.randrange(N), rnd.randrange(N)
    m, n = rnd.randint(-5, 5), rnd.randint(-5, 5)
    v, w = S.of_pair(R[i], m), S.of_pair(R[j], n)
    assert S.form(S.C9, tuple(x - y for x, y in zip(v, w))) == 4 - 2 * int(G[i, j])
    assert S.form(S.C9, v, w) == int(G[i, j])
out["form_on_difference_by_gap"] = dist
out["form_on_difference_note"] = "value 0 at gap 0 is the thing itself; at any other gap it is the same root at the other frame"

# ------------------------------------------------------------------ 2. neighbours
assert all(int((G[i] == -1).sum()) == 56 for i in range(N))
pv = Counter(int(x) for x in G[0])
out["pairings_from_one_thing_per_frame"] = {str(k): pv[k] for k in sorted(pv)}
nb = {}
for k in KINDS:
    members = [i for i in range(N) if KIND[i] == k]
    tabs = [Counter(KIND[j] for j in range(N) if G[i, j] == -1) for i in members]
    row = {}
    for k2 in KINDS:
        lo, hi = min(t[k2] for t in tabs), max(t[k2] for t in tabs)
        row[k2] = lo if lo == hi else [lo, hi]
    nb[k] = row
out["neighbours_by_kind"] = nb                     # rows: kind of the thing; entries: neighbours of each kind, per frame
# neighbours of the nine nodes by kind
out["neighbours_of_closing_node"] = dict(Counter(KIND[j] for j in range(N) if G[ci, j] == -1))

# the net by the form alone: steps between roots
adj = [np.nonzero(G[i] == -1)[0].tolist() for i in range(N)]


def bfs_roots(s):
    dd = {s: 0}
    q = deque([s])
    while q:
        x = q.popleft()
        for y in adj[x]:
            if y not in dd:
                dd[y] = dd[x] + 1
                q.append(y)
    return dd


steps_by_pair = defaultdict(set)
for s in range(N):
    dd = bfs_roots(s)
    assert len(dd) == N
    for t, k in dd.items():
        steps_by_pair[int(G[s, t])].add(k)
# the same root at another frame: two steps (through any neighbour); at the same frame it is the thing itself
out["form_net_steps_by_pairing"] = {str(p): sorted(v) for p, v in sorted(steps_by_pair.items())}
out["form_net_steps_by_pairing"]["2"] = "0 at the same frame (the thing itself); 2 at any other frame"
common = Counter()
for p in (-2, -1, 0, 1, 2):
    j = next(j for j in range(N) if G[0, j] == p)
    common[p] = int(((G[0] == -1) & (G[j] == -1)).sum())
out["common_neighbours_per_frame_by_pairing"] = {str(p): common[p] for p in sorted(common)}

# the net by the nine mirrors: a thing is (root index, frame)
PERM = [[IDX[e8.mirror_node(j, a)] for a in R] for j in range(8)]
PTH = [IDX[e8.mirror_root(e8.THETA, a)] for a in R]
GTH = [int(G[i, TH]) for i in range(N)]


def mir(j, t):
    i, n = t
    if j < 8:
        return (PERM[j][i], n)
    return (PTH[i], n + GTH[i])


# check against the nine-vector mirrors
for _ in range(500):
    i, n, j = rnd.randrange(N), rnd.randint(-4, 4), rnd.randrange(9)
    v = S.mirror(S.C9, j, S.of_pair(R[i], n))
    ii, nn = mir(j, (i, n))
    assert v == S.of_pair(R[ii], nn)


def bfs_mirror(start, depth=None, target=None):
    dd = {start: 0}
    q = deque([start])
    while q:
        x = q.popleft()
        if depth is not None and dd[x] >= depth:
            continue
        for j in range(9):
            y = mir(j, x)
            if y not in dd:
                dd[y] = dd[x] + 1
                if y == target:
                    return dd
                q.append(y)
    return dd


DEPTH = 220
dd = bfs_mirror((IDX[e8.node(0)], 0), depth=DEPTH)
byf = defaultdict(list)
for (i, n), k in dd.items():
    byf[n].append(k)
net = []
for n in sorted(byf):
    if len(byf[n]) == 240 and max(byf[n]) < DEPTH:
        net.append({"frame gap": n, "least steps": min(byf[n]), "most steps": max(byf[n]),
                    "mean steps": round(sum(byf[n]) / 240, 2)})
out["mirror_net_from_node_1_at_frame_0"] = net
ball = Counter(dd.values())
tot, balls = 0, []
for k in range(0, 31):
    tot += ball[k]
    balls.append(tot)
out["mirror_net_ball_sizes_0_to_30"] = balls
own = Counter()
own_by_kind = defaultdict(set)
for i in range(N):
    r = bfs_mirror((i, 0), target=(i, 1))
    own[r[(i, 1)]] += 1
    if r[(i, 1)] != 29:
        out.setdefault("mirror_steps_one_frame_on_the_exceptions", []).append(
            {"root": list(R[i]), "name": d["rows"][i]["name"], "steps": r[(i, 1)]})
    own_by_kind[KIND[i]].add(r[(i, 1)])
out["mirror_steps_one_frame_on_along_own_line"] = {str(k): own[k] for k in sorted(own)}
out["mirror_steps_one_frame_on_by_kind"] = {k: sorted(own_by_kind[k]) for k in KINDS}

# ------------------------------------------------------------------ 3. lines
# three in a row v, w, 2w - v. Root parts: a root index, or "step" (a multiple of delta; frame = the multiple).
rootset = e8.ROOTSET
three = Counter()
for a in R:
    for b in R:
        x = tuple(2 * q - p for p, q in zip(a, b))
        if x in rootset:
            three["thing, thing, thing: " + ("the same root at three frames" if a == b else "OTHER")] += 1
        elif not any(x):
            three["thing, thing, frame step"] += 1
for a in R:                                         # v a thing, w a step: 2w - v has root part -a
    three["thing, frame step, opposite thing"] += 1
    x = tuple(2 * q for q in a)                     # v a step, w a thing: root part 2a
    assert x not in rootset
out["three_in_a_row_by_root_parts"] = dict(three)
# four in a row through a frame step: v = -b + m d, step d = b + n d: v + 3d has root part 2b: never a thing
out["tilted_row_longest"] = 3
out["lines"] = {
    "along the frame step": {"what": "the same root at every frame", "how many in all": 240,
                             "through one thing": 1, "tilt (roots sideways a frame)": 0,
                             "coarser rows inside it": "one for every whole step c of 2 or more frames"},
    "tilted, three long": {"what": "a thing at frame m, the pure frame step k, the opposite thing at frame 2k - m",
                           "through one thing": "one for each frame step k not nought",
                           "through one frame step": "one for each χ and each whole m: 120 a frame number",
                           "tilt": "the two ends are two roots apart sideways and 2(k - m) frames apart: one root for every (k - m) frames, any whole number; k = m is a row inside one frame"},
    "of frame steps alone": {"what": "k, 2k, 3k, ... times the frame step (nought itself is not a thing)", "how many": "one direction"},
    "others": 0,
}

# rates under shifts, and tilts read from them (PUT IN as a reading: tilt = least number of roots that make the
# shift, over the frames a thing moves under it)
S1 = np.array(R, dtype=np.int64)
S2 = np.unique((S1[:, None, :] + S1[None, :, :]).reshape(-1, 8), axis=0)
S3 = np.unique((S2[:, None, :] + S1[None, :, :]).reshape(-1, 8), axis=0)


def nrm(X):
    return np.einsum("ij,jk,ik->i", X, C, X)


least = {}
for r, X in ((1, S1), (2, S2), (3, S3)):
    nn = nrm(X)
    for v, q in zip(X, nn):
        if 0 < q <= 8:
            least.setdefault(tuple(int(x) for x in v), (int(q), r))
shell = Counter(v[0] for v in least.values())
out["shells"] = {str(k): shell[k] for k in sorted(shell)}
sig = defaultdict(int)
L = np.array(list(least.keys()), dtype=np.int64)
P = L @ C @ A.T                                    # pairing of each shift vector with each root
for v, row in zip(least.keys(), P):
    q, r = least[v]
    c = Counter(int(x) for x in row)
    sig[(q, r, tuple(sorted(c.items())))] += 1
tilt_rows = []
for (q, r, c), cnt in sorted(sig.items()):
    moves = dict(c)
    tilts = sorted({F(r, abs(p)) for p in moves if p != 0})
    tilt_rows.append({"square of the shift vector": q, "vectors of this kind": cnt, "least roots that add to it": r,
                      "frames moved: things a frame": {str(p): moves[p] for p in sorted(moves)},
                      "things a frame left where they are": moves.get(0, 0),
                      "tilts (roots sideways for each frame)": [str(t) for t in tilts]})
out["shift_rates_and_tilts"] = tilt_rows
out["tilts_all"] = sorted({t for row in tilt_rows for t in row["tilts (roots sideways for each frame)"]}, key=lambda s: F(s))

# ------------------------------------------------------------------ 4. moves
mirrors = []
for j in range(9):
    fixed = moved = 0
    fm = Counter()
    kk = 0
    for i in range(N):
        ii, nn = mir(j, (i, 0))
        fm[nn] += 1
        if (ii, nn) == (i, 0):
            fixed += 1
        else:
            moved += 1
        if KIND[ii] == KIND[i]:
            kk += 1
    root_i = IDX[e8.node(j)] if j < 8 else ci
    mirrors.append({"mirror of node": j + 1, "its root": d["rows"][root_i]["name"], "kind": KIND[root_i],
                    "at frame": 0 if j < 8 else 1,
                    "things a frame left where they are": fixed, "moved": moved,
                    "lines kept (root kept)": fixed, "lines exchanged in pairs": moved // 2,
                    "frame change: things a frame": {str(k): fm[k] for k in sorted(fm)},
                    "things whose kind is kept": kk})
out["nine_mirrors"] = mirrors
out["kinds_kept_by_mirror"] = {str(j + 1): [k for k in KINDS if all(KIND[mir(j, (i, 0))[0]] == k for i in range(N) if KIND[i] == k)]
                               for j in range(9)}

# shifts: mirror in b at frame 0 then in b at frame 1 is the shift by b (CRY-049); check on nine-vectors


def mirror_thing(t, v):
    c = S.form(S.C9, v, t)
    return tuple(x - c * y for x, y in zip(v, t))


sgn = set()
for b in R[::9]:
    for a in R[::7]:
        v = S.of_pair(a, 2)
        w = mirror_thing(S.of_pair(b, 1), mirror_thing(S.of_pair(b, 0), v))
        assert S.w_of(w) == tuple(a)
        sgn.add((S.frame_of(w) - 2, e8.pair(a, b)))
assert all(x == -y for x, y in sgn) or all(x == y for x, y in sgn)
out["two_mirrors_a_frame_apart"] = "mirror in b at frame 0, then in b at frame 1: every root kept, frame moved by " + \
    ("minus " if all(x == -y for x, y in sgn) else "plus ") + "the pairing with b"
# every whole vector shifts the stack onto itself: the frame move (a, lam) is whole for whole lam; and the eight
# nodes' shifts generate all (E8's form has determinant 1, so nothing finer does: a vector pairing wholly with
# all roots is a whole vector)
Cinv_whole = all(float(x).is_integer() for x in np.linalg.inv(C).flatten().round(9))
out["shift_vectors"] = {"which": "every whole vector of E8 (all whole sums of roots), and no other",
                        "inverse of E8's form is whole (so no finer vector pairs wholly with all roots)": bool(Cinv_whole),
                        "determinant": int(e8.det(e8.CARTAN))}

# the nine-turn and the day
def turn(t):
    for j in range(9):
        t = mir(j, t)
    return t


def turn8(t):
    for j in range(8):
        t = mir(j, t)
    return t


def cycles(f):
    """cycles of the root part; with each the net frame move over one round of the cycle"""
    seen, res = set(), []
    for i in range(N):
        if i in seen:
            continue
        t, L_ = (i, 0), 0
        while True:
            seen.add(t[0])
            t = f(t)
            L_ += 1
            if t[0] == i:
                break
        res.append((L_, t[1]))
    return res


cy = cycles(turn)
cyc = Counter(cy)
out["nine_turn_cycles"] = [{"length of the ring of names": L_, "frames moved in one round of the ring": f_, "rings": c,
                            "frames a turn": str(F(f_, L_))}
                           for (L_, f_), c in sorted(cyc.items())]
out["nine_turn_things_left_where_they_are"] = sum(1 for i in range(N) if turn((i, 0)) == (i, 0))
out["nine_turn_names_kept"] = sum(1 for i in range(N) if turn((i, 0))[0] == i)
k_ord = 1
t0 = [(i, 0) for i in range(N)]
t = [turn(x) for x in t0]
while [x[0] for x in t] != list(range(N)):
    t = [turn(x) for x in t]
    k_ord += 1
out["nine_turn_order_on_names"] = k_ord
dayf = [x[1] for x in t]
# the day's vector: sum over roots of (frames) root / 60
beta = [F(0)] * 8
for i in range(N):
    for q in range(8):
        beta[q] += F(dayf[i] * R[i][q], 60)
assert all(b.denominator == 1 for b in beta)
beta = tuple(int(b) for b in beta)
assert all(e8.pair(R[i], beta) == dayf[i] for i in range(N))
dc = Counter(dayf)
out["day"] = {"turns": k_ord, "vector": list(beta), "square": e8.pair(beta, beta),
              "frames moved: things a frame": {str(k): dc[k] for k in sorted(dc)},
              "things a frame left where they are": dc[0], "names kept": 240, "lines kept": 240}
out["day_by_kind"] = {k: {"least": min(dayf[i] for i in range(N) if KIND[i] == k),
                          "most": max(dayf[i] for i in range(N) if KIND[i] == k),
                          "sum": sum(dayf[i] for i in range(N) if KIND[i] == k),
                          "left where they are": sum(1 for i in range(N) if KIND[i] == k and dayf[i] == 0)}
                      for k in KINDS}
c8 = Counter(cycles(turn8))
out["eight_turn_cycles"] = [{"length": L_, "frames moved": f_, "rings": c} for (L_, f_), c in sorted(c8.items())]
# one turn: how many things change frame, by how much
tf = Counter(turn((i, 0))[1] for i in range(N))
out["nine_turn_frame_change_in_one_turn"] = {str(k): tf[k] for k in sorted(tf)}
# the top root's shift
tc = Counter(GTH)
out["top_root_shift"] = {str(k): tc[k] for k in sorted(tc)}
# moving every thing one frame on (root kept): keeps every pairing, not sums
out["one_frame_on_for_all"] = {"keeps every pairing": True,
                               "keeps sums": False,
                               "why": "the sum of things at frames m and n sits at m + n; after the move the two sit at m + 1 and n + 1 and their sum at m + n + 2, not m + n + 1; it is not one of the diagram's moves"}

# ------------------------------------------------------------------ 5. sub-stacks
def closed_mirrors(Sset):
    for a in Sset:
        for b in Sset:
            if IDX[e8.mirror_root(R[b], R[a])] not in Sset:
                return False
    return True


def closed_sums(Sset):
    for a in Sset:
        for b in Sset:
            if G[a, b] == -1 and IDX[e8.add(R[a], R[b])] not in Sset:
                return False
    return True


def closure(Sset):
    Sset = set(Sset)
    todo = True
    while todo:
        todo = False
        for a in list(Sset):
            for b in list(Sset):
                x = IDX[e8.mirror_root(R[b], R[a])]
                if x not in Sset:
                    Sset.add(x)
                    todo = True
    return Sset


def rank(Sset):
    M = np.array([R[i] for i in Sset], dtype=float)
    return int(np.linalg.matrix_rank(M))


def pieces(Sset):
    """orbits of (root, frame mod 2) under the mirrors in the set's own things (root b at frames 0 and 1)."""
    par = {(a, p): (a, p) for a in Sset for p in (0, 1)}

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x
    for a in Sset:
        for b in Sset:
            c = int(G[a, b])
            x = IDX[e8.mirror_root(R[b], R[a])]
            if x not in Sset:
                continue
            for k in (0, 1):
                for p in (0, 1):
                    q = (p - c * k) % 2
                    ra, rb = find((a, p)), find((x, q))
                    if ra != rb:
                        par[ra] = rb
    return len({find(x) for x in par})


subsets = []
for n in range(1, 9):
    subsets.append(("storey %d (%s)" % (n, sm.E_NAME[n]), {IDX[v] for v in e8.storey(n)}))
for k in KINDS:
    subsets.append((k, {i for i in range(N) if KIND[i] == k}))
first_copy = {i for i in range(N) if d["COPY"].get(R[i]) == (1, 0, 0)}
subsets.append(("one copy of the sixteen (the first)", first_copy))
subsets.append(("the first copy with its mirror", first_copy | {OPP[i] for i in first_copy}))
subsets.append(("the carriers only (colour's six and the weak pair)", {i for i in range(N) if KIND[i] in ("colour's six", "the weak pair")}))
subsets.append(("the room's twenty", {IDX[v] for v in d["room"]}))
subsets.append(("all matter (eight copies)", {i for i in range(N) if d["rows"][i]["g"] == "matter"}))
subsets.append(("everything outside the copies (112)", {i for i in range(N) if d["rows"][i]["g"] != "matter"}))
sub = []
for name, Sset in subsets:
    cm = closed_mirrors(Sset)
    cs = closed_sums(Sset)
    cl = closure(Sset) if not cm else Sset
    kept_by = [j + 1 for j in range(9) if all(mir(j, (i, 0))[0] in Sset for i in Sset)]
    moved_by_closing = sum(1 for i in Sset if GTH[i] != 0)
    pairs = {abs(int(G[a, b])) for a in Sset for b in Sset if b != a and b != OPP[a]}
    sub.append({"part": name, "things a frame": len(Sset), "directions it spans": rank(Sset),
                "holds each thing's opposite": all(OPP[i] in Sset for i in Sset),
                "closed under its own mirrors": cm, "closed under sums": cs,
                "smallest closed part holding it (things a frame)": len(cl),
                "pieces under its own mirrors": pieces(cl) if cm else None,
                "pieces of the closed part holding it": pieces(cl),
                "least frame step its own mirrors give": 1 if 1 in pairs else 2,
                "which of the nine mirrors keep it (as a set of names)": kept_by,
                "things a frame the closing mirror moves to another frame": moved_by_closing,
                "day: least and most frames": [min(dayf[i] for i in Sset), max(dayf[i] for i in Sset)],
                "day: sum of frames over the part": sum(dayf[i] for i in Sset)})
out["sub_stacks"] = sub

# ------------------------------------------------------------------ 6. composites
two = Counter()
two_kind = defaultdict(Counter)
for a in range(N):
    for b in range(N):
        g = int(G[a, b])
        if g == -1:
            s = IDX[e8.add(R[a], R[b])]
            two["a thing, at the sum of the two frames"] += 1
            two_kind[" + ".join(sorted((KIND[a], KIND[b])))][KIND[s]] += 1
        elif g == -2:
            two["a pure frame step (nought if the frames add to nought)"] += 1
        else:
            two["not a thing"] += 1
out["sums_of_two_ordered_per_pair_of_frames"] = dict(two)
out["sums_of_two_by_kind_ordered"] = {k: dict(v) for k, v in sorted(two_kind.items())}
G8 = G.astype(np.int8)
T = G8[:, :, None] + G8[:, None, :] + G8[None, :, :]       # (a,b) + (a,c) + (b,c)
tri = {}
tri["ordered triples whose sum is a thing"] = int((T == -2).sum())
tri["ordered triples whose sum is a pure frame step or nought"] = int((T == -3).sum())
pat = Counter()
ai, bi, ci_ = np.nonzero(T == -2)
for a, b, c in zip(ai[::1], bi[::1], ci_[::1]):
    pat[tuple(sorted((int(G8[a, b]), int(G8[a, c]), int(G8[b, c]))))] += 1
tri["by the three pairings (ordered triples)"] = {str(k): v for k, v in sorted(pat.items())}
tri["unordered triples of three different roots, no two opposite, whose sum is one given root"] = pat[(-1, -1, 0)] // 6 // 240
tri["unordered lines of three whose roots add to nought"] = int((T == -3).sum()) // 6
# kinds: genuine triples by kinds for the mirror of the fourth copy (CRY-250's sixty)
m4 = next(i for i in range(N) if KIND[i] == "mirror of the fourth copy")
k3 = Counter()
for a in range(N):
    for b in range(a + 1, N):
        if G[a, b] in (-1, 0):
            x = e8.sub(R[m4], e8.add(R[a], R[b]))
            if x in rootset:
                c = IDX[x]
                if c > b and sorted((int(G[a, b]), int(G[a, c]), int(G[b, c]))) == [-1, -1, 0]:
                    k3[" + ".join(sorted((KIND[a], KIND[b], KIND[c])))] += 1
tri["one member of the mirror of the fourth copy as a sum of three, by kinds"] = dict(k3)
out["sums_of_three"] = tri

# growth: ways to write a thing at frame n as a sum of two forward things
def forward(i, n):
    return n >= 1 or (n == 0 and all(x >= 0 for x in R[i]))


parts = [[(a, b) for a in range(N) for b in range(a + 1, N) if G[a, b] == -1 and IDX[e8.add(R[a], R[b])] == g] for g in range(N)]
grow = []
for n in range(0, 6):
    ways = []
    for g in range(N):
        if not forward(g, n):
            continue
        w = 0
        for a, b in parts[g]:
            for m in range(0, n + 1):
                if forward(a, m) and forward(b, n - m):
                    w += 1
        for k in range(1, n + 1):
            if forward(g, n - k):
                w += 1
        ways.append(w)
    grow.append({"frame": n, "forward things at this frame": len(ways), "least ways": min(ways), "most ways": max(ways),
                 "ways added over all": sum(ways)})
out["ways_to_make_a_thing_from_two_further_back"] = grow
out["forward_things_up_to_frame"] = [{"frame": n, "things": 120 + 240 * n, "frame steps": n} for n in range(0, 6)]

with open(os.path.join(HERE, "results.json"), "w") as fh:
    json.dump(out, fh, indent=1, ensure_ascii=False, default=str)
print(json.dumps({k: v for k, v in out.items() if k not in ("sums_of_two_by_kind_ordered",)}, indent=1, ensure_ascii=False, default=str))
