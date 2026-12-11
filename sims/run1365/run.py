"""Run 1365: what the clean crystal's own maps do to the half patterns of the sixteen and to the
place, against the old walk's list. Exact (whole numbers and fractions) except the last part
(P12), which is floating point. One round. Run from the repo root:

    .venv/bin/python sims/run1365/run.py
"""
import itertools
import json
import os
import sys
from fractions import Fraction as F

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))
from tower import e8, sixteen  # noqa: E402

OUT = {}
pair = e8.pair
ROOTS = e8.ROOTS
RSET = e8.ROOTSET


def say(key, val):
    OUT[key] = val
    print(f"{key}: {val}")


# ---------------------------------------------------------------- frames, fours, blocks, copies
F_v0 = [(0, 1, 0, 0, -1, 0, 0, 0), (0, 1, 0, 0, 1, 0, 0, 0), (0, 1, 0, 2, 1, 0, 0, 0),
        (0, 1, 2, 2, 1, 0, 0, 0)]
F_v1 = [(0, 0, 1, 0, -1, 0, 0, 0), (0, 0, 1, 0, 1, 0, 0, 0), (0, 0, 1, 2, 1, 0, 0, 0),
        (0, 2, 1, 2, 1, 0, 0, 0)]
F_v2 = [(0, 1, -1, 0, 0, 0, 0, 0), (0, 1, 1, 0, 0, 0, 0, 0), (0, 1, 1, 2, 0, 0, 0, 0),
        (0, 1, 1, 2, 2, 0, 0, 0)]
S_v0 = [(2, 1, 2, 2, 1, 0, 0, 0), (2, 3, 4, 6, 5, 4, 2, 0), (2, 3, 4, 6, 5, 4, 2, 2),
        (2, 3, 4, 6, 5, 4, 4, 2)]
W5 = (-2, -1, -2, -2, -1, 0, 0, 0)
rOne, rI, rJ, rK = (0, 1, 0, 0, 0, 0, 0, 0), (0, 0, 1, 0, 0, 0, 0, 0), (0, 0, 0, 0, -1, 0, 0, 0), \
    (0, 1, 1, 2, 1, 0, 0, 0)
UNITS = [rOne, rI, rJ, rK]
EIGHT = [(1, 0, 0), (-1, 0, 0), (1, 1, 0), (-1, -1, 0), (1, 1, 1), (-1, -1, -1), (-3, -2, -1),
         (3, 2, 1)]

FIRST = [v for v in ROOTS if v[0] == 0 and v[5] == 0 and v[6] == 0 and v[7] == 0]
SECOND = [v for v in ROOTS if all(pair(v, r) == 0 for r in FIRST)]
REST = [v for v in ROOTS if v not in FIRST and v not in SECOND]


def dpat(fr, v):
    return tuple(pair(v, u) for u in fr)


def prod(p):
    out = 1
    for x in p:
        out *= x
    return out


def block(v):
    """0, 1, 2 for the three blocks (by the F_v0 pattern, SpinInTheBlocks.hand_table); 'F', 'S'."""
    if v in FIRST:
        return "F"
    if v in SECOND:
        return "S"
    p = dpat(F_v0, v)
    if sorted(abs(x) for x in p) == [0, 0, 0, 2]:
        return 0
    assert all(abs(x) == 1 for x in p), p
    return 1 if prod(p) == 1 else 2


def trip(v):
    return (v[5], v[6], v[7])


COPY = {t: [v for v in ROOTS if trip(v) == t] for t in EIGHT}
COPYROOTS = [v for t in EIGHT for v in COPY[t]]

# ---------------------------------------------------------------- linear maps as 8 x 8 matrices
I8 = [[F(int(i == j)) for j in range(8)] for i in range(8)]


def basis(i):
    return tuple(F(int(i == j)) for j in range(8))


def mat_of(f):
    """Matrix with columns f(e_i)."""
    cols = [f(basis(i)) for i in range(8)]
    return [[cols[j][i] for j in range(8)] for i in range(8)]


def app(M, v):
    return tuple(sum(M[i][j] * v[j] for j in range(8)) for i in range(8))


def mul(A, B):
    n = len(A)
    return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def neg(A):
    return [[-x for x in row] for row in A]


def as_root(v):
    if all(F(x).denominator == 1 for x in v):
        w = tuple(int(x) for x in v)
        return w if w in RSET else None
    return None


def is_map(M):
    return all(as_root(app(M, v)) is not None for v in ROOTS)


def mirror(r):
    return mat_of(lambda v: tuple(v[i] - pair(v, r) * r[i] for i in range(8)))


def wire_flip(u):
    """Minus one along the doubled wire u (square 4), nothing on the rest."""
    return mat_of(lambda v: tuple(v[i] - F(pair(v, u), 2) * u[i] for i in range(8)))


def qcoords(v):
    """The first four's part of v as a quaternion (rOne, rI, rJ, rK as 1, i, j, k)."""
    return tuple(F(pair(v, r), 2) for r in UNITS)


def ext(A):
    """A map of the first four's space (4 x 4 in the units), nothing done on the rest."""
    def f(v):
        x = qcoords(v)
        y = [sum(A[m][n] * x[n] for n in range(4)) for m in range(4)]
        return tuple(v[i] + sum((y[m] - x[m]) * UNITS[m][i] for m in range(4)) for i in range(8))
    return mat_of(f)


def qmul(a, b):
    return (a[0] * b[0] - a[1] * b[1] - a[2] * b[2] - a[3] * b[3],
            a[0] * b[1] + a[1] * b[0] + a[2] * b[3] - a[3] * b[2],
            a[0] * b[2] - a[1] * b[3] + a[2] * b[0] + a[3] * b[1],
            a[0] * b[3] + a[1] * b[2] - a[2] * b[1] + a[3] * b[0])


def qbasis(m):
    return tuple(F(int(m == n)) for n in range(4))


def mat4(f):
    cols = [f(qbasis(m)) for m in range(4)]
    return [[cols[n][m] for n in range(4)] for m in range(4)]


QU = {"i": qbasis(1), "j": qbasis(2), "k": qbasis(3)}
L4 = {q: mat4(lambda x, u=u: qmul(u, x)) for q, u in QU.items()}
R4 = {q: mat4(lambda x, u=u: qmul(x, u)) for q, u in QU.items()}
I4 = [[F(int(i == j)) for j in range(4)] for i in range(4)]
N4 = neg(I4)
key4 = lambda A: tuple(tuple(r) for r in A)  # noqa: E731

# checks of the set-up
assert len(FIRST) == 24 and len(SECOND) == 24 and len(REST) == 192
assert all(pair(a, b) == (2 if a == b else 0) for a in UNITS for b in UNITS)
QROOTS = {qcoords(r) for r in FIRST}
assert len(QROOTS) == 24 and all(qmul(a, b) in QROOTS for a in QROOTS for b in QROOTS)
say("setup", "24 + 24 + 192; the first four's roots are 24 quaternions closed under the product")

# ---------------------------------------------------------------- P1
p1 = {}
for t in EIGHT:
    pats = [dpat(F_v0, v) for v in COPY[t]]
    p1[str(t)] = {"n": len(pats), "distinct": len(set(pats)),
                  "all_half": all(abs(x) == 1 for p in pats for x in p),
                  "hand_plus": sum(prod(p) == 1 for p in pats),
                  "blocks": sorted({block(v) for v in COPY[t]})}
say("P1_copies", p1)
bl = {b: sum(block(v) == b for v in REST) for b in (0, 1, 2)}
say("P1_block_sizes", bl)
say("P1_copies_cover_blocks_1_2",
    sorted(COPYROOTS) == sorted(v for v in REST if block(v) in (1, 2)))

# frames as quaternions
say("frames_as_quaternions", {name: [tuple(str(F(x, 2)) for x in qcoords(u)) for u in fr]
                               for name, fr in (("F_v0", F_v0), ("F_v1", F_v1), ("F_v2", F_v2))})


# ---------------------------------------------------------------- describing a map
def on_wires(M, fr):
    """Image of each doubled wire of the frame: (+-, index) or None."""
    out = []
    for u in fr:
        w = app(M, u)
        hit = None
        for k, u2 in enumerate(fr):
            if w == tuple(F(x) for x in u2):
                hit = f"+{k + 1}"
            if w == tuple(F(-x) for x in u2):
                hit = f"-{k + 1}"
        out.append(hit)
    return out


def describe(M):
    d = {"map_of_240": is_map(M)}
    d["F_v0_wires_to"] = on_wires(M, F_v0)
    d["S_v0_wires_to"] = on_wires(M, S_v0)
    d["place_and_axes_to"] = [tuple(str(x) for x in qcoords(app(M, r))) for r in UNITS]
    if d["map_of_240"]:
        kept, hand_kept, hand_swapped, lands = 0, 0, 0, {}
        for t in EIGHT:
            img = [as_root(app(M, v)) for v in COPY[t]]
            if all(trip(w) == t for w in img):
                kept += 1
            for v, w in zip(COPY[t], img):
                bv, bw = block(v), block(w)
                lands[str(bw)] = lands.get(str(bw), 0) + 1
                if bw == bv:
                    hand_kept += 1
                elif bw in (1, 2):
                    hand_swapped += 1
        d["copies_kept_of_8"] = kept
        d["hand_kept_of_128"] = hand_kept
        d["hand_exchanged_of_128"] = hand_swapped
        d["images_by_block"] = lands
        # the 16 patterns: is the action a map of patterns (same image pattern for equal patterns)?
        seen, ok = {}, True
        for v in COPYROOTS:
            w = as_root(app(M, v))
            p, q = dpat(F_v0, v), dpat(F_v0, w)
            if seen.setdefault(p, q) != q:
                ok = False
        d["acts_on_patterns_alone"] = ok
        if ok:
            d["pattern_table"] = {"".join("+" if x > 0 else "-" for x in p):
                                  "".join("+" if x > 0 else ("-" if x < 0 else "0") for x in q)
                                  if all(abs(x) <= 1 for x in q) else str(q)
                                  for p, q in sorted(seen.items(), reverse=True)}
    return d


def relation(A, B, Nmat):
    AB, BA = mul(A, B), mul(B, A)
    if AB == BA:
        return "commute"
    if AB == neg(BA):
        return "anticommute (minus on all eight)"
    if AB == mul(Nmat, BA):
        return "anticommute (the minus is N)"
    return "neither"


N8 = ext(N4)
TABLE = {}

# (a) the mirrors of the first four: kinds
kinds = {}
for r in FIRST:
    w = on_wires(mirror(r), F_v0)
    moved = [(i + 1, x) for i, x in enumerate(w) if x != f"+{i + 1}"]
    kind = "exchanges two" if all(x.startswith("+") for _, x in moved) else "exchanges two and flips both"
    kinds[kind] = kinds.get(kind, 0) + 1
    assert len(moved) == 2
say("P10_mirrors_of_first_four_on_F_v0", kinds)

# (c) a hop's mirror: place rOne, its eight halves
nb = [r for r in FIRST if pair(r, rOne) == 1]
hop = {}
for n in nb:
    arm = tuple(a - b for a, b in zip(n, rOne))
    M = mirror(arm)
    assert as_root(app(M, rOne)) == n
    d = describe(M)
    hop[str(tuple(str(x) for x in qcoords(n)))] = {"F_v0_wires_to": d["F_v0_wires_to"],
                                                   "copies_kept": d["copies_kept_of_8"],
                                                   "hand_kept": d["hand_kept_of_128"]}
say("hop_mirrors(place_to_half)", hop)

# (b) the place rule
RULE = neg(mirror(e8.RHO))
TABLE["place_rule"] = describe(RULE)
img_copy = {}
for t in EIGHT:
    for v in COPY[t]:
        w = as_root(app(RULE, v))
        key = f"{block(v)}->{block(w)}" + ("" if block(w) not in (1, 2) else
                                            (" same copy" if trip(w) == t else
                                             (" mirror copy" if trip(w) == tuple(-x for x in t) else " other copy")))
        img_copy[key] = img_copy.get(key, 0) + 1
TABLE["place_rule"]["detail"] = img_copy

# (d) the mass pairing
MASS = mat_of(lambda v: sixteen.mass_pair(v))
TABLE["mass_pairing"] = describe(MASS)
TABLE["mass_pairing"]["fifth_wire_to"] = "minus" if app(MASS, W5) == tuple(F(-x) for x in W5) else "other"
mass_first = {"to_opposite": 0, "to_right_angle": 0, "kept": 0, "other": 0}
for r in FIRST:
    w = as_root(app(MASS, r))
    if w == r:
        mass_first["kept"] += 1
    elif w == e8.neg(r):
        mass_first["to_opposite"] += 1
    elif w in FIRST and pair(w, r) == 0:
        mass_first["to_right_angle"] += 1
    else:
        mass_first["other"] += 1
TABLE["mass_pairing"]["on_first_four_roots"] = mass_first
TABLE["mass_pairing"]["keeps_first_four"] = all(as_root(app(MASS, r)) in FIRST for r in FIRST)
TABLE["mass_pairing"]["partner_pairing"] = sorted({pair(v, as_root(app(MASS, v))) for v in COPYROOTS})
M4 = mat4(lambda x: qcoords(app(MASS, tuple(sum(x[m] * UNITS[m][i] for m in range(4)) for i in range(8)))))

# (e) N and the quaternion maps
TABLE["N (turning round of the first four)"] = describe(N8)
L8 = {q: ext(L4[q]) for q in "ijk"}
R8 = {q: ext(R4[q]) for q in "ijk"}
for q in "ijk":
    TABLE[f"L_{q}"] = describe(L8[q])
    TABLE[f"R_{q}"] = describe(R8[q])

# (g) the old walk's axis involution chi -> q chi c
S4 = {(q, c): mul(L4[q], R4[c]) for q in "ijk" for c in "ijk"}
S8 = {k: ext(A) for k, A in S4.items()}


def two_mirrors(M):
    """Is M a product of two mirrors of the first four in roots at right angles? Return them."""
    for a, b in itertools.combinations(FIRST, 2):
        if pair(a, b) == 0 and mul(mirror(a), mirror(b)) == M:
            return [tuple(str(x) for x in qcoords(a)), tuple(str(x) for x in qcoords(b))]
    return None


for (q, c), M in S8.items():
    d = describe(M)
    d["square_is_one"] = mul(M, M) == I8
    d["two_mirrors_at_right_angles"] = two_mirrors(M)
    TABLE[f"chi -> {q} chi {c}"] = d

# (h) single quarter turns: place to axis, the other two axes left
T4 = {}
for a, q in enumerate("ijk", start=1):
    A = [row[:] for row in I4]
    A[0][0], A[a][a] = F(0), F(0)
    A[a][0], A[0][a] = F(1), F(-1)
    T4[q] = A
    d = describe(ext(A))
    d["carries_first_four_to_itself"] = all(
        tuple(sum(A[m][n] * x[n] for n in range(4)) for m in range(4)) in QROOTS for x in QROOTS)
    TABLE[f"quarter_turn_place_to_{q}"] = d

# (i) flips of one wire of F_v0 with one wire of S_v0; one wire alone
flips = {}
FL = {}
for a in range(4):
    flips[f"F{a + 1}_alone"] = is_map(wire_flip(F_v0[a]))
    for b in range(4):
        M = mul(wire_flip(F_v0[a]), wire_flip(S_v0[b]))
        FL[(a, b)] = M
        d = describe(M)
        flips[f"F{a + 1}_with_S{b + 1}"] = {"map_of_240": d["map_of_240"],
                                            "copies_kept": d.get("copies_kept_of_8"),
                                            "hand_exchanged": d.get("hand_exchanged_of_128")}
say("P7_wire_flips", flips)
say("P7_flips_with_S1_commute", all(mul(FL[(a, 0)], FL[(b, 0)]) == mul(FL[(b, 0)], FL[(a, 0)])
                                    for a in range(4) for b in range(4)))
p7m = [list(c) for c in itertools.combinations(range(4), 3)
       if mul(mul(FL[(c[0], 0)], FL[(c[1], 0)]), FL[(c[2], 0)]) == MASS]
say("P7_mass_is_product_of_flips(F wires, 0-based, each with S1)", p7m)
say("P7_single_flip_as_two_block0_mirrors", all(
    any(mul(mirror(x), mirror(y)) == FL[(a, 0)] for x in REST for y in REST
        if block(x) == 0 and pair(x, y) == 0 and x < y) for a in range(4)))

# (j) left multiplication by a half of the place
n0 = qcoords(nb[0])
Ln = mat4(lambda x: qmul(n0, x))
dn = describe(ext(Ln))
P = I4
order = 0
while True:
    P = mul(P, Ln)
    order += 1
    if P == I4:
        break
fr_q = {name: {tuple(qcoords(u)) for u in fr} | {tuple(-x for x in qcoords(u)) for u in fr}
        for name, fr in (("F_v0", F_v0), ("F_v1", F_v1), ("F_v2", F_v2))}


def frame_image(A, name):
    img = {tuple(sum(A[m][n] * x[n] for n in range(4)) for m in range(4)) for x in fr_q[name]}
    for k, s in fr_q.items():
        if img == s:
            return k
    return None


TABLE["left_mult_by_a_half_of_the_place"] = {
    "half": tuple(str(x) for x in n0), "order": order, "map_of_240_with_rest_left": dn["map_of_240"],
    "first_four_to_itself": all(qmul(n0, x) in QROOTS for x in QROOTS),
    "frames_to": {k: frame_image(Ln, k) for k in fr_q}}
for q in "ijk":
    TABLE[f"L_{q}"]["frames_to"] = {k: frame_image(L4[q], k) for k in fr_q}
    TABLE[f"R_{q}"]["frames_to"] = {k: frame_image(R4[q], k) for k in fr_q}
    TABLE[f"quarter_turn_place_to_{q}"]["frames_to"] = {k: frame_image(T4[q], k) for k in fr_q}
TABLE["mass_pairing"]["frames_to"] = {k: frame_image(M4, k) for k in fr_q}

say("TABLE", TABLE)

# ---------------------------------------------------------------- P2, P3
say("P2_mass", {k: TABLE["mass_pairing"][k] for k in
                ("map_of_240", "copies_kept_of_8", "hand_exchanged_of_128", "F_v0_wires_to",
                 "S_v0_wires_to", "fifth_wire_to", "partner_pairing", "on_first_four_roots",
                 "keeps_first_four", "place_and_axes_to")})


def det4(A):
    A = [row[:] for row in A]
    d = F(1)
    for c in range(4):
        piv = next((r for r in range(c, 4) if A[r][c] != 0), None)
        if piv is None:
            return F(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            d = -d
        d *= A[c][c]
        for r in range(c + 1, 4):
            f = A[r][c] / A[c][c]
            A[r] = [x - f * y for x, y in zip(A[r], A[c])]
    return d


def name4(A):
    for q in "ijk":
        for nm, B in ((f"L_{q}", L4[q]), (f"R_{q}", R4[q])):
            if A == B:
                return "+" + nm
            if A == neg(B):
                return "-" + nm
    return None


say("P3_mass_on_four_det", str(det4(M4)))
say("P3_mass_carries", {nm: name4(mul(mul(M4, B), M4)) for nm, B in
                        [(f"L_{q}", L4[q]) for q in "ijk"] + [(f"R_{q}", R4[q]) for q in "ijk"]})

# ---------------------------------------------------------------- P4: the four's own maps
gens = [mat4(lambda x, q=qcoords(r): tuple(x[m] - 2 * sum(x[n] * q[n] for n in range(4)) * q[m]
                                             for m in range(4))) for r in FIRST]


def closure(gs):
    seen = {key4(I4)}
    todo = [I4]
    while todo:
        A = todo.pop()
        for g in gs:
            B = mul(g, A)
            k = key4(B)
            if k not in seen:
                seen.add(k)
                todo.append(B)
    return seen


W = closure(gens)
AUT = closure(gens + [T4[q] for q in "ijk"])
say("P4_group_sizes", {"made_of_the_four's_mirrors": len(W), "with_single_quarter_turns": len(AUT)})
sqN = [[list(r) for r in k] for k in W if mul([list(r) for r in k], [list(r) for r in k]) == N4]
say("P4_square_is_N_count", len(sqN))
say("P4_square_is_N_names", sorted(name4(A) or "?" for A in sqN))
sqN_aut = [k for k in AUT if mul([list(r) for r in k], [list(r) for r in k]) == N4]
say("P4_square_is_N_in_larger_group", len(sqN_aut))


def rel4(A, B):
    AB, BA = mul(A, B), mul(B, A)
    return "commute" if AB == BA else ("anticommute" if AB == neg(BA) else "neither")


say("P4_within_L", sorted({rel4(L4[a], L4[b]) for a in "ijk" for b in "ijk" if a != b}))
say("P4_within_R", sorted({rel4(R4[a], R4[b]) for a in "ijk" for b in "ijk" if a != b}))
say("P4_L_with_R", sorted({rel4(L4[a], R4[b]) for a in "ijk" for b in "ijk"}))
choices = {}
for pick in itertools.product("LR", repeat=3):
    Ms = [(L4 if s == "L" else R4)[q] for s, q in zip(pick, "ijk")]
    rels = sorted(rel4(Ms[a], Ms[b]) for a, b in ((0, 1), (0, 2), (1, 2)))
    choices["".join(pick)] = rels
say("P4_one_map_per_axis", choices)
say("P4_each_goes_with_its_axis", {f"{s}_{q}": tuple(str((L4 if s == "L" else R4)[q][m][0])
                                                     for m in range(4)) for s in "LR" for q in "ijk"})
say("P4_on_the_240", {"L_i,L_j": relation(L8["i"], L8["j"], N8), "L_i,L_k": relation(L8["i"], L8["k"], N8),
                      "L_j,L_k": relation(L8["j"], L8["k"], N8), "L_i,R_j": relation(L8["i"], R8["j"], N8),
                      "L_i^2=N": mul(L8["i"], L8["i"]) == N8, "N_is_map": is_map(N8)})
# which turns of the three axes about the place keep the place and carry axes round: do they keep L?
stab = [[list(r) for r in k] for k in AUT if [list(r)[0] for r in k] == [1, 0, 0, 0]]
cyc = 0
mixes = 0
for g in stab:
    ginv = [[g[n][m] for n in range(4)] for m in range(4)]
    imgs = [name4(mul(mul(g, L4[q]), ginv)) for q in "ijk"]
    kinds_ = {x[1] for x in imgs}
    if len(kinds_) > 1:
        mixes += 1
    if all(x is not None for x in imgs) and len({x[-1] for x in imgs}) == 3 and imgs[0][-1] != "i":
        cyc += 1
say("P4_maps_keeping_the_place", {"count": len(stab), "that_split_the_left_three": mixes,
                                  "that_carry_the_axes_round": cyc})

# ---------------------------------------------------------------- P5: the commuting kinds
axes = {"i": rI, "j": rJ, "k": rK}
mir_ax = {q: mirror(r) for q, r in axes.items()}
half = {"i": mul(mir_ax["j"], mir_ax["k"]), "j": mul(mir_ax["i"], mir_ax["k"]), "k": mul(mir_ax["i"], mir_ax["j"])}
T8 = {q: ext(T4[q]) for q in "ijk"}
p5 = {"mirrors_of_axes": sorted({relation(mir_ax[a], mir_ax[b], N8) for a in "ijk" for b in "ijk" if a < b}),
      "half_turns": sorted({relation(half[a], half[b], N8) for a in "ijk" for b in "ijk" if a < b}),
      "single_quarter_turns": sorted({relation(T8[a], T8[b], N8) for a in "ijk" for b in "ijk" if a < b}),
      "quarter_turns_in_mirror_group": [key4(T4[q]) in W for q in "ijk"],
      "old_involutions_fixed_c": {c: sorted({relation(S8[(a, c)], S8[(b, c)], N8) for a in "ijk" for b in "ijk" if a < b})
                                  for c in "ijk"},
      "wire_flips_F_with_S1": sorted({relation(FL[(a, 0)], FL[(b, 0)], N8) for a in range(4) for b in range(4) if a < b})}
say("P5_relations", p5)

# ---------------------------------------------------------------- P8, P9
splits = {}
for t in EIGHT[:1] + EIGHT[6:7]:
    for v in COPY[t]:
        cnt = {}
        for x in ROOTS:
            if pair(v, x) == 1:
                y = tuple(a - b for a, b in zip(v, x))
                assert y in RSET
                k = tuple(sorted([str(block(x)), str(block(y))]))
                cnt[k] = cnt.get(k, 0) + 1
        key = f"hand {block(v)}: " + ", ".join(f"{a}+{b}: {n // (2 if a == b else 1)}" for (a, b), n in sorted(cnt.items()))
        splits[key] = splits.get(key, 0) + 1
say("P8_splits_of_a_root_of_the_sixteen", splits)
p9 = {}
for t in EIGHT:
    for v in COPY[t]:
        same = sorted(pair(v, w) for w in COPY[t] if block(w) == block(v))
        other = sorted(pair(v, w) for w in COPY[t] if block(w) != block(v))
        key = f"same hand {same} other hand {other}"
        p9[key] = p9.get(key, 0) + 1
say("P9_pairings_inside_a_copy", p9)
say("P9_roots_of_one_copy_that_meet", sum(pair(v, w) == -1 for t in EIGHT for v in COPY[t] for w in COPY[t]))
meet = {}
for v in COPY[(1, 0, 0)]:
    for w in ROOTS:
        if pair(v, w) == -1:
            k = str(block(w)) + (" copy " + str(trip(w)) if block(w) in (1, 2) else "")
            meet[k] = meet.get(k, 0) + 1
say("P9_what_meets_a_root_of_the_first_copy(per 16 roots)", meet)

# the hand's eight patterns as plus or minus four lines of the four's space
hands = {}
for b in (1, 2):
    qs = sorted({qcoords(v) for v in COPY[(1, 0, 0)] if block(v) == b})
    lines = {max(q, tuple(-x for x in q)) for q in qs}
    rest_parts = {tuple(F(v[i]) - sum(qcoords(v)[m] * UNITS[m][i] for m in range(4)) for i in range(8))
                  for v in COPY[(1, 0, 0)] if block(v) == b}
    hands[f"hand_{b}"] = {"first_four_parts": len(qs), "lines": [tuple(str(x) for x in q) for q in sorted(lines)],
                          "lines_at_right_angles": all(sum(a * c for a, c in zip(x, y)) == 0
                                                       for x in lines for y in lines if x != y),
                          "is_frame": [k for k, s in fr_q.items() if {tuple(2 * x for x in q) for q in qs} == s
                                       or set(qs) == s or {tuple(x / 2 for x in q) for q in s} == set(qs)],
                          "second_four_parts": len(rest_parts)}
say("hands_as_lines", hands)

# ---------------------------------------------------------------- P12 (floating point)
import numpy as np  # noqa: E402

Ln_ = {q: np.array(L4[q], dtype=float) for q in "ijk"}
Mn = np.array(M4, dtype=float)
E4 = np.eye(4)


def Lw(p, sign=1.0, order="ijk"):
    out = E4
    for q, pk in zip("ijk", p):
        pass
    mats = {q: np.cos(pk) * E4 - sign * np.sin(pk) * Ln_[q] for q, pk in zip("ijk", p)}
    out = E4
    for q in order:
        out = out @ mats[q]
    return out


def phases(W1, W2, T, a):
    c, s = np.cos(a), np.sin(a)
    Ti = np.linalg.inv(T)
    flip = np.block([[c * E4, -s * T], [s * Ti, c * E4]])
    U = flip @ np.block([[W1, np.zeros((4, 4))], [np.zeros((4, 4)), W2]])
    assert np.allclose(U @ U.T, np.eye(8))
    return np.sort(np.abs(np.angle(np.linalg.eigvals(U))))


p12 = {}
for p, a in (((0.3, 0.5, 0.7), 0.4), ((0.11, -0.23, 0.31), 0.9)):
    cc = np.prod(np.cos(p))
    ss = np.prod(np.sin(p))
    Eold = float(np.arccos(np.cos(a) * (cc + ss)))
    Emir = float(np.arccos(np.cos(a) * (cc - ss)))
    W1 = Lw(p)
    W1inv = np.linalg.inv(W1)
    variants = {
        "A: flip is the identity of the four's space, hand two the move undone (the old walk)": (W1inv, E4),
        "B1: flip is the mass pairing, hand two the move undone by the left three": (W1inv, Mn),
        "B2: flip is the mass pairing, hand two the mass's image of the move undone": (Mn @ W1inv @ Mn, Mn),
        "B3: flip is the mass pairing, hand two the mass's image, steps turned, order kept": (Mn @ Lw(p, -1.0) @ Mn, Mn),
        "B4: flip is the mass pairing, hand two the mass's image of the same move": (Mn @ W1 @ Mn, Mn),
        "A3: flip the identity, hand two with steps turned, order kept": (Lw(p, -1.0), E4),
    }
    row = {"E_old": round(Eold, 12), "E_mirror_order": round(Emir, 12)}
    for name, (W2, T) in variants.items():
        ph = phases(W1, W2, T, a)
        row[name] = {"phases": [round(float(x), 9) for x in ph],
                     "all_equal_old_law": bool(np.allclose(ph, Eold)),
                     "count_equal_old_law": int(np.sum(np.isclose(ph, Eold)))}
    p12[f"p={p}, a={a}"] = row
say("P12_laws", p12)

# ---------------------------------------------------------------- added after the first run
# (no predictions were written for these; they are finite checks of shapes seen in the table)
# A1. at every place, each frame names one of the place's three axes (the one on the same two wires)
a1 = {}
for h in FIRST:
    perp = [r for r in FIRST if pair(r, h) == 0]
    names = []
    for fr in (F_v0, F_v1, F_v2):
        used = {i for i, u in enumerate(fr) if pair(h, u) != 0}
        ax_ = [r for r in perp if {i for i, u in enumerate(fr) if pair(r, u) != 0} == used]
        names.append(tuple(sorted(max(r, e8.neg(r)) for r in ax_)))
    lines = {max(r, e8.neg(r)) for r in perp}
    key = (len(perp), len(lines), tuple(len(n) for n in names), len(set(names)) == 3)
    a1[str(key)] = a1.get(str(key), 0) + 1
say("A1_frames_name_axes(at each of 24 places: roots at right angles, lines, axes named per frame, all different)", a1)
# A2. the maps made of the four's mirrors that keep the place: what they do to the three axes
keepW = [[list(r) for r in k] for k in W if [list(r)[0] for r in k] == [1, 0, 0, 0]]
a2 = {}
for g in keepW:
    kind = "flips axes only" if all(g[m][n] == 0 for m in range(4) for n in range(4) if m != n) else "moves an axis"
    a2[kind] = a2.get(kind, 0) + 1
say("A2_mirror_maps_keeping_the_place", a2)
# A3. a place as the difference of two roots of one hand of one copy
a3 = {}
for t in EIGHT:
    for b in (1, 2):
        H = [v for v in COPY[t] if block(v) == b]
        diffs = {}
        for v in H:
            for w in H:
                if pair(v, w) == 1:
                    d = tuple(x - y for x, y in zip(v, w))
                    diffs[d] = diffs.get(d, 0) + 1
        key = (len(diffs), set(diffs) == set(FIRST), sorted(set(diffs.values())))
        a3[str(key)] = a3.get(str(key), 0) + 1
say("A3_differences_inside_a_hand(count, are the first four's 24, times each)", a3)
a3b = {}
for t in EIGHT:
    H1 = [v for v in COPY[t] if block(v) == 1]
    H2 = [v for v in COPY[t] if block(v) == 2]
    ds = {tuple(x - y for x, y in zip(v, w)) for v in H1 for w in H2 if pair(v, w) == 1}
    key = (len(ds), sorted({str(block(d)) for d in ds}), all(trip(d) == (0, 0, 0) for d in ds),
           all(abs(pair(d, W5)) == 2 for d in ds))
    a3b[str(key)] = a3b.get(str(key), 0) + 1
say("A3_differences_between_the_hands(count, block, in storey 5, whole on the fifth wire)", a3b)
# A4. variant B3 at both points: the two cosines against cos a ccc
a4 = {}
for kpt, row in p12.items():
    ph = row["B3: flip is the mass pairing, hand two the mass's image, steps turned, order kept"]["phases"]
    a4[kpt] = {"cosines": sorted({round(float(np.cos(x)), 9) for x in ph})}
for (p, a), kpt in zip((((0.3, 0.5, 0.7), 0.4), ((0.11, -0.23, 0.31), 0.9)), list(p12)):
    a4[kpt]["cos_a_ccc"] = round(float(np.cos(a) * np.prod(np.cos(p))), 9)
    a4[kpt]["sss"] = round(float(np.prod(np.sin(p))), 9)
say("A4_B3_cosines", a4)

with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "results.json"), "w") as fh:
    json.dump(OUT, fh, indent=1, default=str)
