"""Run 1460: exact counts for the top-down look at matter. Exact arithmetic only."""
import itertools, json
from fractions import Fraction as F
import sympy as sp

out = {}

# ---------- A. E8 in the even frame, D5 x SU(4) on wires 1-5 and 6-8 ----------
pairs = []
for i, j in itertools.combinations(range(8), 2):
    for si in (1, -1):
        for sj in (1, -1):
            v = [0] * 8; v[i] = 2 * si; v[j] = 2 * sj
            pairs.append(tuple(v))
patterns = [tuple(s) for s in itertools.product((1, -1), repeat=8) if s.count(-1) % 2 == 0]
roots = pairs + patterns
assert len(roots) == 240
D5 = set(range(5)); FAM = {5, 6, 7}
def support(v): return {k for k in range(8) if v[k] != 0}
within5 = [v for v in pairs if support(v) <= D5]
within3 = [v for v in pairs if support(v) <= FAM]
mixed = [v for v in pairs if support(v) & D5 and support(v) & FAM]
par5 = lambda v: sum(1 for k in range(5) if v[k] < 0) % 2
par3 = lambda v: sum(1 for k in range(5, 8) if v[k] < 0) % 2
sixteen_blocks = {}  # by the last three signs
for v in patterns:
    sixteen_blocks.setdefault(v[5:], []).append(v)
lock = all(par5(v) == par3(v) for v in patterns)
even3 = [k for k in sixteen_blocks if sum(1 for x in k if x < 0) % 2 == 0]
odd3 = [k for k in sixteen_blocks if sum(1 for x in k if x < 0) % 2 == 1]
# cyclic turn of wires 6,7,8 (5->6->7->5 in 0-based)
def turn(v):
    v = list(v); return tuple(v[:5] + [v[7], v[5], v[6]])
rootset = set(roots)
turn_keeps = all(turn(v) in rootset for v in roots)
turn3_id = all(turn(turn(turn(v))) == v for v in roots)
fixed_blocks = [k for k in sixteen_blocks if turn((0,) * 5 + k)[5:] == k]
orbits_even = []
seen = set()
for k in even3:
    if k in seen: continue
    o = [k]; x = turn((0,) * 5 + k)[5:]
    while x != k: o.append(x); x = turn((0,) * 5 + x)[5:]
    seen |= set(o); orbits_even.append(o)
out["A"] = {
    "split": {"pairs_within_1to5": len(within5), "pairs_within_6to8": len(within3),
              "pairs_mixed": len(mixed), "patterns_even_last3 (16,4)": sum(len(sixteen_blocks[k]) for k in even3),
              "patterns_odd_last3 (16bar,4bar)": sum(len(sixteen_blocks[k]) for k in odd3)},
    "each_block_size": sorted({len(b) for b in sixteen_blocks.values()}),
    "D5_parity_equals_last3_parity_on_all_128": lock,
    "turn_keeps_240": turn_keeps, "turn_cubed_identity": turn3_id,
    "blocks_fixed_by_turn": [list(k) for k in fixed_blocks],
    "orbits_of_even_blocks": [[list(x) for x in o] for o in orbits_even],
}

# ---------- B. the walk's cubic at 0 and at the doubler ----------
q1, q2, q3, t = sp.symbols('q1 q2 q3 t')
def cubic_coeff(shift):
    k = [shift + t * q for q in (q1, q2, q3)]
    r = sp.cos(k[0]) * sp.cos(k[1]) * sp.cos(k[2]) + sp.sin(k[0]) * sp.sin(k[1]) * sp.sin(k[2])
    ser = sp.series(1 - r**2, t, 0, 4).removeO()
    c3 = sp.expand(ser.coeff(t, 3)); c2 = sp.expand(ser.coeff(t, 2))
    return str(c2), str(c3)
out["B"] = {"at_0 (t^2, t^3 coefficients of 1-r^2)": cubic_coeff(0),
            "at_doubler_(pi/2)^3": cubic_coeff(sp.pi / 2)}

# ---------- C. the mass pairing as NOT on a set of slots ----------
Q3 = [-1, -1, -1, 3, 0]; Y6 = [-2, -2, -2, 3, 3]; T2 = [0, 0, 0, 1, -1]
H3 = [1, -1, 0, 0, 0]; H8 = [1, 1, -2, 0, 0]
evens = [frozenset(s) for n in (0, 2, 4) for s in itertools.combinations(range(5), n)]
assert len(evens) == 16
ch = lambda w, s: sum(w[a] for a in s)
good = []
for n in range(6):
    for m in itertools.combinations(range(5), n):
        m = frozenset(m)
        ok = True
        for s in evens:
            t_ = s ^ m
            if len(t_) % 2: ok = False; break
            if ch(Q3, s) + ch(Q3, t_) != 0 or ch(H3, s) + ch(H3, t_) != 0 or ch(H8, s) + ch(H8, t_) != 0:
                ok = False; break
        if ok: good.append(sorted(m))
names = {}
def name(s):
    s = frozenset(s); q = F(ch(Q3, s), 3); y = F(ch(Y6, s), 6); t3 = F(ch(T2, s), 2)
    return f"{sorted(s)} Q={q} Y={y} T3={t3}"
pairing = []
if good:
    m = frozenset(good[0]); done = set()
    for s in evens:
        if s in done: continue
        t_ = s ^ m; done |= {s, t_}
        pairing.append({"kind": name(s), "partner": name(t_),
                        "pair_T3": str(F(ch(T2, s) + ch(T2, t_), 2)),
                        "pair_Y": str(F(ch(Y6, s) + ch(Y6, t_), 6)),
                        "one_doublet_one_singlet": (ch(T2, s) == 0) != (ch(T2, t_) == 0),
                        "fifth_slot": 4 in s})
out["C"] = {"masks_giving_colourless_lightless_pairs_on_all_16": good, "pairing": pairing}

# ---------- D. a held state on the fifth slot ----------
# carriers: 8 among the three (6 moves + 2 diagonal), W+ W- (move 3<->4), T3, Y
moves = [(a, b) for a in range(3) for b in range(3) if a != b] + [(3, 4), (4, 3)]
def move_touches_fifth(a, b): return 4 in (a, b)
diag = {"H3": H3, "H8": H8, "T2": T2, "Y6": Y6}
unbroken_moves = [mv for mv in moves if not move_touches_fifth(*mv)]
# diagonal combinations a*T2 + b*Y6 with weight 0 on slot 4: a*(-1) + b*3 = 0 -> (a,b) = (3,1)
comb = [3 * T2[i] + 1 * Y6[i] for i in range(5)]
out["D"] = {"moves_not_touching_fifth": len(unbroken_moves), "of_moves": len(moves),
            "diag_H3_H8_weight_on_fifth": [H3[4], H8[4]],
            "T2,Y6 weight on fifth": [T2[4], Y6[4]],
            "the one combination of T3 and Y blind to the fifth (3*T2+Y6 = 6Q?)": comb,
            "equals_6Q": comb == [2 * x for x in Q3],
            "unbroken_count": len(unbroken_moves) + 2 + 1, "broken_count": 12 - (len(unbroken_moves) + 2 + 1)}

json.dump(out, open(__file__.replace("run.py", "results.json"), "w"), indent=1, default=str)
print(json.dumps(out, indent=1, default=str))

# ---------- E. the ring of three NOTs on the family wires ----------
def ring_tick(v):
    v = list(v); return tuple(v[:5] + [-v[7], -v[5], -v[6]])
pairset, patset = set(pairs), set(patterns)
odd_patterns = {tuple(s) for s in itertools.product((1, -1), repeat=8) if s.count(-1) % 2 == 1}
def it(f, v, n):
    for _ in range(n): v = f(v)
    return v
outE = {
    "one_tick_pairs_to_pairs": all(ring_tick(v) in pairset for v in pairs),
    "one_tick_even_patterns_to_odd": all(ring_tick(v) in odd_patterns for v in patterns),
    "two_ticks_equal_turn_twice": all(it(ring_tick, v, 2) == turn(turn(v)) for v in roots),
    "two_ticks_keep_240": all(it(ring_tick, v, 2) in rootset for v in roots),
    "six_ticks_identity": all(it(ring_tick, v, 6) == v for v in roots),
    "three_ticks_identity": all(it(ring_tick, v, 3) == v for v in roots),
    "family_blocks_path_from_(+,-,-)": [list(it(ring_tick, (0,)*5 + (1, -1, -1), n)[5:]) for n in range(7)],
    "family_blocks_path_from_(+,+,+)": [list(it(ring_tick, (0,)*5 + (1, 1, 1), n)[5:]) for n in range(3)],
}
out["E"] = outE
json.dump(out, open(__file__.replace("run.py", "results.json"), "w"), indent=1, default=str)
print(json.dumps(outE, indent=1))
