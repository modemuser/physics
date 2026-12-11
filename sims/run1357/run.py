"""Run 1357: places inside one frame. Exact. See predicted.md (written first) and lab_notes.md."""
import sys, json, itertools
from fractions import Fraction as F
sys.path.insert(0, '<local-path>')
from tower import e8, wires, stack

R = e8.ROOTS; pair = e8.pair; add = e8.add; neg = e8.neg; sub = e8.sub; scale = e8.scale
out = {}
assert len(R) == 240

def tpair(a, b, h):  # pairing of the parts of a, b at right angles to root h
    return F(pair(a, b)) - F(pair(a, h) * pair(b, h), 2)

def balls(S, start, sign):
    seen = {start}; front = [start]; res = [1]
    while front:
        nxt = []
        for v in front:
            for w in S:
                if w not in seen and pair(v, w) == sign:
                    seen.add(w); nxt.append(w)
        if nxt: res.append(len(seen))
        front = nxt
    return res

# ---- P1, P2: the whole frame
h = R[0]
hopn = [w for w in R if pair(w, h) == 1]
meetn = [w for w in R if pair(w, h) == -1]
out['P1_degree'] = [len(hopn), len(meetn)]
out['P1_balls_hop'] = balls(R, h, 1)
out['P1_balls_meet'] = balls(R, h, -1)
# opposite pairs in the view at right angles to h: t_w = w - h/2 ; -t_w = h - w - h/2 so partner is h - w
out['P1_opposite_pairs'] = sum(1 for w in hopn if sub(h, w) in hopn) // 2
# rank of the tangent parts is 7 by hand; table of pairings among the 56
out['P1_tangent_pairings'] = sorted({str(tpair(a, b, h)) for a in hopn for b in hopn})
# P2 linear functions
x = (1, 0, 2, -1, 3, 0, 1, 5)
ok_hop = all(sum(pair(w, x) for w in R if pair(w, v) == 1) * 2 == 56 * pair(v, x) for v in R)
ok_meet = all(sum(pair(w, x) for w in R if pair(w, v) == -1) * 2 == -56 * pair(v, x) for v in R)
out['P2_mean_hop_is_half'] = ok_hop; out['P2_mean_meet_is_minus_half'] = ok_meet

# ---- the two fours
first4 = [v for v in R if v[0] == 0 and v[5] == 0 and v[6] == 0 and v[7] == 0]
second4 = [v for v in R if all(pair(v, r) == 0 for r in first4)]
out['fours'] = [len(first4), len(second4)]

def four_report(S, tag):
    res = {}
    h = S[0]
    nb = [w for w in S if pair(w, h) == 1]
    mt = [w for w in S if pair(w, h) == -1]
    res['links'] = len(nb); res['balls_hop'] = balls(S, h, 1); res['balls_meet'] = balls(S, h, -1)
    res['profile'] = [sum(1 for w in S if pair(w, h) == c) for c in (2, 1, 0, -1, -2)]
    # all places alike: same numbers at every root of the four
    res['alike_everywhere'] = all(len([w for w in S if pair(w, v) == 1]) == 8 and balls(S, v, 1) == res['balls_hop'] for v in S)
    # the roots meeting h: split into sets of four at right angles
    tets = [c for c in itertools.combinations(mt, 4) if all(pair(a, b) == 0 for a, b in itertools.combinations(c, 2))]
    res['sets_of_four_arms'] = len(tets)
    res['hub_relation'] = [add(scale(2, h), add(add(c[0], c[1]), add(c[2], c[3]))) == (0,) * 8 for c in tets]
    c = tets[0]
    res['arms_seen_at_right_angles'] = sorted({(str(tpair(a, a, h)), 'self') for a in c} | {(str(tpair(a, b, h)), 'two') for a, b in itertools.combinations(c, 2)})
    res['arms_sum_nought_seen'] = add(add(c[0], c[1]), add(c[2], c[3])) == scale(-2, h)
    # the hop targets h + a_i and their view
    tg = [add(h, a) for a in c]
    res['targets_are_roots_of_four'] = all(t in S for t in tg)
    res['targets_view'] = sorted({str(tpair(a, b, h)) for a, b in itertools.combinations(tg, 2)} | {'self ' + str(tpair(a, a, h)) for a in tg})
    opp = [sub(h, t) for t in tg]   # the place across in the view
    res['opposites_are_the_other_four_links'] = sorted(opp + tg) == sorted(nb)
    # whole steps 2a + h
    st = [add(scale(2, a), h) for a in c]
    res['steps_2a_plus_h'] = {'norm': sorted({pair(s, s) for s in st}), 'pairings': sorted({pair(a, b) for a, b in itertools.combinations(st, 2)}),
                              'sum_nought': add(add(st[0], st[1]), add(st[2], st[3])) == (0,) * 8,
                              'at_right_angles_to_h': all(pair(s, h) == 0 for s in st)}
    # three eights: classes of "at right angles or opposite or same"
    cls = {}
    for v in S:
        if v in cls: continue
        k = len(set(cls.values()))
        for w in S:
            if pair(v, w) in (0, 2, -2): cls[w] = k
    sizes = [sum(1 for v in S if cls[v] == k) for k in range(len(set(cls.values())))]
    res['eights'] = sizes
    res['closed_classes'] = all(pair(v, w) in (0, 2, -2) for v in S for w in S if cls[v] == cls[w])
    res['hops_change_eight'] = all(cls[v] != cls[w] for v in S for w in S if pair(v, w) == 1)
    # direction round the three: targets of the four arms all in one eight, opposites all in the other
    res['four_alike_go_one_way'] = [sorted({(cls[t] - cls[h]) % 3 for t in tg}), sorted({(cls[t] - cls[h]) % 3 for t in opp})]
    # is "one way" consistent at every place? a hop v -> w raises the class by 1 or 2; count per place
    res['per_place_up_down'] = sorted({(sum(1 for w in S if pair(v, w) == 1 and (cls[w] - cls[v]) % 3 == 1),
                                         sum(1 for w in S if pair(v, w) == 1 and (cls[w] - cls[v]) % 3 == 2)) for v in S})
    # do the four going one way always form "four at right angles" (four alike in the view)?
    res['up_four_always_alike'] = all(all(pair(a, b) == 0 for a, b in itertools.combinations(
        [w for w in S if pair(v, w) == 1 and (cls[w] - cls[v]) % 3 == 1], 2)) for v in S)
    # straight on: h, h+a, a, -h, ... closes after 6
    a = c[0]; ring = [h, add(h, a), a, neg(h), neg(add(h, a)), neg(a)]
    res['hexagon'] = all(pair(ring[i], ring[(i + 1) % 6]) == 1 for i in range(6)) and len(set(ring)) == 6
    # two-point field: source at h (U=1), sink at -h (U=-1); by pairing class; U(0)=0 by the mirror; solve U(1)=a
    v1 = nb[0]
    n = {cc: sum(1 for w in S if pair(w, v1) == 1 and pair(w, h) == cc) for cc in (2, 1, 0, -1, -2)}
    deg = sum(n.values())
    # a = (n2*1 + n1*a + n0*0 + n_-1*(-a) + n_-2*(-1)) / deg
    a_val = F(n[2] - n[-2], deg - n[1] + n[-1])
    res['field_counts_from_class_one'] = n; res['field_a'] = str(a_val)
    # check on the full set with exact fractions
    U = {v: {2: F(1), 1: a_val, 0: F(0), -1: -a_val, -2: F(-1)}[pair(v, h)] for v in S}
    res['field_checks'] = all(sum(U[w] for w in S if pair(w, v) == 1) == 8 * U[v] for v in S if v not in (h, neg(h))) if deg == 8 else None
    res['source_strength'] = str(F(1) - F(sum(U[w] for w in S if pair(w, h) == 1), deg))
    return res, c, h

r1, armsA, hA_ = four_report(first4, 'first')
r2, armsB, hB_ = four_report(second4, 'second')
out['P3_P4_P5_P7_first_four'] = r1; out['second_four'] = r2

# ---- P7 on the whole frame
h = R[0]; v1 = hopn[0]
n = {cc: sum(1 for w in R if pair(w, v1) == 1 and pair(w, h) == cc) for cc in (2, 1, 0, -1, -2)}
a_val = F(n[2] - n[-2], 56 - n[1] + n[-1])
U = {v: {2: F(1), 1: a_val, 0: F(0), -1: -a_val, -2: F(-1)}[pair(v, h)] for v in R}
out['P7_frame'] = {'counts': n, 'a': str(a_val),
                   'checks': all(sum(U[w] for w in R if pair(w, v) == 1) == 56 * U[v] for v in R if v not in (h, neg(h)))}

# ---- the old picture of CRY-052 inside the same shape: dA and the wires are neighbours in the four's second 24 (length 4)
UP = wires.UP
dA = tuple(sum(UP[i][j] for i in range(4)) // 2 for j in range(8))
dB = tuple(sum(UP[i][j] for i in range(4, 8)) // 2 for j in range(8))
aA = [sub(scale(2, UP[i]), dA) for i in range(4)]; aB = [sub(scale(2, UP[i]), dB) for i in range(4, 8)]
def in_span_first4(v): return v[0] == 0 and v[5] == 0 and v[6] == 0 and v[7] == 0
# all vectors of length 4 in the first four's lattice: sums of two roots at right angles
len4 = {add(a, b) for a in first4 for b in first4 if pair(a, b) == 0}
nb4 = [w for w in len4 if pair(w, dA) == 2]
out['length4'] = {'count': len(len4), 'dA_in': dA in len4, 'wires_in': all(UP[i] in len4 for i in range(4)),
                  'neighbours_of_dA': len(nb4),
                  'they_are_wires_and_dA_minus_wires': sorted(nb4) == sorted([UP[i] for i in range(4)] + [sub(dA, UP[i]) for i in range(4)]),
                  'roots_at_right_angles_to_dA': sum(1 for r in first4 if pair(r, dA) == 0),
                  'roots_pairing_2_with_dA': sum(1 for r in first4 if pair(r, dA) == 2)}

# ---- P6: rho
rho = e8.RHO
nbr = [w for w in R if pair(w, rho) == 1]
def comps(w):
    # view of w at right angles to rho: t = w - rho/2 ; parts along the first four's three, the second's three, and dA - dB
    A = any(2 * pair(w, a) - pair(rho, a) != 0 for a in aA)
    Bc = any(2 * pair(w, a) - pair(rho, a) != 0 for a in aB)
    dd = sub(dA, dB); D = (2 * pair(w, dd) - pair(rho, dd)) != 0
    return (A, Bc, D)
from collections import Counter
out['P6_rho'] = {'rho_in_fours': [rho in first4, rho in second4], 'neighbours': len(nbr),
                 'split (threeA, threeB, dA-dB) nonzero': {str(k): v for k, v in Counter(comps(w) for w in nbr).items()},
                 'neighbours_in_first_four': sum(1 for w in nbr if w in first4), 'in_second_four': sum(1 for w in nbr if w in second4)}

# ---- P8: unrolled
st = [add(scale(2, a), hA_) for a in armsA]
steps = st + [neg(s) for s in st]
seen = {(0,) * 8}; front = [(0,) * 8]; B = [1]
for k in range(12):
    nxt = []
    for v in front:
        for s in steps:
            w = add(v, s)
            if w not in seen: seen.add(w); nxt.append(w)
    front = nxt; B.append(len(seen))
out['P8_balls'] = B; out['P8_matches_old_net'] = B == [(k + 1) ** 3 + k ** 3 for k in range(13)]
# the same steps against CRY-052's aA: are the 2a+h among the 96 vectors of length 6? and aA has length 12
out['P8_note'] = {'aA_norm': sorted({pair(a, a) for a in aA}), 'steps_norm': sorted({pair(s, s) for s in st})}
# where a place of the unrolled net sits in the web: norm of the point, and level*frame = norm/2 - 1
out['P8_norms_by_distance'] = sorted({pair(v, v) for v in seen})[:8]

# ---- P9: the stack
C9 = stack.C9; DELTA = stack.DELTA
ext = lambda v: tuple(v) + (0,)
five = [ext(hA_)] + [ext(a) for a in armsA[:3]] + [tuple(p + q for p, q in zip(ext(armsA[3]), DELTA))]
tab = [[stack.form(C9, a, b) for b in five] for a in five]
tot = tuple(2 * five[0][j] + sum(five[i][j] for i in range(1, 5)) for j in range(9))
out['P9'] = {'table': tab, 'two_h_plus_four_arms_is_delta': tot == tuple(DELTA)}

json.dump(out, open('<local-path>', 'w'), indent=1, default=str)
print(json.dumps(out, indent=1, default=str))
