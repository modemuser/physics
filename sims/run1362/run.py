"""Run 1362: counts on places. Exact. See lab_notes.md (predictions written first)."""
import sys, json, random, itertools
from fractions import Fraction as F
from math import comb, sqrt
sys.path.insert(0, '<local-path>')
from tower import e8, stack
from tower.e8 import pair, add, sub, scale, ROOTS

rOne = (0, 1, 0, 0, 0, 0, 0, 0); rI = (0, 0, 1, 0, 0, 0, 0, 0); rJ = (0, 0, 0, 0, -1, 0, 0, 0); rK = (0, 1, 1, 2, 1, 0, 0, 0)
emb = lambda x: add(add(scale(x[0], rI), scale(x[1], rJ)), scale(x[2], rK))
steps = list(itertools.product((1, -1), repeat=3))
out = {}
assert len(ROOTS) == 240

# T1
t1 = {}
for s in steps:
    e = emb(s); d = {}
    for a in ROOTS:
        d[pair(a, e)] = d.get(pair(a, e), 0) + 1
    t1[str(s)] = dict(sorted(d.items()))
out['T1_step_moves'] = t1
out['T1_shift_by_matches_pairing'] = all(stack.shift_by(emb(s), stack.of_pair(a, n)) == stack.of_pair(a, n + pair(a, emb(s)))
                                         for s in steps for a in ROOTS for n in (-2, 0, 3))

# T4 (needed for T2)
proj = lambda a: (pair(a, rI), pair(a, rJ), pair(a, rK))
def line(p):
    if p == (0, 0, 0): return p
    g = max(abs(c) for c in p)
    from math import gcd
    g = gcd(gcd(abs(p[0]), abs(p[1])), abs(p[2]))
    q = tuple(c // g for c in p)
    for c in q:
        if c != 0:
            return q if c > 0 else tuple(-u for u in q)
lines = {}
pcount = {}
for a in ROOTS:
    lines[line(proj(a))] = lines.get(line(proj(a)), 0) + 1
    pcount[proj(a)] = pcount.get(proj(a), 0) + 1
out['T4_lines'] = {str(k): v for k, v in sorted(lines.items())}
out['T4_number_of_lines'] = len([k for k in lines if k != (0, 0, 0)])
out['T4_projections_by_type'] = {}
for p, c in pcount.items():
    key = str(tuple(sorted(abs(u) for u in p)))
    out['T4_projections_by_type'][key] = out['T4_projections_by_type'].get(key, 0) + c
fixed = [a for a in ROOTS if proj(a) == (0, 0, 0)]
first4 = None
out['T2_fixed_roots'] = len(fixed)
out['T2_fixed_has_place_pair'] = rOne in fixed and e8.neg(rOne) in fixed
rest = [a for a in fixed if a not in (rOne, e8.neg(rOne))]
out['T2_fixed_rest_at_right_angles_to_rOne'] = all(pair(a, rOne) == 0 for a in rest)
out['T2_fixed_rest_count'] = len(rest)

# T2: orbits. The orbit of (alpha, n) under the BCC net is {(alpha, n + <alpha, emb x>)}: one alpha.
# frames reached: n + {a x0 + b x1 + c x2 : x in the net (all coordinates of one parity)}
def reach_set(p, R=4):
    pts = [x for x in itertools.product(range(-R, R + 1), repeat=3) if (x[0] - x[1]) % 2 == 0 and (x[1] - x[2]) % 2 == 0]
    return sorted(set(p[0] * x[0] + p[1] * x[1] + p[2] * x[2] for x in pts))
gens = {}
for p in pcount:
    rs = reach_set(p)
    pos = [v for v in rs if v > 0]
    gens[p] = min(pos) if pos else 0
out['T2_orbit_step_in_frames_by_projection_type'] = {}
for p, g in gens.items():
    key = str(tuple(sorted(abs(u) for u in p)))
    out['T2_orbit_step_in_frames_by_projection_type'].setdefault(key, set()).add(g)
out['T2_orbit_step_in_frames_by_projection_type'] = {k: sorted(v) for k, v in out['T2_orbit_step_in_frames_by_projection_type'].items()}
# stabiliser rank: the places x of the net with <alpha, emb x> = 0 : rank 3 if p = 0, else rank 2
out['T2_every_orbit_is_one_alpha'] = True   # by shift_by: only the frame number changes (checked in T1)
# any nine-vector: shift only adds a multiple of delta
rng = random.Random(1362)
ok = True
for _ in range(200):
    v = tuple(rng.randint(-5, 5) for _ in range(9))
    for s in steps:
        w = stack.shift_by(emb(s), v)
        dlt = tuple(w[i] - v[i] for i in range(9))
        c = dlt[8]
        ok &= dlt == tuple(c * stack.DELTA[i] for i in range(9))
out['T2_any_nine_vector_moves_only_along_delta'] = ok

# T3: moved frames
def moved(beta):
    return frozenset(stack.of_pair(a, pair(a, beta)) for a in ROOTS)
def mirror9(r, v):
    c = stack.form(stack.C9, v, r)
    return tuple(v[i] - c * r[i] for i in range(9))
def closed(S):
    return all(mirror9(r, v) in S for r in S for v in S)
ball2 = set()
for s in steps:
    ball2.add(s)
    for t in steps:
        ball2.add(tuple(s[i] + t[i] for i in range(3)))
ball2.add((0, 0, 0))
ball2 = sorted(ball2)
fr = {x: moved(emb(x)) for x in ball2}
out['T3_places_within_two_hops'] = len(ball2)
out['T3_moved_frames_all_different'] = len(set(fr.values())) == len(ball2)
out['T3_moved_frame_closed_under_own_mirrors'] = all(closed(fr[x]) for x in [(0, 0, 0), (1, 1, 1), (2, 0, 0), (2, 2, 0), (1, -1, 1)])
flat1 = frozenset(stack.of_pair(a, 1) for a in ROOTS)
out['T3_flat_frame_1_closed'] = closed(flat1)
out['T3_flat_frame_1_all_roots_of_stack'] = all(stack.form(stack.C9, v) == 2 for v in flat1)
out['T3_shared_is_right_angles'] = all(len(fr[x] & fr[y]) == sum(1 for a in ROOTS if pair(a, emb(tuple(x[i] - y[i] for i in range(3)))) == 0)
                                       for x in ball2 for y in ball2)
out['T3_shared_with_each_neighbour'] = sorted(set(len(fr[(0, 0, 0)] & fr[s]) for s in steps))
sh = {}
for x in ball2:
    n2 = sum(c * c for c in x)
    sh.setdefault(n2, set()).add(len(fr[(0, 0, 0)] & fr[x]))
out['T3_shared_by_old_distance_squared'] = {str(k): sorted(v) for k, v in sorted(sh.items())}
allc = frozenset.intersection(*fr.values())
out['T3_roots_in_every_moved_frame'] = len(allc)
# how many places (in a box) hold a given root of the stack: a plane of places
box = [x for x in itertools.product(range(-3, 4), repeat=3) if (x[0] - x[1]) % 2 == 0 and (x[1] - x[2]) % 2 == 0]
a = add(rOne, emb((1, 1, 1))); a = tuple(c // 2 for c in a)   # hop neighbour (rOne + rI + rJ + rK)/2
out['T3_hop_neighbour_is_root'] = a in e8.ROOTSET
out['T3_places_in_box_holding_one_root_of_stack'] = {str(n): sum(1 for x in box if pair(a, emb(x)) == n) for n in (0, 1, 3)}
out['T3_box_size'] = len(box)

# T5: the exclusion. D = product over the 13 lines of (move by v) - 1, v in the net (all even), v at right angles to the line
def perp(l):
    for v in itertools.product(range(-2, 3), repeat=3):
        if v != (0, 0, 0) and sum(v[i] * l[i] for i in range(3)) == 0:
            return tuple(2 * c for c in v)
vs = [perp(l) for l in lines if l != (0, 0, 0)]
D = {(0, 0, 0): 1}
for v in vs:
    N = {}
    for x, c in D.items():
        y = tuple(x[i] + v[i] for i in range(3))
        N[y] = N.get(y, 0) + c
        N[x] = N.get(x, 0) - c
    D = {x: c for x, c in N.items() if c != 0}
out['T5_D_terms'] = len(D)
out['T5_D_of_single_one_not_nought'] = len(D) > 0
out['T5_D_coefficients_sum'] = sum(D.values())
def S_of(cfun, x):
    b = emb(x)
    return sum(cfun(a, pair(a, b)) for a in ROOTS)
allz = True
for trial in range(5):
    seed = rng.randint(0, 10 ** 9)
    memo = {}
    def cfun(a, n, memo=memo, seed=seed):
        k = (a, n)
        if k not in memo:
            memo[k] = random.Random(hash((seed, k))).randint(0, 9)
        return memo[k]
    for base in [(0, 0, 0), (1, 1, 1), (2, 0, -2), (3, -1, 1)]:
        tot = sum(c * S_of(cfun, tuple(base[i] + x[i] for i in range(3))) for x, c in D.items())
        allz &= tot == 0
out['T5_D_kills_every_moved_frame_sum'] = allz
# weighted sums too (wire amounts): sum of c * (alpha, node j)
memo = {}
def cf(a, n):
    k = (a, n)
    if k not in memo: memo[k] = random.Random(hash((7, k))).randint(0, 9)
    return memo[k]
wz = True
for j in range(8):
    tot = 0
    for x, c in D.items():
        b = emb(x)
        tot += c * sum(cf(a, pair(a, b)) * a[j] for a in ROOTS)
    wz &= tot == 0
out['T5_D_kills_wire_amounts_too'] = wz

# T6: the address walk
def b1(t, k):
    if (t + k) % 2 or abs(k) > t: return F(0)
    return F(comb(t, (t + k) // 2), 2 ** t)
def p(t, x): return b1(t, x[0]) * b1(t, x[1]) * b1(t, x[2])
def nT(T, x): return sum(p(t, x) for t in range(T + 1))
T = 12
okid = True
for x in [(0, 0, 0), (1, 1, 1), (2, 0, 0), (2, 2, 2), (3, 1, -1), (4, 0, 2)]:
    lhs = nT(T, x) - sum(nT(T, tuple(x[i] + s[i] for i in range(3))) for s in steps) / 8
    rhs = (1 if x == (0, 0, 0) else 0) - p(T + 1, x)
    okid &= lhs == rhs
out['T6_identity_exact_T12'] = okid
DnT = sum(c * nT(8, x) for x, c in D.items())
out['T6_D_of_n8_at_start'] = str(DnT)
out['T6_D_of_n8_not_nought'] = DnT != 0
T = 400
ret = [float(F(comb(2 * t, t), 4 ** t)) ** 3 for t in range(0, T // 2 + 1)]
out['T6_n400_at_start'] = sum(ret)
out['T6_n_at_start_T'] = {str(2 * k): sum(ret[:k + 1]) for k in (1, 5, 25, 100, 200)}
fb = lambda t, k: 0.0 if ((t + k) % 2 or abs(k) > t) else comb(t, (t + k) // 2) / 2 ** t
tab = {}
for x in [(1, 1, 1), (2, 0, 0), (2, 2, 0), (2, 2, 2), (3, 1, 1), (4, 0, 0), (3, 3, 3), (4, 4, 0), (6, 0, 0), (4, 4, 4), (8, 0, 0), (6, 6, 0)]:
    n = sum(fb(t, x[0]) * fb(t, x[1]) * fb(t, x[2]) for t in range(T + 1))
    r = sqrt(sum(c * c for c in x))
    tab[str(x)] = {'r': round(r, 4), 'n400': round(n, 6), 'n400_times_r': round(n * r, 5)}
out['T6_visits_times_distance'] = tab

json.dump(out, open('<local-path>', 'w'), indent=1, default=str)
print(json.dumps(out, indent=1, default=str))
