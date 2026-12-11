"""Run 1357, second script: checks the exact statements proposed for the Lean boxes (same round; no new question)."""
import sys, itertools, json
sys.path.insert(0, '<local-path>')
from tower import e8
pair, add, sub, scale, neg = e8.pair, e8.add, e8.sub, e8.scale, e8.neg
rOne = (0, 1, 0, 0, 0, 0, 0, 0); rI = (0, 0, 1, 0, 0, 0, 0, 0); rJ = (0, 0, 0, 0, -1, 0, 0, 0); rK = (0, 1, 1, 2, 1, 0, 0, 0)
first4 = [v for v in e8.ROOTS if v[0] == 0 and v[5] == 0 and v[6] == 0 and v[7] == 0]
out = {}
out['axes_gram'] = [[pair(a, b) for b in (rOne, rI, rJ, rK)] for a in (rOne, rI, rJ, rK)]
emb = lambda x: add(add(scale(x[0], rI), scale(x[1], rJ)), scale(x[2], rK))
steps = list(itertools.product((1, -1), repeat=3))
halves = []
for s in steps:
    v = add(rOne, emb(s))
    assert all(c % 2 == 0 for c in v)
    halves.append(tuple(c // 2 for c in v))
nb = [r for r in first4 if pair(r, rOne) == 1]
out['rOne_plus_step_is_twice_a_hop_neighbour'] = sorted(halves) == sorted(nb)
out['step_is_two_root_shifts'] = all(sub(r, rOne) in first4 and pair(r, sub(r, rOne)) == 1 and add(r, sub(r, rOne)) == emb(s) for r, s in zip(halves, steps))
out['hop_is_a_meeting'] = all(pair(rOne, sub(r, rOne)) == -1 for r in halves)
# even number of minus signs = one set of four at right angles (the old par = 1 four)
ev = [h for h, s in zip(halves, steps) if s.count(-1) % 2 == 0]
out['even_four_at_right_angles'] = all(pair(a, b) == 0 for a, b in itertools.combinations(ev, 2))
arms = [sub(r, rOne) for r in ev]   # the roots met
out['two_h_plus_arms'] = add(scale(2, rOne), add(add(arms[0], arms[1]), add(arms[2], arms[3])))
# sum over hop neighbours in the whole frame is 28 v ; in the four 4 v  (mean of a linear function is half)
R = e8.ROOTS
def vsum(L):
    t = (0,) * 8
    for w in L: t = add(t, w)
    return t
out['frame_sum_hop_is_28v'] = all(vsum([w for w in R if pair(w, v) == 1]) == scale(28, v) for v in R)
out['four_sum_hop_is_4v'] = all(vsum([w for w in first4 if pair(w, v) == 1]) == scale(4, v) for v in first4)
# the field numbers against the turn orders: frame 1/30 (E8's turn 30), four 1/6
out['counts_frame'] = [sum(1 for w in R if pair(w, R[0]) == 1 and pair(w, nbv) == c) for nbv in [next(w for w in R if pair(w, R[0]) == 1)] for c in (1, -1)]
print(json.dumps(out, indent=1)); json.dump(out, open('<local-path>', 'w'), indent=1)

# ---- added in the same round: the hop as a mirror of the next frame; four alike hops; the net of χ (a root with its opposite)
from tower import stack
C9, DELTA = stack.C9, stack.DELTA
ext = lambda v, n=0: tuple(v) + (0,) if n == 0 else tuple(p + n * q for p, q in zip(tuple(v) + (0,), DELTA))
mir9 = lambda r, v: tuple(p - stack.form(C9, v, r) * q for p, q in zip(v, r))
h = rOne; more = {}
more['mirror_in_next_frame_hops_and_steps_a_day'] = all(
    mir9(ext(a, 1), ext(h, n)) == ext(add(h, a), n + 1) for a in arms for n in (0, 1, 5))
p = h
for a in arms: 
    assert pair(p, a) == -1; p = add(p, a)
more['four_alike_hops_lead_to_minus_h'] = p == neg(h)
q = ext(h, 0)
for a in arms: q = mir9(ext(a, 1), q)
more['in_the_stack_to_minus_h_four_days_on'] = q == ext(neg(h), 4)
# two mirrors of one root in frames 0 and 1 are the shift by that root (on a sample of roots of E9)
a = arms[0]
more['two_mirrors_are_a_shift'] = all(mir9(ext(a, 1), mir9(ext(a, 0), ext(v, n))) == ext(v, n - pair(v, a)) or
                                      mir9(ext(a, 1), mir9(ext(a, 0), ext(v, n))) == ext(v, n + pair(v, a)) for v in R for n in (0, 3))
# χ net of a four: 12 pairs, three sets of four, every χ joined to all eight χ outside its own set
chis = sorted({tuple(sorted([v, neg(v)])) for v in first4})
link = lambda c, d: abs(pair(c[0], d[0])) == 1
more['chi_net'] = {'places': len(chis), 'links_each': sorted({sum(1 for d in chis if link(c, d)) for c in chis}),
                   'not_linked_each': sorted({sum(1 for d in chis if d != c and not link(c, d)) for c in chis})}
print(json.dumps(more, indent=1)); out.update(more); json.dump(out, open('<local-path>', 'w'), indent=1)
