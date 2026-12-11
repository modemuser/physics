"""run1383, extra: written AFTER seeing run.py's output (not predicted). Two things:
(1) my slip: run.py asked days.nine (one order of the nine mirrors) to keep run 1374's beta; that beta belongs to the
    order 'nodes 1 to 8, then the closing mirror' (or its inverse). Redone with that order.
(2) what run.py's table showed: beta lies on the round the roof's turn carries the hub's direction h through."""
import sys, os, json
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT)
from tower import e8, days
from tower import standard_model as SM
import sympy
from collections import Counter
P = e8.pair; R = e8.ROOTS
BETA = (-7, -9, -12, -15, -10, -6, -3, -1)
CINV = sympy.Matrix(e8.CARTAN).inv()
H = tuple(int(CINV[i, 3]) for i in range(8))
M = SM.build(); ROW = {R[r['i']]: r for r in M['rows']}
def T8(v):
    for j in range(8): v = e8.mirror_node(j, v)
    return tuple(v)
def nineL(v): return tuple(days.closing_mirror(T8(v)))
Mn, tn = days.affine(nineL)
S_b = {r for r in R if P(r, BETA) == 0}
z = (0,) * 8
for _ in range(30): z = nineL(z)
orb = [H]
for _ in range(29): orb.append(T8(orb[-1]))
OUT = {
 'nine_turn_(nodes 1..8 then closing)': {'E8_part_keeps_beta': tuple(e8.mat_apply(Mn, BETA)) == BETA,
     'keeps_betas_28_as_a_set': {tuple(e8.mat_apply(Mn, r)) for r in S_b} == S_b, 'thirty_turns_shift_by': list(z),
     'that_is_minus_beta': z == tuple(-x for x in BETA), 'E8_part_is_the_roofs_turn_then_top_mirror': all(tuple(e8.mat_apply(Mn, r)) == tuple(e8.mirror_root(e8.THETA, T8(r))) for r in R)},
 'roof_turn_on_h': {'round': len(set(orb)), 'pairing_of_h_with_h_after_t_ticks': [P(H, o) for o in orb],
     'steps_of_that_pairing': [P(H, orb[t]) - P(H, orb[t + 1]) for t in range(15)],
     'beta_is_h_after_ticks': orb.index(BETA), 'minus_beta_is_h_after_ticks': orb.index(tuple(-x for x in BETA)),
     'h_after_15_is_minus_h': orb[15] == tuple(-x for x in H),
     'h + h_after_10 + h_after_20 = 0': all(a + b + c == 0 for a, b, c in zip(orb[0], orb[10], orb[20])),
     'cos_between_h_and_beta': str(sympy.Rational(P(H, BETA), 30)),
     'thirty_turn_shift_of_the_nine_turn_is_h_after_5': list(z) == list(orb[5])},
}
# which of the eight rings of the roof's turn holds how many roots of hub level nought; the ring never sharp
seen = set(); rings = []
for r in R:
    if r in seen: continue
    ring = [r]
    while True:
        w = T8(ring[-1])
        if w == r: break
        ring.append(w)
    seen |= set(ring); rings.append(ring)
OUT['rings_of_the_roofs_turn'] = [{'size': len(g), 'roots_at_hub_level_nought': sum(1 for r in g if r[3] == 0),
                                   'by_member_or_group': dict(Counter((ROW[r]['mem'] or ROW[r]['g']) for r in g)),
                                   'hub_levels': dict(sorted(Counter(r[3] for r in g).items()))} for g in rings]
# sharp sets along the round: common roots of the aim at tick 0 and tick t
S = [set(r for r in R if P(r, o) == 0) for o in orb]
OUT['roots_sharp_at_tick_0_and_tick_t'] = [len(S[0] & S[t]) for t in range(30)]
json.dump(OUT, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results_extra.json'), 'w'), indent=1, default=str)
print(json.dumps(OUT, indent=1, default=str))
