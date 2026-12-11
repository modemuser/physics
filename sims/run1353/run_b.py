"""Run 1353, part b (after part a's last check failed): which reading of the rule's minus sign is the
same at every frame count. Exact."""
import json, sys, os
sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", ".."))
from tower import e8, stack
R = e8.ROOTS; RHO = e8.RHO
def form9(v, w): return stack.form(stack.C9, v, w)
def mirror9(g, v):
    c = form9(v, g); return tuple(a - c * b for a, b in zip(v, g))
def M(n, v): return mirror9(stack.of_pair(RHO, n), v)
def T(v): return stack.of_pair(e8.neg(stack.w_of(v)), stack.frame_of(v))   # E8 part round, count kept
def N(v): return tuple(-a for a in v)                                       # all nine round: the count too
okM = okN = True; t_moves = set()
for a in R:
    c = e8.pair(a, RHO)
    for m in (-2, 0, 1, 3):
        for k in (1, 2, 3):
            v = stack.of_pair(a, 5)
            okM &= M(m + k, M(m, v)) == stack.of_pair(a, 5 + k * c)
            okN &= N(M(m + k, N(M(m, v)))) == stack.of_pair(a, 5 + k * c)
            got = T(M(m + k, T(M(m, v))))
            if c: t_moves.add((m, k, (stack.frame_of(got) - 5) // c))
out = {"mirrors_at_m_then_m_plus_k_shift_by_k_times_pairing": okM,
       "rule_with_minus_on_all_nine_same_as_mirrors": okN,
       "rule_with_minus_on_E8_part_only_moves_by_(m,k,multiple_of_pairing)": sorted(t_moves),
       "single_rule_with_minus_on_all_nine_sends_count_n_to": "minus n plus (rule's count) times pairing",
       "check_single": all(stack.frame_of(N(M(1, stack.of_pair(a, 4)))) == -4 + e8.pair(a, RHO) for a in R)}
json.dump(out, open(os.path.join(os.path.dirname(__file__), "results_b.json"), "w"), indent=1, default=str)
for k_, v in out.items(): print(k_, ":", v)
