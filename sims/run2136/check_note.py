"""run2136: the coordinator's note, checked exactly on all 240 x 240 ordered root pairs (integers, src/python/physics/e8.py).
Under X2 (a -> s_b(a), b -> s_a(b), both from the old values), for every pair that may meet (<a,b> = +-1):
  <a,b> = +1: a' = a - b, b' = b - a = -a', <a',b'> = -2 (opposite);
  <a,b> = -1: a' = b' = a + b, <a',b'> = +2 (equal).
Also: what a pair that just met can become one tick later if each meets a third chi (second-step products)."""
import sys, json, itertools
import numpy as np
sys.path.insert(0, '<local-path>')
from physics.e8 import ROOTS, CARTAN, INDEX
R = np.array(ROOTS, dtype=np.int64); P = R @ CARTAN @ R.T
out = {}
cnt = {'+1': 0, '-1': 0}; bad = 0; prod_after = {}
for i in range(240):
    for j in range(240):
        p = int(P[i, j])
        if abs(p) != 1:
            continue
        a2 = R[i] - p * R[j]; b2 = R[j] - p * R[i]
        assert tuple(a2) in INDEX and tuple(b2) in INDEX
        q = int(a2 @ CARTAN @ b2)
        key = '+1' if p == 1 else '-1'; cnt[key] += 1
        prod_after.setdefault(key, set()).add(q)
        if p == 1 and not (np.array_equal(a2, R[i] - R[j]) and np.array_equal(b2, -a2)): bad += 1
        if p == -1 and not (np.array_equal(a2, R[i] + R[j]) and np.array_equal(b2, a2)): bad += 1
out['ordered_pairs_checked'] = cnt
out['product_after_meeting'] = {k: sorted(v) for k, v in prod_after.items()}
out['mismatches'] = bad
# can a met pair meet at the next tick? Only if one of them changed. Single change: a'' = s_x(a') with b' fixed.
# b' = +-a', so <s_x a', +-a'> = +-(2 - <a',x>^2) ... = +-(2 - 1) = +-1 when <a',x> = +-1: one outside meeting reopens the pair.
reopen_single = set()
for i in range(240):
    for x in range(240):
        p = int(P[i, x])
        if abs(p) != 1: continue
        a3 = R[i] - p * R[x]
        reopen_single.add(int(a3 @ CARTAN @ R[i]))
out['one_side_meets_x_then_product_with_old_state'] = sorted(reopen_single)
# both sides meet thirds x, y (b' = a' or -a'): product <s_x a, s_y a> over all eligible x, y
both = {}
for i in range(0, 240, 7):
    xs = np.nonzero(np.abs(P[i]) == 1)[0]
    A = R[i] - P[i, xs][:, None] * R[xs]          # s_x a for all eligible x
    G = A @ CARTAN @ A.T
    for v, c in zip(*np.unique(G, return_counts=True)):
        both[int(v)] = both.get(int(v), 0) + int(c)
tot = sum(both.values())
out['both_meet_thirds_product_dist_equalcase'] = {k: round(v / tot, 4) for k, v in sorted(both.items())}
json.dump(out, open('check_note.json', 'w'), indent=1); print(json.dumps(out, indent=1))
