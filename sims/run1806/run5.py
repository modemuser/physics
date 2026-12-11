"""Run 1806 part 5: two-link supports (the E10 sub-lattice) at larger a,b; one four-link and one three-link real root as examples. Run from repo root."""
import sys, itertools, random, json
src = open('sims/run1806/run.py').read().split('# ---- item 1: index')[0]
exec(src)
random.seed(7)
# random E8 vectors: sums of random roots
def rand_lam(k):
    v = Z
    for _ in range(k): v = add(v, random.choice(R))
    return v
tested = bad = 0; fails = []
for _ in range(300):
    l = rand_lam(random.randint(1, 8)); nl = ip(l, l)
    if nl < 2: continue
    k = nl // 2
    # all (a,b) integer with ab = k-1 (including negative factor pairs) on a random pair of links
    ab = k - 1
    pairs = [(a, ab // a) for a in range(-abs(ab) - 1, abs(ab) + 2) if a != 0 and ab != 0 and ab % a == 0] if ab != 0 else [(m, 0) for m in range(-6, 7)]
    if ab == 0: pass
    i, j = random.sample(range(4), 2)
    for a, b in pairs:
        c = [0]*4; c[i] = a; c[j] = b
        assert lnorm(c) == 2 - nl
        tested += 1
        if classify(add(l, link(c))) != 'real': bad += 1; fails.append((l, c))
print("two-link supports: random E8 vectors (sums of up to 8 roots), all (a,b) with ab = k-1 on random link pairs: tested", tested, "not real:", bad)
# lambda = 2*(norm 4 vector), x = (7,1)
O = [r for r in R if ip(R[0], r) == 0]
l = smul(2, add(R[0], O[0])); print("2*(norm 4): norm", ip(l, l), " x=(7,1,0,0):", classify(add(l, link((7, 1, 0, 0)))), " x=(1,7,0,0):", classify(add(l, link((1, 7, 0, 0)))), " x=(-7,-1,0,0):", classify(add(l, link((-7, -1, 0, 0)))))
# 3 links with x = (1,1,1,0): which norm-8 lambda real? count over all norm-8 vectors from sums of 4 roots that are not 2*root
vs = set()
for _ in range(20000):
    v = rand_lam(4)
    if ip(v, v) == 8: vs.add(v)
c3 = [classify(add(v, link((1, 1, 1, 0)))) for v in vs]
from collections import Counter
print("norm-8 lambda (", len(vs), "sampled, incl. 2*root): status of lambda + (n1+n2+n3):", Counter(c3))
two = {v for v in vs if all(2*x == y for x, y in zip([0]*N, v))}
# express with p: class
def pvec(v): return [pair_e(v, k) for k in E8idx]
cl = Counter((tuple(sorted(set(x % 2 for x in pvec(v)))) , c) for v, c in zip(vs, c3))
print("   by (is lambda in 2E8: all p even?) :", Counter((all(x % 2 == 0 for x in pvec(v)), c) for v, c in zip(vs, c3)))
