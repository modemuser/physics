"""Run 1806 part 2: which x are real for each E8 orbit rep; second norm-8 orbit; rule test. Run from repo root."""
import sys, itertools, json
sys.path.insert(0, 'sims/run1806')
import importlib.util
spec = importlib.util.spec_from_file_location('r1', 'sims/run1806/run.py')
# re-use definitions without re-running the long part: copy minimal
src = open('sims/run1806/run.py').read().split('# ---- item 1: index')[0]
exec(src)
from collections import Counter, defaultdict
a0, a1, a2, a3 = None, None, None, None
O = [r for r in R if ip(R[0], r) == 0]
a0 = R[0]; a1 = O[0]; a2 = [r for r in O if ip(a1, r) == 0][0]; a3 = [r for r in O if ip(a1, r) == 0 and ip(a2, r) == 0][0]
def orbit_norm8_other():
    for r in R:
        for s in R:
            if ip(r, s) == -1:      # sum of r and s is a root
                pass
    # sum of two norm-4 vectors etc: search norm 8 vectors as sum of 4 orthogonal-ish roots not 2*root
    for r1 in R[:60]:
        for r2 in R:
            for r3 in R[:40]:
                v = add(add(r1, r2), r3)
                for r4 in R[:40]:
                    w_ = add(v, r4)
                    if ip(w_, w_) == 8 and not any(smul(2, r) == w_ for r in R): return w_
l8b = orbit_norm8_other()
say = print
reps = {'0': Z, 'root': a0, 'n4': add(a0, a1), 'n6': add(add(a0, a1), a2), '2root': smul(2, a0), 'n8b': l8b}
# also norm 10, 12 reps: sum of 5 / 6 roots with norm; find some
B = 5
X = list(itertools.product(range(-B, B+1), repeat=4))
res = {}
for key, l in reps.items():
    nl = ip(l, l); k = nl // 2
    real = [c for c in X if lnorm(c) == 2 - nl and (any(c) or nl) and classify(add(l, link(c))) == 'real']
    cands = [c for c in X if lnorm(c) == 2 - nl]
    res[key] = dict(norm=nl, n_cand_x=len(cands), real_x=len(real))
    print(key, 'norm', nl, 'x norm', 2-nl, 'candidates in box', len(cands), 'real', len(real))
    # classify real x by sorted abs pattern
    pat = Counter(tuple(sorted((abs(x) for x in c), reverse=True)) for c in real)
    patc = Counter(tuple(sorted((abs(x) for x in c), reverse=True)) for c in cands)
    print('   real patterns |c| sorted:', dict(pat)); print('   all candidate patterns   :', dict(patc))
    res[key]['real_patterns'] = {str(k): v for k, v in pat.items()}; res[key]['cand_patterns'] = {str(k): v for k, v in patc.items()}
    res[key]['real_x_list'] = real[:80]
json.dump(res, open('sims/run1806/results2.json', 'w'), indent=1)
