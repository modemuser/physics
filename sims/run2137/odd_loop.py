"""run2137 B3, exact on all roots: the three-meeting loop. For every a and every c with <a,c> = +-1, the configurations
(a, a, c) and (a, -a, c) come back to themselves after the meetings (0,2), (1,2), (0,1) (X2). So any route through an
equal or opposite pair with a third that meets them can be lengthened by 3: both parities of the number of meetings.
Also counted: the largest sets of mutually meetable roots (8, part A5) up to sign: how many."""
import json
from e8tab import R, NR, P, NEG, REFL, MEET
def meet(c, i, j):
    assert MEET[c[i], c[j]]
    d = list(c); d[i] = int(REFL[c[i], c[j]]); d[j] = int(REFL[c[j], c[i]]); return tuple(d)
ok = {'equal': 0, 'opposite': 0}; bad = 0
for a in range(NR):
    for c in range(NR):
        if not MEET[a, c]: continue
        for kind, s in (('equal', (a, a, c)), ('opposite', (a, int(NEG[a]), c))):
            x = meet(meet(meet(s, 0, 2), 1, 2), 0, 1)
            if x == s: ok[kind] += 1
            else: bad += 1
# maximum cliques (size 8) on the 120 classes, counted
reps = sorted({min(i, int(NEG[i])) for i in range(NR)})
odd = {i: {j for j in reps if MEET[i, j]} for i in reps}
count = 0
def ext(cl, cand):
    global count
    if len(cl) == 8: count += 1; return
    for v in sorted(cand):
        if v > (cl[-1] if cl else -1):
            ext(cl + [v], cand & odd[v])
ext([], set(reps))
out = dict(loop3_ok=ok, loop3_fail=bad, max_cliques_of_8_classes=count)
json.dump(out, open('<local-path>', 'w'), indent=1); print(out)
