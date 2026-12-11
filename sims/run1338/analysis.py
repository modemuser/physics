"""Run 1338 analysis of the saved results (no new search): (a) pattern 'square only iff the name of round K was already used', (b) ring tied to the axes."""
import json, re
res = json.load(open('results.json'))["part1"]
# name of round l (1..K) and the initial name, per rule (read off the ring orbit R(l): odd one out 0,1,2,0,1,2 ; states s0..s5)
names = {
 'ringQ':   (lambda l: l % 3, 0), 'ringQ_never': (lambda l: l % 3, 'N'), 'ringQ_init1': (lambda l: l % 3, 1), 'ringQ_init2': (lambda l: l % 3, 2),
 'ring6':   (lambda l: l % 6, 0), 'ring6_never': (lambda l: l % 6, 'N'),
 'ringEven':(lambda l: 'x' if l % 2 else l % 6, 0),       # init = START = state 0 (even)
 'ringOdd': (lambda l: l % 6 if l % 2 else 'x', 'x'),
 'ringEven_never': (lambda l: 'x' if l % 2 else l % 6, 'N'),
}
for r in ('ringQ', 'ring6', 'ringQ_init1'): pass
ok = tot = 0; rows = []
for key, v in res.items():
    rule = key.split(',')[0]
    if rule not in names or v is None: continue
    W0 = int(re.search('W0=(\\d)', key).group(1)); K = int(re.search('K=(\\d)', key).group(1))
    f, init = names[rule]
    seen = {init} | {f(l) for l in range(1, K)}
    pred_unique = f(K) in seen
    obs_unique = v['dimension'] == 1
    tot += 1; ok += (pred_unique == obs_unique)
    if pred_unique != obs_unique: rows.append((key, v['dimension'], pred_unique))
print('rule "square only iff round-K name already used (initial or earlier round)":', ok, 'of', tot, 'cases agree; misses:', rows)
# ring tied to axes: gate i of the ring = axis i; the odd one out at round l is the axis of the third
import itertools
def odd_seq(rev):  # odd one out at rounds 1,2,3
    return [(l * (-1 if rev else 1)) % 3 for l in (1, 2, 3)]
for rev in (False, True):
    s = odd_seq(rev)
    print('ring', 'reversed' if rev else 'forward', 'odd one out at rounds 1,2,3 =', s, '-> the order of the axes it ties to is', ''.join(map(str, s)),
          'class', 'C+ (012,120,201)' if s in ([0,1,2],[1,2,0],[2,0,1]) else 'C- (021,102,210)')
