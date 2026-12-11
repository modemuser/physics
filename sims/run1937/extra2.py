import sys, os, json
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.dirname(os.path.dirname(HERE)))
import numpy as np
from collections import defaultdict, Counter
from physics import tick, labels
from physics.e8 import ROOTS, act
d = json.load(open(os.path.join(HERE, 'results.json')))
gN = np.array(d['gN_matrix'], dtype=np.int64)
TL = {r: labels.tick_frame_label(r) for r in ROOTS}; OL = {r: labels.old_label(r) for r in ROOTS}
tab = defaultdict(Counter)
for a in ROOTS:
    t = TL[a]
    if t.kind in ('Q', 'u^c', 'e^c'):
        # f in the tick's own day sum (A: Y = -f/6 sign convention) and f of the B-frame vector
        tab[(t.kind, t.generation[1])][(tick.day_sum(a), tick.day_sum(act(gN, a)))] += 1
out = {}
for k, v in sorted(tab.items()):
    print(k, dict(v)); out[f'{k[0]}@{k[1]}'] = {str(a): b for a, b in v.items()}
json.dump(out, open(os.path.join(HERE, 'results_extra2.json'), 'w'), indent=1)
# the same without translation: day-sum ladder of the C4-orbit of the A-electron
from physics import tick as T
for a in [r for r in ROOTS if TL[r].kind == 'e^c']:
    gens = T.generations(a)
    print('e^c at place', TL[a].generation[1], 'C4 orbit (same vector, no g): A kinds', [TL[x].kind for x in gens], 'day sums', T.generation_day_sums(a))
