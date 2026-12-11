"""Run 1443: the order of the thirds against the direction of a ring of three: the part that is counting."""
import json, itertools, cmath
from fractions import Fraction as F
out = {}
def tick(s, d):  return tuple(1 - s[(i - d) % 3] for i in range(3))   # d = +1: gate i reads gate i-1 (run 619); d = -1: every wire reversed
def odd_one(s):
    for i in range(3):
        if s[i] != s[(i + 1) % 3] and s[i] != s[(i + 2) % 3]: return i
    return None
w = cmath.exp(2j*cmath.pi/3)
ring = {}
for d, name in ((1, 'wired i-1 to i'), (-1, 'every wire reversed')):
    rows = {}
    for s0 in itertools.product([0, 1], repeat=3):
        s = s0; seq = []; zs = []
        for t in range(7):
            seq.append(odd_one(s)); z = sum((2*b - 1)*w**i for i, b in enumerate(s)); zs.append(z); s = tick(s, d)
        steps = [None if (seq[i] is None) else (seq[i+1] - seq[i]) % 3 for i in range(6)]
        turn = [None if abs(zs[i]) < 1e-9 else round(cmath.phase(zs[i+1]/zs[i])/cmath.pi*3, 6) for i in range(6)]
        rows[''.join(map(str, s0))] = {'odd_one_out': seq, 'step_of_odd_one': steps, 'turn_of_z_in_sixths': turn}
    ring[name] = rows
    print(name); [print(' ', k, v) for k, v in rows.items()]
out['ring'] = ring
# the screw
out['screw_axes'] = {'forward (COS-048)': [t % 3 for t in range(9)], 'reversed': [(-t) % 3 for t in range(9)]}
# orders of three things under "start at another third"
cl = {}
for o in itertools.permutations('xyz'):
    rep = min(o[i:] + o[:i] for i in range(3)); cl.setdefault(''.join(rep), []).append(''.join(o))
out['classes_of_orders'] = cl; print(cl)
# run 651's hub (own code after reading notes/tower-code/runs/run651.py): nodes S, w | a1, a2 | b1..b4; the hub reads one loop a tick
preds = {2: 1, 3: 3, 5: 7}
def mk(order):
    def step(s, t):
        k = order[t % len(order)]
        S = 1 - s[preds[k]]
        return (S, 1 - s[0], 1 - s[0], 1 - s[2], 1 - s[0], 1 - s[4], 1 - s[5], 1 - s[6])
    return step
hub = {}
for order in [(2, 3, 5), (3, 5, 2), (5, 2, 3), (2, 5, 3), (5, 3, 2), (3, 2, 5)]:
    step = mk(order); L = 3; cyc = {}; bas = {}
    for s0 in itertools.product([0, 1], repeat=8):
        x = (s0, 0); p = []
        while x not in p: p.append(x); x = (step(x[0], x[1]), (x[1] + 1) % L)
        c = p[p.index(x):]; k = min(c); bas[k] = bas.get(k, 0) + 1; cyc[k] = c
    res = []
    for k, c in cyc.items():
        P = len(c); shares = [str(F(sum(st[0][i] for st in c), P)) for i in range(8)]
        hubseq = ''.join(str(st[0][0]) for st in sorted(c, key=lambda q: (c.index(q))))
        res.append({'starts': bas[k], 'period': P, 'on_shares_of_the_8_gates': shares, 'hub_over_one_period_from_min_state': hubseq, 'states': sorted(st[0] for st in c)})
    hub[str(order)] = res
    print(order, [(r['starts'], r['period'], r['on_shares_of_the_8_gates'], r['hub_over_one_period_from_min_state']) for r in res])
same = {o: sorted(r['states'] for r in hub[o]) == sorted(r['states'] for r in hub['(2, 3, 5)']) for o in hub}
out['hub'] = {o: [{k: v for k, v in r.items() if k != 'states'} for r in rs] for o, rs in hub.items()}
out['hub_same_set_of_gate_states_as_235'] = same; print(same)
json.dump(out, open('results.json', 'w'), indent=1)
