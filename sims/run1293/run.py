# run 1293: one NOR fed its own output d ticks back and a background bit; exact counts (fractions)
# x(t+1) = NOR(x(t+1-d), b(t)), t>=0, start = x(-d+1..0) (d bits), b a periodic background.
# Read from tower run 774: node0(t+1)=NOR(node2(t), node3(t)); node2(t)=x(t-2): d=3, b(t)=node3(t).
import json, itertools, sys
from fractions import Fraction
from math import gcd

def share_on_cycle(hist, bstep, bstate, d):
    # hist: tuple of last d x values, newest last; x(t+1-d) is hist[0]
    seen = {}; xs = []
    key = (hist, bstate)
    t = 0
    while key not in seen:
        seen[key] = t
        h, bs = key
        b, bs2 = bstep(bs)
        x = 1 - (h[0] | b)
        xs.append(x)
        key = (h[1:] + (x,), bs2)
        t += 1
    t0 = seen[key]
    cyc = xs[t0:]
    return Fraction(sum(cyc), len(cyc)), len(cyc)

def rot_step(word):  # pure rotation: ring of N bits goes round
    def f(bs):
        return bs[0], bs[1:] + bs[:1]
    return f
def not_step(bs):    # tower's ring of N NOT gates: node i' = not node i-1; read node 0
    b = bs[0]
    new = tuple(1 - bs[(i - 1) % len(bs)] for i in range(len(bs)))
    return b, new

def mean_table(d, N, kind):
    tot = Fraction(0); n = 0; table = {}
    for w in itertools.product((0, 1), repeat=N):
        for h in itertools.product((0, 1), repeat=d):
            if kind == 'rot': p, L = share_on_cycle(h, rot_step(w), w, d)
            else: p, L = share_on_cycle(h, not_step, w, d)
            tot += p; n += 1
            table[p] = table.get(p, 0) + 1
    return tot / n, table

res = {'rot': {}, 'not': {}}
Nmax = int(sys.argv[1]) if len(sys.argv) > 1 else 12
for kind in ('rot', 'not'):
    for d in (1, 2, 3):
        for N in range(1, Nmax + 1):
            m, tab = mean_table(d, N, kind)
            third = Fraction(1, 3) + Fraction(1, 3 * 2 ** N)
            res[kind][f'd{d}N{N}'] = dict(mean=str(m), eq_reader=(m == third), diff_from_third=str(m - Fraction(1, 3)),
                top=sorted(((str(k), v) for k, v in tab.items()), key=lambda z: -z[1])[:6], n_values=len(tab))
            print(kind, d, N, m, float(m - Fraction(1, 3)), 'reader' if m == third else '', 'frac 1/3 starts:', Fraction(tab.get(Fraction(1, 3), 0), 2 ** (N + d)), flush=True)
json.dump(res, open('results_means.json', 'w'), indent=1)
