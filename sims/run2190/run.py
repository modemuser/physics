"""run2190: 2183's S1 pairing seating plus l-shells with j=l+1/2 filled first (scalar sign, CRY-1978). Run: .venv/bin/python sims/run2190/run.py > sims/run2190/out.txt"""
import csv, os, json
from fractions import Fraction as Fr
ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
MEAS = {}
for r in csv.DictReader(open(os.path.join(ROOT, 'registry/data/iaea_ground_states.csv'))): MEAS[(int(r['z']), int(r['n']))] = (r['symbol'], r['jp'])
NUC = [(0,1),(1,0),(1,1),(1,2),(2,1),(2,2),(3,3),(3,4),(4,5),(5,5),(6,6),(7,7),(8,8),(8,9)]
def orbits(order):
    out = []
    for l in (0, 1, 2):
        js = [Fr(2*l+1, 2)] if l == 0 else ([Fr(2*l+1, 2), Fr(2*l-1, 2)] if order == 'up' else [Fr(2*l-1, 2), Fr(2*l+1, 2)])
        out += [(l, j) for j in js]
    return out
def seat(k, order):
    """list of (l, j, occupancy, capacity) for k nucleons of one species"""
    res = []
    for l, j in orbits(order):
        cap = int(2*j+1); o = min(k, cap); k -= o
        if o: res.append((l, j, o, cap))
    return res
def odd_orbit(k, order):
    s = seat(k, order); return s[-1] if k % 2 else None
def score(order, odd_odd):
    n_ok = 0; rows = []
    for Z, N in NUC:
        sp, jp = MEAS[(Z, N)]; Jm = Fr(jp[:-1]); pm = 1 if jp[-1] == '+' else -1
        par = (-1) ** (sum(o for l, j, o, c in seat(Z, order) + seat(N, order) if l % 2))
        op, on = odd_orbit(Z, order), odd_orbit(N, order)
        if op is None and on is None: J = Fr(0)
        elif op is None: J = on[1]
        elif on is None: J = op[1]
        else: J = odd_odd(op, on)
        ok = (J == Jm and par == pm); n_ok += ok
        nm = ('n' if (Z, N) == (0, 1) else sp) + '-%d' % (Z+N)
        rows.append((nm, J, par, jp, ok))
    return n_ok, rows
rule1 = lambda op, on: Fr(1)                                           # 2183's rule, unchanged
rule2 = lambda op, on: (op[1] + on[1]) if (op[2] * 2 > op[3] and on[2] * 2 > on[3]) else Fr(1)   # extra, post hoc
def show(title, order, rule):
    n, rows = score(order, rule); print('\n==', title, ': J-parity right %d of 14' % n)
    for nm, J, par, jp, ok in rows: print('   %-6s model %s%s  measured %-5s %s' % (nm, J, '+' if par > 0 else '-', jp, 'hit' if ok else 'MISS'))
    return n, [r[0] for r in rows if not r[4]]
R = {}
R['control_j_down_first_rule1'] = show('CONTROL: j = l-1/2 first, 2183 coupling J = 1', 'down', rule1)
R['A_j_up_first_rule1'] = show('A: j = l+1/2 first, 2183 coupling J = 1 (the one change)', 'up', rule1)
R['B_j_up_first_rule2'] = show('B: as A plus extra rule (odd-odd, both odd orbits more than half full: J = j_p + j_n; else 1)', 'up', rule2)
json.dump({k: {'score': v[0], 'misses': v[1]} for k, v in R.items()}, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results.json'), 'w'), indent=1)
