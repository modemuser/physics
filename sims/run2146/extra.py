"""run2146, second part (written while run.py ran, after its first lines showed 'bound by meetings 0, freed thousands'):
(1) R1, layout (ii): how long a pair that R1 turns stays together before it parts: every same-pixel state is a start, so
    the largest 'last turning meeting' over all starts is the longest time from a pair's first meeting to its last.
(2) R3, layout (ii) and (i): bounded pairs with meetings: does the pair's centre still drift?
(3) a turning R1 meeting and the classes: equal classes before -> unequal after, for every turning pair (exact, static).
"""
import sys, os, json
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import numpy as np
from collections import Counter
import run as m

o = {}
A, B = np.meshgrid(np.arange(240), np.arange(240), indexing='ij')
A, B = A.ravel(), B.ravel()
r0 = np.stack([A, B], 1)
x0 = np.zeros((len(A), 2, 2), np.int32)

# (3)
t = (m.BIT[:, None] + m.BIT[None, :] == 0) & (np.abs(m.BIT)[:, None] == 1)
a, b = np.nonzero(t)
d_in = m.SIGMA[a] - m.SIGMA[b]; d_out = m.SIGMA[m.STH[a]] - m.SIGMA[m.STH[b]]
o['R1: (difference of classes before, after) over the 6272 turning ordered pairs'] = {
    str(k): v for k, v in sorted(Counter(zip(d_in.tolist(), d_out.tolist())).items())}
assert (d_out == d_in - 2 * m.BIT[a]).all()

# (1)
life = Counter(); nm = Counter(); longest = (0, None)
kinds = Counter()
for ph in range(4):
    S = m.run(m.new_state(x0, r0, ph), 'ii', 'R1', 900, acc=False)
    c0 = m.cls(r0, ph); c1 = m.cls(S['r'], S['t'])
    turned = S['nmeet'] > 0
    assert (S['lastmeet'][turned] < 600).all()                       # nothing still meeting late
    sep = turned & (S['ret'] == 0)
    kinds['starts'] += len(A); kinds['turned at least once'] += int(turned.sum())
    kinds['turned and returned (periodic)'] += int((turned & (S['ret'] > 0)).sum())
    kinds['turned and parted'] += int(sep.sum())
    kinds['turned, classes equal at start'] += int((turned & (c0[:, 0] == c0[:, 1])).sum())
    kinds['turned, classes equal at the end'] += int((turned & (c1[:, 0] == c1[:, 1])).sum())
    for k, v in zip(*np.unique(S['nmeet'][sep], return_counts=True)):
        nm[int(k)] += int(v)
    for k, v in zip(*np.unique(S['lastmeet'][sep] - ph, return_counts=True)):
        life[int(k)] += int(v)
    i = int(np.argmax(np.where(sep, S['lastmeet'], -1)))
    if S['lastmeet'][i] - ph > longest[0]:
        longest = (int(S['lastmeet'][i] - ph), {'phase': ph, 'a': [int(v) for v in m.R[A[i]]], 'b': [int(v) for v in m.R[B[i]]],
                                                'index': [int(A[i]), int(B[i])], 'turning meetings': int(S['nmeet'][i]),
                                                'classes at start': c0[i].tolist(), 'classes at the end': c1[i].tolist(),
                                                'largest separation before the last meeting: see lab notes': None})
o['R1 (ii) same pixel'] = dict(kinds)
o['R1 (ii): turning meetings before parting'] = dict(sorted(nm.items()))
o['R1 (ii): tick of the last turning meeting (from the start), pairs'] = dict(sorted(life.items()))
o['R1 (ii): longest'] = longest

# (2)
for lay in ('ii', 'i'):
    cnt = Counter()
    for ph in range(4):
        S = m.run(m.new_state(x0, r0, ph), lay, 'R3', 600, acc=False)
        c0 = m.cls(r0, ph)
        pm = (S['ret'] > 0) & (S['nmeet_ret'] > 0)
        P = S['ret'][pm]; cd = S['cdisp_ret'][pm]; s = c0[pm]
        free = -15 * s.sum(1) * P // 60 if lay == 'ii' else 0 * P
        for cl, st, p, n in zip(map(tuple, s.tolist()), (cd == 0).all(1).tolist(), P.tolist(), S['nmeet_ret'][pm].tolist()):
            cnt[str((cl, 'centre back after a period' if st else 'centre moved', 'period %d' % p, 'meetings %d' % n))] += 1
        cnt['pairs'] += int(pm.sum())
        cnt['centre moves as the free sum would'] += int(((cd[:, 0] == free) & (cd[:, 1] == free)).sum())
        cnt['largest separation'] = max(cnt['largest separation'], int(S['maxd'][pm].max()) if pm.any() else 0)
    o[f'R3 ({lay}) same pixel: periodic with meetings'] = dict(sorted(cnt.items(), key=lambda kv: -kv[1] if isinstance(kv[1], int) else 0))
json.dump(o, open(os.path.join(HERE, 'results_extra.json'), 'w'), indent=1)
print(json.dumps(o, indent=1)[:6000])
