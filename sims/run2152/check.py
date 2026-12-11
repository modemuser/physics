"""run2152: a slow independent check of engine.py on root VECTORS (no index tables, reflections written out)."""
from physics.engine import *
import random
random.seed(2152)
ipv = lambda u, v: int(u @ C8 @ v)
refl = lambda a, r: a - ipv(a, r) * r


def slow_step(st, t, var, plus1, multi, e=1, phase=0):
    """st: list of [root vector, position 4-vector]"""
    j = (phase + t) % 4
    st = [[a.copy(), x.copy()] for a, x in st]

    def hop(s):
        for c in s:
            a1 = CM @ c[0]; p = -ipv(a1, TH)              # reflection in theta after the eight: W a = a1 + p theta
            c[0] = a1 + p * TH; c[1][j] += p
            assert ipv(c[0], TH) == p                     # g = <W a, theta>

    def partners(s):
        out = {}
        for i, c in enumerate(s):
            on = [k for k, d in enumerate(s) if k != i and (d[1] == c[1]).all()]
            pk = [k for k in on if abs(ipv(c[0], s[k][0])) == 1]
            out[i] = (on, pk)
        res = {}
        for i, (on, pk) in out.items():
            if multi == 'V0' and len(on) == 1 and len(pk) == 1:
                res[i] = pk[0]
            if multi == 'V4' and len(pk) == 1 and len(out[pk[0]][1]) == 1:
                res[i] = pk[0]
        return res

    def meet(s, cfirst):
        pm = partners(s)
        new = [[c[0].copy(), c[1].copy()] for c in s]
        for i, k in pm.items():
            a = CM @ s[i][0] if cfirst else s[i][0]; b = CM @ s[k][0] if cfirst else s[k][0]
            pr = ipv(a, b)
            if pr == -1:
                r = a + b
            elif plus1 == 'own':
                r = a - b
            else:
                r = (a - b) if i < k else (b - a)
            assert ipv(r, r) == 2
            new[i][0] = refl(a, r); new[i][1][j] += e * ipv(a, r)
        return new, set(pm)

    if var == 'A':
        hop(st); st, _ = meet(st, False)
    elif var == 'Ap':
        st, _ = meet(st, False); hop(st)
    else:
        new, met = meet(st, True)
        free = [[c[0].copy(), c[1].copy()] for c in st]; hop(free)
        st = [new[i] if i in met else free[i] for i in range(len(st))]
    return st


bad = 0; n_cases = 0; mt = 0
for var in ('A', 'Ap', 'B'):
    for plus1 in ('own', 'one'):
        for multi in ('V0', 'V4'):
            for trial in range(40):
                n = random.choice((2, 3, 4)); ph = random.randrange(4)
                idxs = [random.randrange(240) for _ in range(n)]
                xs = [np.array([random.randrange(2), 0, 0, 0]) for _ in range(n)]
                st = [[R[i].copy(), x.copy()] for i, x in zip(idxs, xs)]
                ia = np.array([idxs]); x = np.array([xs], dtype=np.int64)
                for t in range(40):
                    st = slow_step(st, t, var, plus1, multi, phase=ph)
                    ia, x, m = step(ia, x, t, var, plus1, multi, 1, 'link', None, ph); mt += int(m.sum())
                    ok = all((R[ia[0, i]] == st[i][0]).all() and (x[0, i] == st[i][1]).all() for i in range(n))
                    bad += not ok
                n_cases += 1
print(f"slow check: {n_cases} systems x 40 ticks, {mt} chronon-meetings, mismatching ticks: {bad}")
save('slow_check', dict(systems=n_cases, ticks=40, chronon_meetings=mt, mismatching_ticks=bad))
