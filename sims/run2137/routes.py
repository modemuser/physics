"""run2137 part B, test 1: exchange routes of labelled chronons under X2, with their parities.

A configuration is a tuple of root indices, one per labelled chronon. A move is ONE meeting of two chronons i < j
with product +-1: r_i -> s_{r_j}(r_i), r_j -> s_{r_i}(r_j). A route of L meetings has
  per-meeting sign      (-1)^L
  per-reflection sign   (+1)       (two reflections a meeting; also = product over chronons of (-1)^(own meetings))
The exchange of chronons 0 and 1: target (r_1, r_0, r_2, ...) (strict: third parties back home) or any configuration
with chronon 0 at r_1 and chronon 1 at r_0 (loose).
BFS over (configuration, parity of L) until no new pair appears (the closure: every route length is covered), or a
cap on L. Up to E8's Weyl group every ordered start is (a0, b, c) with a0 fixed and b one per product class.
"""
import sys, json, time, itertools, os
import numpy as np
from e8tab import R, NR, P, NEG, REFL, MEET

HERE = '<local-path>'


def progress(key, info):
    fn = f'{HERE}/progress.json'
    try:
        d = json.load(open(fn))
    except Exception:
        d = {'started': time.time(), 'parts': {}}
    d['parts'][key] = info
    d['now'] = time.time()
    tmp = f'{fn}.{os.getpid()}.tmp'
    json.dump(d, open(tmp, 'w'), indent=1)
    os.replace(tmp, fn)


def moves(c):
    n = len(c)
    for i in range(n):
        for j in range(i + 1, n):
            if MEET[c[i], c[j]]:
                d = list(c)
                d[i] = int(REFL[c[i], c[j]]); d[j] = int(REFL[c[j], c[i]])
                yield (i, j), tuple(d)


def bfs(start, Lcap=10 ** 9, maxstates=5 * 10 ** 6):
    """first length at which each (config, parity) is reached, with a predecessor for one route."""
    first = {(start, 0): (0, None, None)}
    frontier = [(start, 0)]
    L = 0
    while frontier and L < Lcap:
        L += 1
        nf = []
        for (c, par) in frontier:
            for ij, d in moves(c):
                key = (d, 1 - par)
                if key not in first:
                    first[key] = (L, (c, par), ij)
                    nf.append(key)
        frontier = nf
        if len(first) > maxstates:
            return first, L, False
    return first, L, not frontier


def route(first, key):
    out = []
    while first[key][1] is not None:
        L, prev, ij = first[key]
        out.append((ij, key[0]))
        key = prev
    out.append((None, key[0]))
    return out[::-1]


def classify(start, Lcap=10 ** 9):
    first, L, closed = bfs(start, Lcap)
    n = len(start)
    sw = (start[1], start[0]) + start[2:]
    res = dict(start=start, closed=closed, depth=L, reached_pairs=len(first),
               reached_configs=len({k[0] for k in first}))
    for par in (0, 1):
        k = (sw, par)
        res[f'strict_par{par}'] = first[k][0] if k in first else None
        loose = [first[kk][0] for kk in first if kk[1] == par and kk[0][0] == start[1] and kk[0][1] == start[0]]
        res[f'loose_par{par}'] = min(loose) if loose else None
        # start itself back by a nonempty route (loops) of each parity
    res['loop_odd'] = first[(start, 1)][0] if (start, 1) in first else None
    ex = {}
    for par in (0, 1):
        k = (sw, par)
        if k in first:
            ex[par] = [(ij, [R[x].tolist() for x in c]) for ij, c in route(first, k)]
    return res, ex


if __name__ == "__main__" and len(sys.argv) == 1:
    t0 = time.time()
    a0 = 0
    reps = {}
    for j in range(NR):
        p = int(P[a0, j])
        reps.setdefault(p, j)
    out = dict(a0=R[a0].tolist(), b_reps={str(p): R[j].tolist() for p, j in reps.items()}, n3=[], examples={})
    # three chronons: all c for each b class
    k = 0
    for p in (2, 1, 0, -1, -2):
        b = reps[p]
        for c in range(NR):
            res, ex = classify((a0, b, c))
            res.update(p_ab=p, p_ac=int(P[a0, c]), p_bc=int(P[b, c]))
            out['n3'].append(res)
            for par, rt in ex.items():
                key = f'n3_p{p}_par{par}'
                if key not in out['examples'] or len(rt) < len(out['examples'][key]['route']):
                    out['examples'][key] = dict(start=[R[x].tolist() for x in (a0, b, c)], route=rt)
            k += 1
            if k % 40 == 0:
                progress('test1_n3', dict(done=k, of=5 * NR, secs=round(time.time() - t0, 1)))
    progress('test1_n3', dict(done=k, of=5 * NR, secs=round(time.time() - t0, 1), stage='done'))
    json.dump(out, open(f'{HERE}/routes_n3.json', 'w'), indent=0)
    print('n3 done', round(time.time() - t0, 1), 's')


def sample(n, nstarts, Lcap, seed, structured=False):
    """n chronons, random starts (or structured: the extra chronons drawn from the roots in span(a, b) and their
    neighbours), routes up to Lcap meetings; which exchanges of 0 and 1 are reached, with which parities."""
    import random
    rng = random.Random(seed)
    rows = []; examples = {}
    for k in range(nstarts):
        a = rng.randrange(NR)
        b = rng.choice([j for j in range(NR) if j != a])
        if structured:
            span = [j for j in range(NR) if (abs(P[a, j]) <= 2 and abs(P[b, j]) <= 2)
                    and np.linalg.matrix_rank(np.array([R[a], R[b], R[j]])) <= 2]
            near = [j for j in range(NR) if MEET[a, j] or MEET[b, j]]
            rest = [rng.choice(span if rng.random() < 0.5 else near) for _ in range(n - 2)]
        else:
            rest = [rng.randrange(NR) for _ in range(n - 2)]
        s = (a, b) + tuple(rest)
        first, L, closed = bfs(s, Lcap)
        sw = (b, a) + tuple(rest)
        row = dict(p_ab=int(P[a, b]), closed=closed, reached=len(first))
        for par in (0, 1):
            row[f'strict_par{par}'] = first[(sw, par)][0] if (sw, par) in first else None
        row['loop_odd'] = first[(s, 1)][0] if (s, 1) in first else None
        rows.append(row)
        if row['strict_par0'] is not None and row['strict_par1'] is not None and 'both' not in examples:
            examples['both'] = dict(start=[R[x].tolist() for x in s],
                                    even=[(ij, [R[x].tolist() for x in c]) for ij, c in route(first, (sw, 0))],
                                    odd=[(ij, [R[x].tolist() for x in c]) for ij, c in route(first, (sw, 1))])
        if row['strict_par0'] is not None and row['p_ab'] != 2 and row['strict_par1'] is None:
            examples.setdefault('even_only', []).append(dict(start=[R[x].tolist() for x in s], row=row))
        if row['strict_par1'] is not None and row['strict_par0'] is None:
            examples.setdefault('odd_only', []).append(dict(start=[R[x].tolist() for x in s], row=row))
    return rows, examples


if __name__ == '__main__' and len(sys.argv) > 1 and sys.argv[1] == 'more':
    t0 = time.time()
    res = {}
    for n, ns, Lc in ((4, 3000, 10), (5, 600, 8)):
        for st in (False, True):
            key = f'n{n}_{"structured" if st else "random"}'
            rows, ex = sample(n, ns, Lc, seed=n + 10 * st, structured=st)
            import collections
            C = collections.Counter((r['p_ab'], r['strict_par0'] is not None, r['strict_par1'] is not None) for r in rows)
            res[key] = dict(Lcap=Lc, starts=ns, counts={str(k): v for k, v in sorted(C.items())},
                            odd_loops=sum(r['loop_odd'] is not None for r in rows),
                            examples={k: (v[:5] if isinstance(v, list) else v) for k, v in ex.items()},
                            secs=round(time.time() - t0, 1))
            progress(f'test1_{key}', dict(stage='done', secs=round(time.time() - t0, 1)))
            print(key, res[key]['counts'], 'odd loops', res[key]['odd_loops'], res[key]['secs'], flush=True)
    json.dump(res, open(f'{HERE}/routes_more.json', 'w'), indent=0)
