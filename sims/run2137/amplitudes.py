"""run2137 part C, tests 2 and 3: signed sums over routes of ticks.

A tick: a matching of the chronons (disjoint pairs, each pair with product +-1), all its meetings applied at once (X2).
  'maximal': every maximal matching is one branch (run 2133's rule, its random choice replaced by the sum of all);
  'all':     every matching, the empty one included.
Weight of a route: per-meeting  (-1)^(number of meetings);  per-reflection  +1.
A_T(C) = sum over routes of T ticks from the start psi_0 ending at configuration C of the weight (exact integers).
Checks, swap sigma of labels 0 and 1, (sigma A)(C) = A(sigma C):
  equivariance  A_T[sigma psi_0] == sigma A_T[psi_0]           (the rule reads states, not labels)
  sym / anti    |A + sigma A|_1, |A - sigma A|_1               (antisymmetric by itself iff sym == 0)
  diagonal      sum |A(C)| over C with c_0 = c_1 (equal), c_0 = -c_1 (opposite)
  put in        psi_0 = delta_C0 - delta_sigmaC0: is A antisymmetric and zero on the equal diagonal?
"""
import sys, json, time, itertools, os
from collections import defaultdict
import numpy as np
from e8tab import R, NR, P, NEG, REFL, MEET
from routes import progress

HERE = '<local-path>'


def matchings(c, mode):
    n = len(c)
    edges = [(i, j) for i in range(n) for j in range(i + 1, n) if MEET[c[i], c[j]]]
    res = []
    def rec(k, used, cur):
        if k == len(edges):
            if mode == 'all':
                res.append(list(cur)); return
            # maximal: no edge left with both ends free
            if all(i in used or j in used for i, j in edges):
                res.append(list(cur))
            return
        i, j = edges[k]
        if i not in used and j not in used:
            rec(k + 1, used | {i, j}, cur + [(i, j)])
        rec(k + 1, used, cur)
    rec(0, frozenset(), [])
    # dedupe (maximal mode can list the same matching once only by construction)
    return res


def tick(A, mode, conv):
    B = defaultdict(int)
    for c, amp in A.items():
        for m in matchings(c, mode):
            d = list(c)
            for i, j in m:
                d[i] = int(REFL[c[i], c[j]]); d[j] = int(REFL[c[j], c[i]])
            w = (-1) ** len(m) if conv == 'meeting' else 1
            B[tuple(d)] += w * amp
    return {k: v for k, v in B.items() if v != 0}


def swap(c):
    return (c[1], c[0]) + tuple(c[2:])


def measures(A):
    keys = set(A) | {swap(c) for c in A}
    sym = sum(abs(A.get(c, 0) + A.get(swap(c), 0)) for c in keys)
    anti = sum(abs(A.get(c, 0) - A.get(swap(c), 0)) for c in keys)
    tot = sum(abs(v) for v in A.values())
    eq = sum(abs(v) for c, v in A.items() if c[0] == c[1])
    op = sum(abs(v) for c, v in A.items() if c[0] == NEG[c[1]])
    eq_signed = sum(v for c, v in A.items() if c[0] == c[1])
    return dict(total=tot, support=len(A), sym=sym, anti=anti, equal_diag=eq, equal_diag_signed=eq_signed,
                opposite_diag=op)


def evolve(psi0, T, mode, conv):
    A = dict(psi0); out = []
    for t in range(1, T + 1):
        A = tick(A, mode, conv)
        out.append(dict(t=t, **measures(A)))
    return A, out


def starts():
    """named starts, exact: three and four chronons."""
    a = 0
    nb1 = [j for j in range(NR) if P[a, j] == 1]
    nbm = [j for j in range(NR) if P[a, j] == -1]
    orth = [j for j in range(NR) if P[a, j] == 0]
    b = nb1[0]
    c3 = [j for j in range(NR) if abs(P[a, j]) == 1 and abs(P[b, j]) == 1 and np.linalg.matrix_rank(np.array([R[a], R[b], R[j]])) == 3][0]
    S = {
        'n3 equal (a,a,c), <a,c>=1': (a, a, nb1[0]),
        'n3 opposite (a,-a,c), <a,c>=1': (a, int(NEG[a]), nb1[0]),
        'n3 (a,b,c) all meet, rank 3': (a, b, c3),
        'n3 (a,b,a) b at +1': (a, b, a),
        'n3 (a,b,c) b at -1, c orth a': (a, nbm[0], [j for j in orth if abs(P[nbm[0], j]) == 1][0]),
    }
    # four: a body of four (all mutual +-1, run 2133's body), and an equal pair with two others
    import random
    rng = random.Random(7)
    def body():
        while True:
            x = rng.randrange(NR); y = rng.choice([j for j in range(NR) if MEET[x, j]])
            cm = [j for j in range(NR) if MEET[x, j] and MEET[y, j]]
            if not cm: continue
            z = rng.choice(cm)
            cm2 = [j for j in cm if MEET[z, j]]
            if cm2: return (x, y, z, rng.choice(cm2))
    S['n4 body of four'] = body()
    S['n4 equal pair + two'] = (a, a, nb1[0], [j for j in nbm if MEET[nb1[0], j]][0])
    S['n4 random'] = tuple(rng.randrange(NR) for _ in range(4))
    S['n4 opposite pair + two'] = (a, int(NEG[a]), nb1[0], [j for j in nbm if MEET[nb1[0], j]][0])
    return S


if __name__ == '__main__':
    t0 = time.time()
    res = {}
    for name, s in starts().items():
        n = len(s)
        T = 8 if n == 3 else 6
        for mode in ('maximal', 'all'):
            for conv in ('meeting', 'reflection'):
                key = f'{name} | {mode} | {conv}'
                A, rows = evolve({s: 1}, T, mode, conv)
                As, _ = evolve({swap(s): 1}, T, mode, conv)
                equiv = all(As.get(swap(c), 0) == v for c, v in A.items()) and len(As) == len(A)
                Ap, rows_p = evolve({s: 1, swap(s): -1} if swap(s) != s else {}, T, mode, conv)
                res[key] = dict(start=[R[x].tolist() for x in s], products=P[np.ix_(s, s)].tolist(), T=T,
                                rows=rows, equivariant=equiv,
                                put_in_antisym=[dict(t=r['t'], sym=r['sym'], equal_diag=r['equal_diag'],
                                                     total=r['total']) for r in rows_p])
                last = rows[-1]
                print(f'{key:70s} T={T} tot={last["total"]} sym={last["sym"]} anti={last["anti"]} '
                      f'eqdiag={last["equal_diag"]} opdiag={last["opposite_diag"]} equiv={equiv} '
                      f'putin_sym={rows_p[-1]["sym"] if rows_p else "-"} putin_eq={rows_p[-1]["equal_diag"] if rows_p else "-"}',
                      flush=True)
                progress('test23', dict(last=key, secs=round(time.time() - t0, 1)))
    # mixed lengths: per-meeting signs summed over T = 0..Tmax (a Weyl-like alternating sum over route lengths)
    progress('test23', dict(stage='done', secs=round(time.time() - t0, 1)))
    json.dump(res, open(f'{HERE}/amplitudes.json', 'w'), indent=0)
    print('secs', round(time.time() - t0, 1))
