"""Run 1251: one round. An irregular net (no lattice), the cone of one link a tick.
(a) keep-and-add: first tick at which M holds B's entry, against the breadth-first count of links.
(b) the scattering tick (2/q_v * sum arriving - reverse, q_v the links at the place), exact
    fractions: first tick at which a link's amount changes when an amount arriving at B changes.
No chance: the net is built from a fixed rule (place i joined to i+1, and to (7i+3) mod 40 when
that adds a link and keeps every place at most 5 links)."""
from fractions import Fraction as F
from collections import deque
import json

P = 40
edges = set()
deg = [0] * P
def add(i, j):
    if i == j or (min(i, j), max(i, j)) in edges or deg[i] >= 5 or deg[j] >= 5:
        return
    edges.add((min(i, j), max(i, j))); deg[i] += 1; deg[j] += 1
for i in range(P - 1):          # a path, not a ring, so the net is open
    add(i, i + 1)
for i in range(P):
    add(i, (7 * i + 3) % P)
links = []                       # oriented links (src, dst); rev of k is k ^ 1
for (i, j) in sorted(edges):
    links += [(i, j), (j, i)]
L = len(links)
arr = {v: [k for k, (s, d) in enumerate(links) if d == v] for v in range(P)}
q = [len(arr[v]) for v in range(P)]

def bfs(src):
    d = [None] * P; d[src] = 0; Q = deque([src])
    while Q:
        u = Q.popleft()
        for k in range(L):
            if links[k][0] == u and d[links[k][1]] is None:
                d[links[k][1]] = d[u] + 1; Q.append(links[k][1])
    return d

A, B = 0, 39
dA, dB = bfs(A), bfs(B)

# (a) keep and add
hold = [set() for _ in range(P)]; hold[A].add('a'); hold[B].add('b')
firstA = [None] * P; firstB = [None] * P
for t in range(0, 30):
    for v in range(P):
        if 'a' in hold[v] and firstA[v] is None: firstA[v] = t
        if 'b' in hold[v] and firstB[v] is None: firstB[v] = t
    new = [set(h) for h in hold]
    for k, (s, d) in enumerate(links):
        new[d] |= hold[s]
    hold = new
a_ok = all(firstA[v] == dA[v] for v in range(P)) and all(firstB[v] == dB[v] for v in range(P))
meet = [max(dA[v], dB[v]) for v in range(P)]
best_meet = min(meet)

# (b) scattering tick, exact
def tick(x):
    return [F(2, q[links[m][0]]) * sum(x[l] for l in arr[links[m][0]]) - x[m ^ 1] for m in range(L)]
x0 = [F((3 * k) % 7 - 3, 5) for k in range(L)]
x1 = list(x0)
for l in arr[B]:
    x1[l] += F(1, 3)              # what arrived at B differs
first_change = [None] * L
xa, xb = x0, x1
T = 25
for t in range(T):
    for l in range(L):
        if first_change[l] is None and xa[l] != xb[l]:
            first_change[l] = t
    xa, xb = tick(xa), tick(xb)
early = [l for l in range(L) if first_change[l] is not None and first_change[l] < dB[links[l][1]]]
equal = sum(1 for l in range(L) if first_change[l] == dB[links[l][1]])
later = [(l, links[l], dB[links[l][1]], first_change[l]) for l in range(L)
         if first_change[l] is not None and first_change[l] > dB[links[l][1]]]
never = [(l, links[l], dB[links[l][1]]) for l in range(L)
         if first_change[l] is None and dB[links[l][1]] < T]

res = dict(places=P, links=L, degrees=sorted(set(q)), dAB=dA[B],
           keepAdd_first_tick_equals_links=a_ok, earliest_meeting_tick=best_meet,
           meeting_places_at_earliest=[v for v in range(P) if meet[v] == best_meet],
           half_of_dAB=dA[B] / 2,
           scatter_links_changed_early=len(early), scatter_links_changed_on_time=equal,
           scatter_links_changed_later=later, scatter_links_never_within_T=never)
print(json.dumps(res, indent=1))
json.dump(res, open(__file__.replace('run.py', 'results.json'), 'w'), indent=1)

# reading the same run against the link's start place: a link can change no sooner than one tick
# after its start place could have heard (d(B, src) + 1), except the links arriving at B at tick 0
by_src = {}
for l in range(L):
    s, d = links[l]
    bound = 0 if d == B else dB[s] + 1
    key = 'on_time' if first_change[l] == bound else ('later' if first_change[l] > bound else 'early')
    by_src.setdefault(key, []).append((l, links[l], bound, first_change[l]))
res['against_start_place'] = {k: (len(v) if k != 'later' else v) for k, v in by_src.items()}
print(json.dumps(res['against_start_place']))
json.dump(res, open(__file__.replace('run.py', 'results.json'), 'w'), indent=1)
