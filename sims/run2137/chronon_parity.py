"""run2137 part B2 (coordinator's note 3): parity of each chronon's OWN number of meetings (its word of reflections)
along exchange routes. BFS over (configuration, parity vector) to closure (three chronons) or to L = 10 (four)."""
import json, time, random, collections
from e8tab import R, NR, P, MEET, REFL
from routes import moves

def bfs_pv(start, Lcap=10 ** 9):
    n = len(start); z = (0,) * n
    seen = {(start, z): 0}; fr = [(start, z)]; L = 0
    while fr and L < Lcap:
        L += 1; nf = []
        for c, pv in fr:
            for (i, j), d in moves(c):
                q = list(pv); q[i] ^= 1; q[j] ^= 1; k = (d, tuple(q))
                if k not in seen:
                    seen[k] = L; nf.append(k)
        fr = nf
    return seen, not fr

out = {}
t0 = time.time()
d = json.load(open('<local-path>'))
C = collections.Counter()
for r in d['n3']:
    s = tuple(r['start'])
    if r['strict_par0'] is None and r['strict_par1'] is None: continue
    seen, closed = bfs_pv(s)
    sw = (s[1], s[0], s[2])
    pvs = tuple(sorted(pv for (c, pv) in seen if c == sw))
    C[(r['p_ab'], pvs)] += 1
out['n3'] = {str(k): v for k, v in C.items()}
rng = random.Random(5); C4 = collections.Counter(); n4 = 0
while n4 < 120:
    a = rng.randrange(NR); b = rng.choice([j for j in range(NR) if MEET[a, j] or P[a, j] == -2])
    s = (a, b, rng.choice([j for j in range(NR) if MEET[a, j] or MEET[b, j]]), rng.choice([j for j in range(NR) if MEET[a, j] or MEET[b, j]]))
    seen, closed = bfs_pv(s, 8)
    sw = (s[1], s[0]) + s[2:]
    pvs = tuple(sorted(pv for (c, pv) in seen if c == sw))
    if pvs:
        n4 += 1
        own = tuple(sorted({(pv[0], pv[1]) for pv in pvs}))
        tot = tuple(sorted({sum(pv) // 2 % 2 for pv in pvs}))
        C4[(int(P[a, b]), own, tot)] += 1
out['n4_own_parities_of_chronons_0_1__and_route_parity'] = {str(k): v for k, v in C4.items()}
out['secs'] = round(time.time() - t0, 1)
json.dump(out, open('<local-path>', 'w'), indent=1)
print(json.dumps(out, indent=1))
