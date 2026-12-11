"""Run 1329 (BOT-336 box): what does a loop with an odd sign do to a place's 240 roots?
Places have 8 link slots; a hop is a signed permutation of the 8 slots; holonomy = product of hops.
Roots: 112 signed pairs (+-2 on two wires) + 128 even sign patterns (+-1 on all), doubled coordinates
(as Mixed/Bridge/EightWires.WR, rebuilt here by its meaning; checked against E8's 240 count).
Loops: 2 places 2 links, triangle, square. Fixed seed 1329. One round."""
import itertools, json, random
import numpy as np
random.seed(1329); rng = np.random.default_rng(1329)

pairs = []
for i, j in itertools.combinations(range(8), 2):
    for a in (2, -2):
        for b in (2, -2):
            v = [0]*8; v[i] = a; v[j] = b; pairs.append(tuple(v))
evens = [s for s in itertools.product((1, -1), repeat=8) if s.count(-1) % 2 == 0]
odds = [s for s in itertools.product((1, -1), repeat=8) if s.count(-1) % 2 == 1]
ROOTS = set(pairs) | set(evens); ODDCOPY = set(pairs) | set(odds)
assert len(pairs) == 112 and len(evens) == 128 and len(ROOTS) == 240
# E8 check: all roots have squared length 8 (doubled coords, 4*2) and pairwise inner products in {-8,-4,0,4,8}
R = np.array(sorted(ROOTS)); G = R @ R.T
assert set(np.unique(G)) <= {-8, -4, 0, 4, 8} and np.all(np.diag(G) == 8)

def sp(perm, sgn):  # act: v -> w, w[i] = sgn[i]*v[perm[i]]
    return (tuple(perm), tuple(sgn))
def act(g, v): return tuple(g[1][i]*v[g[0][i]] for i in range(8))
def mul(g, h):  # act g after h
    perm = tuple(h[0][g[0][i]] for i in range(8)); sgn = tuple(g[1][i]*h[1][g[0][i]] for i in range(8))
    return (perm, sgn)
ID = (tuple(range(8)), (1,)*8)
def inv(g):
    p = [0]*8
    for i in range(8): p[g[0][i]] = i
    return (tuple(p), tuple(g[1][p[i]] for i in range(8)))
def par(g): return int(np.prod(g[1]))
def image(g, S): return set(act(g, v) for v in S)
def verdict(g):
    im = image(g, ROOTS)
    if im == ROOTS: return "onto the 240"
    if im == ODDCOPY: return "onto the odd copy (112 pairs + 128 odd patterns)"
    return "other"

def hop(slot_in, slot_out_prev_sign, sign, shuffle):
    """hop between places: carries slot slot_out_prev_sign's coordinate onto slot_in with `sign` (the link's NOT or not);
    other slots permuted by `shuffle` (a permutation fixing nothing special), signs plain (+1)."""
    perm = list(shuffle); sgn = [1]*8
    return perm, sgn

def random_hop(link_sign):
    perm = list(rng.permutation(8)); sgn = [1]*8
    sgn[int(rng.integers(8))] = link_sign   # the link's NOT sits on one slot; every other slot carried plain
    return (tuple(int(x) for x in perm), tuple(sgn))

res = []; ok = True
for name, L in (("two places, two links", 2), ("triangle", 3), ("square", 4)):
    for trial in range(40):
        loop_sign = random.choice((1, -1))
        signs = [1]*L; signs[random.randrange(L)] = loop_sign   # which link carries the NOT is a choice
        if loop_sign == 1 and random.random() < .5:
            signs = [1]*L
        hops = [random_hop(s) for s in signs]
        lap = ID
        for h in hops: lap = mul(h, lap)
        v1 = verdict(lap)
        lap2 = mul(lap, lap); v2 = verdict(lap2)
        # relabelling by arbitrary frames (even and odd) at each place
        F = [(tuple(int(x) for x in rng.permutation(8)), tuple(random.choice((1, -1)) for _ in range(8))) for _ in range(L)]
        hops2 = [mul(F[(i+1) % L], mul(hops[i], inv(F[i]))) for i in range(L)]
        lapF = ID
        for h in hops2: lapF = mul(h, lapF)
        vF = verdict(lapF)
        # each place's own copy under its frame F[i] (E8 -> ?)
        place_copies = [verdict(F[i]) for i in range(L)]
        want = "onto the 240" if loop_sign == 1 else "onto the odd copy (112 pairs + 128 odd patterns)"
        good = (v1 == want) and (par(lap) == loop_sign) and (vF == want if True else True)
        # relabelled lap holonomy is a conjugate by F[0] at the base: it carries F[0]'s own copy, check parity only
        good = good and par(lapF) == loop_sign and (v2 == "onto the 240")
        ok &= good
        res.append(dict(loop=name, loop_sign=loop_sign, lap=v1, two_laps=v2, relabelled_parity=par(lapF),
                        frames_odd_places=sum(1 for f in place_copies if "odd" in f), ok=good))
summary = {}
for r in res:
    k = (r["loop"], r["loop_sign"]); summary.setdefault(k, dict(n=0, lap=set(), two=set(), frames_odd=0, all_ok=True))
    s = summary[k]; s["n"] += 1; s["lap"].add(r["lap"]); s["two"].add(r["two_laps"]); s["frames_odd"] += r["frames_odd_places"]; s["all_ok"] &= r["ok"]

# P5: a NOT on one off-loop slot of the carry flips the parity: loop sign even, extra single NOT elsewhere
g = random_hop(1); g = (g[0], tuple(-x if i == 5 else x for i, x in enumerate(g[1])))
p5 = verdict(g)
# a single NOT alone (EightWires.one_not_breaks): 112 stay, 128 go
one = (tuple(range(8)), (-1,)+(1,)*7)
p_one = (len(image(one, ROOTS) & set(pairs)), len(image(one, ROOTS) & set(odds)), len(image(one, ROOTS) & set(evens)))
# pairs always kept by any signed permutation, 2000 random
pk = all(image((tuple(int(x) for x in rng.permutation(8)), tuple(random.choice((1, -1)) for _ in range(8))), set(pairs)) == set(pairs) for _ in range(2000))
out = dict(all_ok=ok, summary={f"{k[0]} | loop sign {k[1]}": dict(n=v["n"], lap=sorted(v["lap"]), two_laps=sorted(v["two"]),
           frame_places_with_odd_copy=v["frames_odd"], all_ok=v["all_ok"]) for k, v in summary.items()},
           off_loop_single_NOT_on_even_loop=p5, single_NOT_pairs_odds_evens=p_one, pairs_kept_by_2000_random=pk)
json.dump(out, open("<local-path>", "w"), indent=1)
print(json.dumps(out, indent=1))
