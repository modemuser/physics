"""Run 1433: do NOTs come in pairs? A (the bridge's nets), B (the tower's pairs), C (the twist and
the two copies of E8). Exact integers and fractions only; every case listed is run in full."""
import itertools, json, re
from fractions import Fraction as F
from collections import Counter

ROOT = "<local-path>"
out = {}

# ---------------------------------------------------------------- E8 in wire coordinates (doubled)
pairs = set()
for i, j in itertools.combinations(range(8), 2):
    for a in (2, -2):
        for b in (2, -2):
            w = [0] * 8; w[i] = a; w[j] = b; pairs.add(tuple(w))
pats = list(itertools.product((1, -1), repeat=8))
even = {p for p in pats if sum(x < 0 for x in p) % 2 == 0}
odd = {p for p in pats if sum(x < 0 for x in p) % 2 == 1}
E8 = pairs | even
E8o = pairs | odd
assert len(pairs) == 112 and len(even) == 128 and len(odd) == 128
dot = lambda u, v: sum(a * b for a, b in zip(u, v))


def apply(M, v):
    return tuple(sum(F(M[r][c]) * v[c] for c in range(8)) for r in range(8))


def integral(v):
    return all(x.denominator == 1 for x in v)


def where(v):
    v = tuple(int(x) for x in v) if integral(v) else None
    if v is None: return "off (not whole in doubled coordinates)"
    if v in pairs: return "pair"
    if v in even: return "even pattern"
    if v in odd: return "odd pattern"
    return "off"


def image_census(M, S):
    return dict(Counter(where(apply(M, v)) for v in S))


I8 = [[int(r == c) for c in range(8)] for r in range(8)]


def diag(signs):
    return [[signs[r] if r == c else 0 for c in range(8)] for r in range(8)]


def mul(A, B):
    return [[sum(F(A[r][k]) * B[k][c] for k in range(8)) for c in range(8)] for r in range(8)]


def scal(c, A):
    return [[F(c) * x for x in row] for row in A]


def refl(r):  # mirror in r (any coordinates): I - 2 r r^T / (r.r)
    rr = dot(r, r)
    return [[F(int(a == b)) - F(2 * r[a] * r[b], rr) for b in range(8)] for a in range(8)]


def keeps(M, S):
    return all(integral(apply(M, v)) and tuple(int(x) for x in apply(M, v)) in S for v in S)


# ---------------------------------------------------------------- the map's matrices (TickAsRounds)
lk = [(a, b, c) for a in (False, True) for b in (False, True) for c in (False, True)]
sg = lambda a, b: -1 if (a and b) else 1
round1 = [[sg(s[0], t[0]) if s[1:] == t[1:] else 0 for t in lk] for s in lk]
round2 = [[sg(s[1], t[1]) if (s[0] == t[0] and s[2] == t[2]) else 0 for t in lk] for s in lk]
round3 = [[sg(s[2], t[2]) if (s[0] == t[0] and s[1] == t[1]) else 0 for t in lk] for s in lk]
par = [(-1) ** sum(s) for s in lk]
scatter8 = [[2 - (8 if s == t else 0) for t in lk] for s in lk]
mirror8 = [[(8 if s == t else 0) - 2 * par[a] * par[b] for b, t in enumerate(lk)] for a, s in enumerate(lk)]
norSign = [1 if s == (False, False, False) else -1 for s in lk]
nandSign = [-1 if s == (True, True, True) else 1 for s in lk]
H = mul(mul(round1, round2), round3)
S1 = scal(F(1, 8), scatter8)
M1 = scal(F(1, 8), mirror8)
assert mul(mul(H, diag(norSign)), H) == [[F(x) for x in row] for row in scatter8]
assert mul(mul(H, diag(nandSign)), H) == [[F(x) for x in row] for row in mirror8]

# ================================================================= A. the bridge's nets
A = {}


def flip_profile(f, nbits, states, which_bits=None):
    """For each bundle name: over every state and every single source bit, Counter of the number
    of the bundle's wires that flip. f(state) -> dict name -> list of bits."""
    res = {}
    for x in states:
        b0 = f(x)
        for i in (which_bits if which_bits is not None else range(nbits)):
            y = list(x); y[i] ^= 1
            b1 = f(tuple(y))
            for name in b0:
                d = sum(u != v for u, v in zip(b0[name], b1[name]))
                res.setdefault(name, Counter())[d] += 1
    return {k: {"flips_counted": dict(sorted(v.items())),
                "always_even": all(d % 2 == 0 for d in v),
                "always_odd": all(d % 2 == 1 for d in v)} for k, v in res.items()}


NOT = lambda l: [1 - b for b in l]
xor_grid = lambda A_, B_: [a ^ b for a in A_ for b in B_]

# A1 two-slit net (SignedCounts): S of n wires, V of n wires balanced; flips of S bits only and of V bits
for n in (2, 4):
    def twoslit(x, n=n):
        S, V = list(x[:n]), list(x[n:])
        P, Q = S + V, S + NOT(V)
        bright, dark = P + Q, P + NOT(Q)
        third_sum, third_diff = bright + dark, bright + NOT(dark)
        return {"S": S, "V": V, "path S++V": P, "path S++NOT V": Q,
                "bright port (2nd event)": bright, "dark port (2nd event)": dark,
                "3rd event, sum": third_sum, "3rd event, difference": third_diff,
                "pair grid of the dark port": xor_grid(dark, dark),
                "pair grid of the bright port": xor_grid(bright, bright)}
    states = [x for x in itertools.product((0, 1), repeat=2 * n) if sum(x[n:]) * 2 == n]
    A[f"two-slit n={n}, flip a bit of S (V balanced)"] = flip_profile(twoslit, 2 * n, states, range(n))
    A[f"two-slit n={n}, flip a bit of V (any V)"] = flip_profile(
        twoslit, 2 * n, list(itertools.product((0, 1), repeat=2 * n)), range(n, 2 * n))
    # the ports' number of ones, every state
    A[f"two-slit n={n}, parity of ones in the ports over all S, balanced V"] = {
        "bright": sorted({sum(twoslit(x)["bright port (2nd event)"]) % 2 for x in states}),
        "dark": sorted({sum(twoslit(x)["dark port (2nd event)"]) % 2 for x in states})}
# n = 2: the ports are 8 wires; which sign patterns (nought +1, one -1)
n = 2
states2 = [x for x in itertools.product((0, 1), repeat=4) if sum(x[2:]) == 1]
portpats = {"bright": set(), "dark": set()}
for x in states2:
    S, V = list(x[:2]), list(x[2:])
    P, Q = S + V, S + NOT(V)
    portpats["bright"].add(tuple(1 - 2 * b for b in P + Q))
    portpats["dark"].add(tuple(1 - 2 * b for b in P + NOT(Q)))
A["two-slit n=2: the ports as sign patterns of 8 wires"] = {
    k: {"distinct": len(v), "in E8's 128 (even)": sum(p in even for p in v), "in the odd 128": sum(p in odd for p in v)}
    for k, v in portpats.items()}


# A2 BOT-326's link: old layer ++ new layer
def nor(a, b): return 1 if (a == 0 and b == 0) else 0


def second(w, j, N):
    i = j >> 1
    if w == "a1": return (i + 1) % N
    if w == "a2": return (i - 1) % N if j % 2 == 0 else (i + 1) % N
    if w == "a4": return (3 * i + 1) % N


def layer(w, x):
    N = len(x)
    if w == "ring2":  # every wire read exactly twice: gate j reads j and j+1
        return [nor(x[j], x[(j + 1) % N]) for j in range(N)]
    return [nor(x[j >> 1], x[second(w, j, N)]) for j in range(2 * N)]


A2 = {}
for w, sizes in (("ring2", range(2, 11)), ("a1", range(2, 11)), ("a2", range(2, 11)), ("a4", (2, 4, 8))):
    tot = Counter()
    for N in sizes:
        prof = flip_profile(lambda x: {"link": list(x) + layer(w, x)}, N,
                            list(itertools.product((0, 1), repeat=N)))["link"]["flips_counted"]
        for d, c in prof.items(): tot[d] += c
    A2[f"{w}: old layer ++ new layer, sizes {list(sizes)}"] = {
        "flips_counted": dict(sorted(tot.items())), "always_even": all(d % 2 == 0 for d in tot)}
A["BOT-326 link (two layers)"] = A2

# A3 whole layers of plain NOR nets (one NOR a tick), depth 1..3, and the two-layer link at depth
A3 = {}
for w, sizes in (("a1", (2, 3, 4, 5)), ("a2", (2, 3, 4, 5)), ("a4", (2, 4))):
    tot = {d: Counter() for d in (1, 2, 3)}
    totlink = {d: Counter() for d in (2, 3)}
    for N in sizes:
        def layers(x, w=w):
            Ls = [list(x)]
            for _ in range(3): Ls.append(layer(w, Ls[-1]))
            d = {f"layer {k}": Ls[k] for k in (1, 2, 3)}
            d.update({f"layers {k-1}++{k}": Ls[k - 1] + Ls[k] for k in (2, 3)})
            return d
        prof = flip_profile(layers, N, list(itertools.product((0, 1), repeat=N)))
        for k in (1, 2, 3):
            for d, c in prof[f"layer {k}"]["flips_counted"].items(): tot[k][d] += c
        for k in (2, 3):
            for d, c in prof[f"layers {k-1}++{k}"]["flips_counted"].items(): totlink[k][d] += c
    for k in (1, 2, 3):
        A3[f"{w} sizes {list(sizes)}: layer {k}"] = {"odd_cases": sum(c for d, c in tot[k].items() if d % 2),
                                                    "even_cases": sum(c for d, c in tot[k].items() if d % 2 == 0)}
    for k in (2, 3):
        A3[f"{w} sizes {list(sizes)}: layers {k-1}++{k}"] = {
            "odd_cases": sum(c for d, c in totlink[k].items() if d % 2),
            "even_cases": sum(c for d, c in totlink[k].items() if d % 2 == 0)}
# diff_at_odd_lag: i at layer 0, j at layer 1; bundle (NOT NOT i, NOT j) at layer 2
A3["DifferenceParity.diff_at_odd_lag bundle (NOT NOT i, NOT j)"] = flip_profile(
    lambda x: {"b": [1 - (1 - x[0]), 1 - x[1]]}, 2, list(itertools.product((0, 1), repeat=2)))["b"]
A["whole NOR layers (BOT-327 setting)"] = A3

# A4 ring of NOTs (BOT-329): x'_k = NOT x_{k-1}
A4 = {}
for N in range(2, 10):
    def ringread(x, N=N):
        st = list(x); g0 = []
        for t in range(2 * N):
            g0.append(st[0]); st = [1 - st[(k - 1) % N] for k in range(N)]
        return {"gate 0 over one lap": g0[:N], "gate 0 over two laps": g0, "all gates at one tick": list(x)}
    prof = flip_profile(ringread, N, list(itertools.product((0, 1), repeat=N)))
    A4[f"N={N}"] = {k: v["flips_counted"] for k, v in prof.items()}
A["ring of NOTs (BOT-329)"] = A4
out["A"] = A

# ================================================================= B. the tower's pairs
B = {}
pairing = [(k, k + 4) for k in range(4)]
signsets = [frozenset(c) for r in range(9) for c in itertools.combinations(range(8), r)]
keep4 = [s for s in signsets if all(len(s & {a, b}) % 2 == 0 for a, b in pairing)]
B["sign_sets_keeping_all_four_pair_parities"] = len(keep4)
B["all_of_them_even"] = all(len(s) % 2 == 0 for s in keep4)
B["even_sign_sets"] = sum(len(s) % 2 == 0 for s in signsets)
pp = lambda p: tuple(p[a] * p[b] for a, b in pairing)
cls = Counter(pp(p) for p in pats)
B["parity_classes_of_256"] = {"classes": len(cls), "patterns_each": sorted(set(cls.values()))}
B["even_128_are_the_classes_with_even_minus_count"] = (
    even == {p for p in pats if sum(x < 0 for x in pp(p)) % 2 == 0})
B["classes_hit_by_even_128"] = len({pp(p) for p in even})
B["patterns_with_all_four_pair_parities_plus"] = sum(all(x == 1 for x in pp(p)) for p in pats)
B["pairs_inside_one_tower_pair"] = sum(1 for v in pairs if tuple(i for i in range(8) if v[i]) in pairing)
B["pairs_across_two_tower_pairs"] = 112 - B["pairs_inside_one_tower_pair"]
# monomial stabilizer of the pairing within E8's symmetries
perms_keep = [p for p in itertools.permutations(range(8))
              if {frozenset((p[a], p[b])) for a, b in pairing} == {frozenset(q) for q in pairing}]
B["permutations_keeping_the_pairing"] = len(perms_keep)


def mono_keeps(p, s, S=E8):
    for v in S:
        w = [0] * 8
        for i in range(8): w[p[i]] = -v[i] if i in s else v[i]
        if tuple(w) not in S: return False
    return True


cnt = sum(mono_keeps(p, s) for p in perms_keep for s in signsets)
B["monomial_symmetries_of_E8_keeping_the_pairing"] = cnt
# those that keep each of the four pair parities of every pattern
cnt4 = 0
for p in perms_keep:
    for s in signsets:
        if not mono_keeps(p, s): continue
        ok = True
        for v in pats:
            w = [0] * 8
            for i in range(8): w[p[i]] = -v[i] if i in s else v[i]
            if pp(w) != pp(v): ok = False; break
        cnt4 += ok
B["monomial_symmetries_keeping_each_pair_parity"] = cnt4


# frames: orbit of the pairing frame under E8's simple mirrors
def canon(v):
    for x in v:
        if x: return v if x > 0 else tuple(-y for y in v)


Bl = [[1, -1, -1, -1, -1, -1, -1, 1], [2, 2, 0, 0, 0, 0, 0, 0], [-2, 2, 0, 0, 0, 0, 0, 0],
      [0, -2, 2, 0, 0, 0, 0, 0], [0, 0, -2, 2, 0, 0, 0, 0], [0, 0, 0, -2, 2, 0, 0, 0],
      [0, 0, 0, 0, -2, 2, 0, 0], [0, 0, 0, 0, 0, -2, 2, 0]]


def rf(r, v):
    c = dot(v, r)
    assert (2 * c) % dot(r, r) == 0
    return tuple(a - (2 * c // dot(r, r)) * b for a, b in zip(v, r))


def frame_of(lines): return frozenset(canon(l) for l in lines)


F0 = frame_of([tuple(2 if i == a else (2 if i == b else 0) for i in range(8)) for a, b in pairing] +
              [tuple(2 if i == a else (-2 if i == b else 0) for i in range(8)) for a, b in pairing])
seen = {F0}; front = [F0]
while front:
    nf = []
    for fr in front:
        for r in Bl:
            g = frame_of([rf(r, v) for v in fr])
            if g not in seen: seen.add(g); nf.append(g)
    front = nf
B["frames_in_the_orbit_of_the_pairing_frame"] = len(seen)
B["frame_stabilizer_order (696729600 / orbit)"] = F(696729600, len(seen))

# storeys: roots on the first n Bourbaki nodes, read from the certified list P8
src = open(f"{ROOT}/Physics/Tower/E8Storeys.lean").read()
m = re.search(r"def P8 : List \(List ℤ\) := \[(.*?)\]\]", src, re.S)
P8 = [tuple(int(x) for x in v.split(",")) for v in re.findall(r"\[([-0-9, ]+)\]", m.group(1) + "]")]
roots = P8 + [tuple(-x for x in v) for v in P8]
wire = lambda v: tuple(sum(v[i] * Bl[i][k] for i in range(8)) for k in range(8))
storey = lambda v: max(i + 1 for i in range(8) if v[i])
cum = {}
for n_ in range(1, 9):
    R = [wire(v) for v in roots if storey(v) <= n_]
    P_ = [w for w in R if w in pairs]; H_ = [w for w in R if w in even]
    varying = [k for k in range(8) if len({w[k] for w in H_}) > 1]
    cum[n_] = {"roots": len(R), "pairs": len(P_), "patterns": len(H_),
               "pattern_wires_that_vary": [k + 1 for k in varying],
               "patterns_equal_2^(varying wires - 1)": len(H_) == 2 ** (len(varying) - 1) if varying else None}
B["storeys_cumulative"] = cum
rts = [cum[n_]["roots"] for n_ in range(1, 9)]
B["root_ratios_storey_to_next"] = [str(F(rts[i + 1], rts[i])) for i in range(7)]
B["root_exact_doublings_at"] = [f"{i+1}->{i+2}" for i in range(7) if rts[i + 1] == 2 * rts[i]]
pt = [cum[n_]["patterns"] for n_ in range(1, 9)]
B["pattern_exact_doublings_at"] = [f"{i+1}->{i+2}" for i in range(7) if pt[i + 1] == 2 * pt[i]]
pr = [cum[n_]["pairs"] for n_ in range(1, 9)]
B["pairs_against_D_(n-1) count 2(n-1)(n-2)"] = {n_: (pr[n_ - 1], 2 * (n_ - 1) * (n_ - 2)) for n_ in range(1, 9)}
out["B"] = B

# ================================================================= C. the twist and two copies
C = {}
N1 = diag([-1] + [1] * 7)
C["one_NOT_carries_E8_onto_E8odd"] = {tuple(int(x) for x in apply(N1, v)) for v in E8} == E8o
C["E8odd_inner_products_whole_(in_true_units)"] = all(dot(u, v) % 4 == 0 for u in E8o for v in E8o)
C["E8odd_closed_under_its_own_mirrors"] = all(keeps(refl(r), E8o) for r in odd) and all(
    keeps(refl(r), E8o) for r in list(pairs)[:20])
C["intersection"] = len(E8 & E8o)
U = E8 | E8o
C["union"] = len(U)
# vectors of squared length 2 in D8* = Z^8 u (Z^8 + 1/2), doubled: entries even all, or odd all, squared sum 8
ints = {v for v in itertools.product((-2, 0, 2), repeat=8) if dot(v, v) == 8}
halfs = {v for v in itertools.product((-3, -1, 1, 3), repeat=8) if dot(v, v) == 8}
C["norm2_vectors_of_D8_dual"] = len(ints | halfs)
C["union_equals_norm2_of_D8_dual"] = U == (ints | halfs)
ip = Counter(F(dot(u, v), 4) for u in even for v in odd)
C["inner_products_even_with_odd_patterns"] = {str(k): c for k, c in sorted(ip.items())}
C["union_is_a_root_system"] = keeps(refl(next(iter(even))), U)
# rules on the two copies
C["scatter8 on E8"] = image_census(S1, E8)
C["scatter8 on E8odd"] = image_census(S1, E8o)
C["mirror8 on E8"] = image_census(M1, E8)
C["mirror8 on E8odd"] = image_census(M1, E8o)
NSN = mul(mul(N1, S1), N1)
C["NOT, scatter8, NOT: on E8"] = image_census(NSN, E8)
C["NOT, scatter8, NOT: on E8odd"] = image_census(NSN, E8o)
C["scatter8 then one NOT: on E8"] = image_census(mul(N1, S1), E8)
C["one NOT then scatter8: on E8"] = image_census(mul(S1, N1), E8)
D = diag(par)
C["mirror8 = - D scatter8 D, D = NOTs on the links of odd sign"] = (
    mul(mul(D, scatter8), D) == [[F(-x) for x in row] for row in mirror8])
C["NOTs in D"] = sum(x < 0 for x in par)
C["norSign and nandSign differ at (between rounds)"] = sum(a != b for a, b in zip(norSign, nandSign))
C["NOTs between rounds: NOR rule"] = sum(x < 0 for x in norSign)
C["NOTs between rounds: NAND rule"] = sum(x < 0 for x in nandSign)
# single NOT between rounds: H D_k H / 8 keeps E8 for every k
C["one NOT between rounds keeps E8, each of the 8 positions"] = [
    keeps(scal(F(1, 8), mul(mul(H, diag([-1 if j == k else 1 for j in range(8)])), H)), E8) for k in range(8)]
# full tick with one NOT on a wire: does it alternate copies
Tk = mul(N1, S1)
seq = []
cur = set(E8)
for t in range(3):
    imgs = [apply(Tk, v) for v in cur]
    ok = all(integral(x) for x in imgs)
    nxt = {tuple(int(y) for y in x) for x in imgs} if ok else None
    label = ("E8" if nxt == E8 else "E8odd" if nxt == E8o else "off") if nxt else "off"
    seq.append(label)
    if not nxt or label == "off": break
    cur = nxt
C["tick = scatter8 then NOT on wire 1, from E8"] = seq
# mirrors of the two copies together: refl(h) refl(h') with h even, h' odd
h = (1,) * 8
traces = Counter()
for q in odd:
    Rm = mul(refl(h), refl(q))
    traces[sum(Rm[i][i] for i in range(8))] += 1
C["trace of refl(all-plus pattern) times refl(odd pattern)"] = {str(k): v for k, v in traces.items()}
C["E8 and E8odd mirrors together close"] = all(t.denominator == 1 for t in traces)
# common symmetries: monomial check (D8's group) keeps both
C["swaps and two NOTs keep E8odd"] = mono_keeps((1, 0, 2, 3, 4, 5, 6, 7), frozenset(), E8o) and mono_keeps(
    tuple(range(8)), frozenset({0, 1}), E8o)
out["C"] = C


def clean(o):
    if isinstance(o, dict): return {str(k): clean(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)): return [clean(v) for v in o]
    if isinstance(o, F): return str(o)
    return o


json.dump(clean(out), open(f"{ROOT}/sims/run1433/results.json", "w"), indent=1)
print(json.dumps(clean(out), indent=1))

# ================================================================= added after the first output (stated in lab notes)
X = {}
# (1) the doubling wirings compute every new wire twice (two gates with the same two inputs)
dup = {}
for w, sizes in (("a1", range(2, 13)), ("a2", range(3, 13)), ("a4", (2, 4, 8, 16))):
    ok = True
    for N in sizes:
        ins = [frozenset((j >> 1, second(w, j, N))) if (j >> 1) != second(w, j, N) else frozenset((j >> 1,))
               for j in range(2 * N)]
        c = Counter(ins)
        ok &= all(v % 2 == 0 for v in c.values())
    dup[w] = ok
X["doubling wirings: every gate's input pair occurs an even number of times"] = dup
# (2) storey n's sign patterns = +-(node 1's pattern with NOTs on an even number of wires 1..n-1)
a1p = tuple(Bl[0])
st = {}
for n_ in range(1, 9):
    Hn = {wire(v) for v in roots if storey(v) <= n_ and wire(v) in even}
    free = max(n_ - 1, 0)
    built = set()
    for r in range(0, free + 1, 2):
        for c in itertools.combinations(range(free), r):
            p = tuple(-x if k in c else x for k, x in enumerate(a1p))
            built.add(p); built.add(tuple(-x for x in p))
    st[n_] = {"patterns": len(Hn), "built": len(built), "equal": Hn == built}
X["storey patterns = +-(node-1 pattern with an even set of NOTs on wires 1..n-1)"] = st
out["X"] = X
json.dump(clean(out), open(f"{ROOT}/sims/run1433/results.json", "w"), indent=1)
print(json.dumps(clean(X), indent=1))
