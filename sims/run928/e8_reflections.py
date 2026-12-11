"""Run 908 stretch: order-2 torus elements of compact e8 as 'reflections' of the Euler top.

An order-2 element t of the maximal torus is a homomorphism t : Λ → {±1} (Λ = E8 root lattice),
i.e. an element of Hom(Λ/2Λ, F2) ≅ F2^8. It acts on the root space g_α by α(t) = ±1, so on the
compact real form it multiplies both real components of the root pair ±α by the same sign, and
fixes the Cartan. All shares are preserved. A sign monomial over a multiset S of root pairs is
flipped by t iff <t, Σ_{α∈S} [α]> = 1, where [α] is the class of α in Λ/2Λ.
"""
import itertools
import numpy as np

# E8 roots in R^8: ±e_i ± e_j (112) and (±1/2)^8 with an even number of minus signs (128).
roots = []
for i, j in itertools.combinations(range(8), 2):
    for si in (1, -1):
        for sj in (1, -1):
            v = [0.0] * 8; v[i] = si; v[j] = sj; roots.append(v)
for signs in itertools.product((1, -1), repeat=8):
    if signs.count(-1) % 2 == 0:
        roots.append([0.5 * s for s in signs])
R = np.array(roots)
assert len(R) == 240

# Simple roots (Bourbaki-style, Λ = E8 lattice in the "even coordinate system").
simple = np.array([
    [0.5, -0.5, -0.5, -0.5, -0.5, -0.5, -0.5, 0.5],
    [1, 1, 0, 0, 0, 0, 0, 0],
    [-1, 1, 0, 0, 0, 0, 0, 0],
    [0, -1, 1, 0, 0, 0, 0, 0],
    [0, 0, -1, 1, 0, 0, 0, 0],
    [0, 0, 0, -1, 1, 0, 0, 0],
    [0, 0, 0, 0, -1, 1, 0, 0],
    [0, 0, 0, 0, 0, -1, 1, 0],
], dtype=float)
coef = np.linalg.solve(simple.T, R.T).T              # each root in the simple-root basis
coefI = np.rint(coef).astype(int)
assert np.allclose(coef, coefI), "roots must be integer combinations of simple roots"
cls = coefI % 2                                       # class in Λ/2Λ ≅ F2^8

def key(v): return tuple(int(x) for x in v)

# 1. root pairs ±α share a class; distinct pairs have distinct nonzero classes
pairs = {}
for r, c in zip(R, cls):
    k = tuple(np.where(r != 0, np.sign(r) * np.sign(r[np.nonzero(r)[0][0]]), 0) * np.abs(r))
    pairs.setdefault(k, set()).add(key(c))
assert len(pairs) == 120 and all(len(s) == 1 for s in pairs.values())
pair_classes = [next(iter(s)) for s in pairs.values()]
nonzero = all(any(c) for c in pair_classes)
distinct = len(set(pair_classes)) == 120
print(f"root pairs: {len(pairs)}; every pair class nonzero: {nonzero}; all distinct: {distinct}")

# 2. rank of the classes over F2 (= max number of jointly scrambled sign bits)
def f2_rank(vectors):
    rows = [int(''.join(map(str, v)), 2) for v in vectors]
    rank = 0
    for bit in reversed(range(8)):
        piv = next((r for r in rows if (r >> bit) & 1), None)
        if piv is None: continue
        rows = [r ^ piv if (r >> bit) & 1 and r != piv else r for r in rows if r != piv]
        rank += 1
    return rank
print(f"F2-rank of root-pair classes: {f2_rank(pair_classes)}  (max jointly scrambled bits)")

# 3. which torus elements flip a given pair: exactly half of the 256 (128) for each pair
ts = list(itertools.product((0, 1), repeat=8))
flips = [sum(1 for t in ts if sum(a * b for a, b in zip(t, c)) % 2) for c in pair_classes]
print(f"torus elements flipping each root pair: min {min(flips)}, max {max(flips)} of 256")

# 4. invariant loops: triples of root pairs α, β, γ with α ± β ± γ = 0 (closed under the bracket)
rootset = {key(np.rint(2 * r)) for r in R}
pk = list(pairs.keys())
tri = 0
for a, b, c in itertools.combinations(range(120), 3):
    A, B, C = (np.rint(2 * np.array(pk[x])).astype(int) for x in (a, b, c))
    if any(not np.any(A + sb * B + sc * C) for sb in (1, -1) for sc in (1, -1)):
        tri += 1
        ca, cb, cc = (np.array(pair_classes[x]) for x in (a, b, c))
        assert not np.any((ca + cb + cc) % 2), "a closed triangle must be invariant"
print(f"closed root triangles α±β±γ = 0: {tri}; all invariant under every torus element: True")

# 5. classes of Λ/2Λ hit by roots vs not: 120 nonzero classes are root pairs, the other 135 are
#    norm-4 classes (16 lattice vectors each). So a monomial over S is invariant iff Σ[α] = 0.
print(f"nonzero classes of Λ/2Λ: 255 = 120 (root pairs) + {255 - 120} (norm-4 classes)")
