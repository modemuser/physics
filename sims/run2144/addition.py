"""Facts of E8's addition: for k = 1..9, how many ordered k-tuples of roots add to a root, to zero, to neither.

EXACT for every k: c_k(v) = number of ordered k-tuples of roots with sum v is invariant under E8's Weyl group, so it is
stored on dominant vectors only (<v, a_i> >= 0 for all i) and convolved one root at a time:
    c_(k+1)(w) = sum over the 240 roots r of c_k(dom(w - r)).
Cross-checks: direct enumeration for k <= 3 (240^3 = 13,824,000 triples), a sample of 10^6 for k = 4..9.
"""
import time
from fractions import Fraction
from math import comb
import numpy as np
from life import ROOT_ARRAY, CARTAN, GRAM, Progress, save_result

t0 = time.time()
RA = [tuple(int(x) for x in r) for r in ROOT_ARRAY]
Cm = [[int(x) for x in row] for row in CARTAN]


def dom(v):
    v = list(v)
    while True:
        for i in range(8):
            p = sum(Cm[i][j] * v[j] for j in range(8))
            if p < 0:
                v[i] -= p
                break
        else:
            return tuple(v)


def nrm(v):
    return sum(v[i] * Cm[i][j] * v[j] for i in range(8) for j in range(8))


KMAX = 9
cache = {}
def domc(v):
    d = cache.get(v)
    if d is None:
        d = cache[v] = dom(v)
    return d

c = {domc(RA[0]): 1}          # c_1 on dominant vectors: the one dominant root (theta)
theta = domc(RA[0]); zero = (0,) * 8
table = {}
orbit_sizes = {}
def record(k, c):
    root = c.get(theta, 0) * 240
    z = c.get(zero, 0)
    tot = 240 ** k
    table[k] = dict(k=k, total=tot, root=root, zero=z, neither=tot - root - z,
                    share_root=root / tot, share_zero=z / tot, share_neither=(tot - root - z) / tot,
                    share_root_exact=str(Fraction(root, tot)), per_root=c.get(theta, 0))
record(1, c)
for k in range(2, KMAX + 1):
    bound = 2 * (KMAX + 1 - k) ** 2 if k < KMAX else 2      # only what can still reach a root by k = 9
    cand = set()
    for v in c:
        for r in RA:
            w = tuple(a + b for a, b in zip(v, r))
            if nrm(w) <= bound:
                cand.add(domc(w))
    new = {}
    for w in cand:
        s = 0
        for r in RA:
            s += c.get(domc(tuple(a - b for a, b in zip(w, r))), 0)
        new[w] = s
    c = new
    record(k, c)
    print(k, table[k]["root"], table[k]["zero"], "%.6f %.3e" % (table[k]["share_root"], table[k]["share_zero"]),
          "dominant vectors kept", len(c), "%.1fs" % (time.time() - t0), flush=True)

# --- cross-check 1: direct enumeration k = 1, 2, 3
R = ROOT_ARRAY.astype(np.int16); C = CARTAN.astype(np.int16)
def nr(S):
    return ((S @ C) * S).sum(-1)
direct = {}
direct[1] = (240, 0)
p2 = (R[:, None, :] + R[None, :, :]).reshape(-1, 8); n2 = nr(p2)
direct[2] = (int((n2 == 2).sum()), int((n2 == 0).sum()))
r3 = z3 = 0
for i in range(240):
    n3 = nr(p2 + R[i]); r3 += int((n3 == 2).sum()); z3 += int((n3 == 0).sum())
direct[3] = (r3, z3)
for k in (1, 2, 3):
    assert direct[k] == (table[k]["root"], table[k]["zero"]), (k, direct[k], table[k])
print("direct enumeration k = 1, 2, 3 agrees with the orbit count:", direct)
# two roots add to a root iff product -1
ok = bool(((n2 == 2).reshape(240, 240) == (GRAM == -1)).all()); ok0 = bool(((n2 == 0).reshape(240, 240) == (GRAM == -2)).all())
prod_counts = {int(p): int((GRAM[0] == p).sum()) for p in (-2, -1, 0, 1, 2)}
print("a + b a root iff <a,b> = -1:", ok, "; zero iff -2:", ok0, "; products from one root:", prod_counts)

# --- cross-check 2: sample 10^6 for k = 4..9
rng = np.random.default_rng(2144)
sample = {}
for k in range(4, KMAX + 1):
    s = R[rng.integers(0, 240, size=(1_000_000, k))].sum(1); n = nr(s)
    sample[k] = dict(root=float((n == 2).mean()), zero=float((n == 0).mean()))
    print("sample k=%d root %.5f (exact %.5f) zero %.6f (exact %.6f)" % (k, sample[k]["root"], table[k]["share_root"],
                                                                         sample[k]["zero"], table[k]["share_zero"]))

# --- with empties: a neighbourhood of n pixels, each empty or one of 240 roots: 241^n configurations
P = {0: 0.0, **{k: table[k]["share_root"] for k in table}}
nb = {}
for name, n in (("N4", 4), ("N4+", 5), ("N8", 8), ("N8+", 9)):
    rows = []
    tot = 241 ** n; tr = 0
    for m in range(0, n + 1):
        cnt = comb(n, m) * 240 ** m
        rt = comb(n, m) * (table[m]["root"] if m else 0); tr += rt
        rows.append(dict(occupied=m, configurations=cnt, root=rt, share_root=(rt / cnt)))
    def mf(d, n=n):
        return sum(comb(n, m) * d ** m * (1 - d) ** (n - m) * P[m] for m in range(n + 1))
    d = 0.3
    for _ in range(5000):
        d = mf(d)
    d2 = mf(d)
    curve = [[x / 100, mf(x / 100)] for x in range(0, 101, 2)]
    nb[name] = dict(n=n, rows=rows, all_configurations=tot, root=tr, share_root=tr / tot,
                    mean_field_fixed_point=d, mean_field_next=d2, mean_field_slope_at_0=n, mean_field_curve=curve)
    print(name, "share of all 241^%d configurations that give a root: %.5f; mean-field iterate ends at %.4f -> %.4f"
          % (n, tr / tot, d, d2))

out = dict(table=[table[k] for k in sorted(table)], method="exact, Weyl-orbit convolution on dominant vectors",
           direct_k123={str(k): direct[k] for k in direct}, sample_1e6=sample, root_iff_minus1=ok, zero_iff_minus2=ok0,
           products_from_one_root=prod_counts, neighbourhoods=nb, seconds=time.time() - t0)
save_result("addition", out)
Progress().put("addition", dict(table=out["table"], neighbourhoods={k: dict(share_root=v["share_root"],
               fixed=v["mean_field_fixed_point"], nxt=v["mean_field_next"]) for k, v in nb.items()}))
print("seconds", time.time() - t0)
