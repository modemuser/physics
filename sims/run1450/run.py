"""Run 1450: the share rules kept by the event of two on whole signed counts.
Exact rational linear algebra (sympy). No random numbers."""
import itertools, json
from fractions import Fraction

class Basis:
    """Exact row space over the fractions, rows added one by one (pivot dictionary)."""
    def __init__(self): self.piv = {}
    def reduce(self, r):
        r = {j: Fraction(v) for j, v in r.items() if v != 0}
        while r:
            j = min(r)
            if j not in self.piv: return r
            b = self.piv[j]; f = r[j]
            for k, v in b.items():
                nv = r.get(k, 0) - f * v
                if nv == 0: r.pop(k, None)
                else: r[k] = nv
        return r
    def add(self, r):
        r = self.reduce(r)
        if r:
            j = min(r); f = r[j]
            self.piv[j] = {k: v / f for k, v in r.items()}
    def rank(self): return len(self.piv)

def rank_of(rows):
    B = Basis()
    for r in rows: B.add(r)
    return B.rank()

def nullspace_dim(rows, ncols):
    return ncols - rank_of(rows), rows

out = {}

# ---------- Part A: s depends on (n, W)
def partA(W0, K, nothing):
    idx = {}
    for k in range(K + 1):
        W = W0 * 2 ** k
        for n in range(-W, W + 1):
            if (n - W) % 2 == 0:
                idx[(k, n)] = len(idx)
    rows = []
    for k in range(K):
        W = W0 * 2 ** k
        vals = [n for n in range(-W, W + 1) if (n - W) % 2 == 0]
        for n in vals:
            for m in vals:
                r = {}
                for key, c in (((k, n), 1), ((k, m), 1), ((k + 1, n + m), -1), ((k + 1, n - m), -1)):
                    r[idx[key]] = r.get(idx[key], 0) + c
                rows.append(r)
    if nothing:
        for k in range(K + 1):
            if (k, 0) in idx:
                rows.append({idx[(k, 0)]: 1})
    dim, M = nullspace_dim(rows, len(idx))
    # is c n^2 / W a solution, and (if dim == 1) the only one
    v = [Fraction(n * n, W0 * 2 ** k) for (k, n) in sorted(idx, key=idx.get)]
    ok = all(sum(c * v[j] for j, c in r.items()) == 0 for r in M)
    return dim, ok, len(idx), len(rows)

A = {}
for W0 in (1, 2, 3):
    for nothing in (True, False):
        dim, ok, nu, ne = partA(W0, 4, nothing)
        A[f"W0={W0},nothing={nothing}"] = {"dimension": dim, "square_is_kept": ok, "unknowns": nu, "equations": ne}
        print("A", W0, nothing, dim, ok, nu, ne)
out["A"] = A

# ---------- Part B: s depends on the pattern
def sc(p):
    return sum(1 if b == 0 else -1 for b in p)

def partB(levels, symmetric, nothing=True):
    idx = {}
    for W in levels:
        for p in itertools.product((0, 1), repeat=W):
            key = (W, tuple(sorted(p))) if symmetric else (W, p)
            if key not in idx:
                idx[key] = len(idx)
    def ix(W, p):
        return idx[(W, tuple(sorted(p))) if symmetric else (W, p)]
    rows = []
    seen = set()
    for W in levels[:-1]:
        pats = list(itertools.product((0, 1), repeat=W))
        for a in pats:
            for b in pats:
                fb = tuple(1 - x for x in b)
                r = {}
                for j, c in ((ix(W, a), 1), (ix(W, b), 1), (ix(2 * W, a + b), -1), (ix(2 * W, a + fb), -1)):
                    r[j] = r.get(j, 0) + c
                r = {j: c for j, c in r.items() if c != 0}
                t = tuple(sorted(r.items()))
                if r and t not in seen:
                    seen.add(t); rows.append(r)
    if nothing:
        for W in levels:
            for p in itertools.product((0, 1), repeat=W):
                if sc(p) == 0:
                    t = ((ix(W, p), 1),)
                    if t not in seen:
                        seen.add(t); rows.append({ix(W, p): 1})
    ncols = len(idx)
    dim = ncols - rank_of(rows)
    # projection of the solution space on the levels below the top:
    # dim(proj) = dim(null) - dim(null with lower levels forced to 0)
    low = [j for (W, p), j in idx.items() if W != levels[-1]]
    rows2 = rows + [{j: 1} for j in low]
    dim_top_only = ncols - rank_of(rows2)
    return {"unknowns": ncols, "equations": len(rows), "dimension": dim,
            "dimension_seen_below_top": dim - dim_top_only}

B = {}
for levels in ((1, 2, 4), (1, 2, 4, 8), (2, 4, 8)):
    for symmetric in (False, True):
        r = partB(list(levels), symmetric)
        B[f"levels={levels},order_symmetric={symmetric}"] = r
        print("B", levels, symmetric, r)
out["B"] = B

# explicit witness at W = 4 (by hand before the run): n^2/4 + 2t(s1 s3 - s2 s4) + 2u(s1 s4 - s2 s3)
def witness(p, t, u):
    s = [1 if b == 0 else -1 for b in p]
    n = sum(s)
    return Fraction(n * n, 4) + 2 * t * (s[0] * s[2] - s[1] * s[3]) + 2 * u * (s[0] * s[3] - s[1] * s[2])
def s2(p):
    return Fraction(sc(p) ** 2, 2)
bad = 0
for t, u in ((Fraction(1, 8), 0), (0, Fraction(1, 8)), (Fraction(1, 8), Fraction(-1, 16))):
    for a in itertools.product((0, 1), repeat=2):
        for b in itertools.product((0, 1), repeat=2):
            fb = tuple(1 - x for x in b)
            if s2(a) + s2(b) != witness(a + b, t, u) + witness(a + fb, t, u):
                bad += 1
    for p in itertools.product((0, 1), repeat=4):
        if sc(p) == 0 and witness(p, t, u) != 0:
            bad += 1
neg = min(witness(p, Fraction(1, 8), 0) for p in itertools.product((0, 1), repeat=4))
out["witness_W4"] = {"violations": bad, "least_value_at_t=1/8": str(neg),
                     "values_t=1/8": {"".join(map(str, p)): str(witness(p, Fraction(1, 8), 0)) for p in itertools.product((0, 1), repeat=4)}}
print("witness violations", bad, "least value", neg)
json.dump(out, open(__file__.replace("run.py", "results.json"), "w"), indent=1)
