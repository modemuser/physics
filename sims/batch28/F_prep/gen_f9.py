"""Generate certified reflection-word tables for F9 (EachChiTakesAStorey.lean)."""
import sys
sys.dont_write_bytecode = True
from collections import deque
from physics import e8

roots = e8.ROOTS
idx = {r: i for i, r in enumerate(roots)}

chi = [
    (-1, -1, -2, -3, -2, -1,  0,  0),
    ( 0, -1, -1, -2, -1,  0,  0,  0),
    ( 0,  0,  0, -1,  0,  0,  0,  0),
    (-1, -2, -3, -5, -4, -3, -2, -1),
    (-1, -2, -2, -4, -3, -2, -1,  0),
]
r5 = (-2, -3, -4, -6, -4, -3, -2, -1)
r6a = (-1, -2, -2, -4, -3, -2, -1, -1)
r7a = (0, -1, -1, -2, -1, -1, 0, 0)
r6b = (-1, -1, -2, -3, -2, -1, -1, 0)
canon8 = [idx[r] for r in chi + [r5, r6a, r7a]]

def fmt_v8(r):
    return f"⟨{', '.join(str(x) for x in r)}⟩"

lines = []
for k in range(7):
    orth = [i for i in range(240) if all(e8.inner(roots[i], roots[c]) == 0 for c in canon8[:k])]
    ext = [i for i in range(240) if all(e8.inner(roots[i], roots[c]) == 1 for c in canon8[:k])]
    targets = [canon8[k]] if k < 6 else [canon8[6], idx[r6b]]
    dist = {}
    q = deque()
    for t in targets:
        dist[t] = []
        q.append(t)
    while q:
        u = q.popleft()
        for r in orth:
            ip = e8.inner(roots[u], roots[r])
            if ip == 0:
                continue
            v = idx[tuple(roots[u][d] - ip * roots[r][d] for d in range(8))]
            if v not in dist:
                dist[v] = [r] + dist[u]
                q.append(v)
    assert all(x in dist for x in ext)
    lines.append(f"private def wordsK{k} : List (V8 × List V8) := [")
    for x in ext:
        w_str = "[" + ", ".join(fmt_v8(roots[r]) for r in dist[x]) + "]"
        lines.append(f"  ({fmt_v8(roots[x])}, {w_str}),")
    lines[-1] = lines[-1].rstrip(",")
    lines.append("]")

# Check positive-root spans for each Dynkin base!
bases = {
    'E7': [120, 162, 133, 135, 142, 126, 123],
    'E6': [126, 120, 169, 133, 135, 144],
    'D5': [179, 120, 139, 144, 169],
    'A4': [144, 186, 120, 179],
    'A2xA1': [180, 186, 208],
    'A1': [180],
    'A1_7b': [180],
}
sets = {
    'E7': canon8[:1], 'E6': canon8[:2], 'D5': canon8[:3], 'A4': canon8[:4],
    'A2xA1': canon8[:5], 'A1': canon8[:6], 'A1_7b': canon8[:6] + [idx[r6b]]
}
import numpy as np
for name, B in bases.items():
    S = sets[name]
    orth = [i for i in range(240) if all(e8.inner(roots[i], roots[c]) == 0 for c in S)]
    M = np.array([roots[b] for b in B], dtype=np.float64).T  # 8 x m
    coeffs_list = []
    for r in orth:
        c, *_ = np.linalg.lstsq(M, np.array(roots[r], dtype=np.float64), rcond=None)
        ci = [int(round(x)) for x in c]
        assert sum(ci[j] * np.array(roots[B[j]]) for j in range(len(B))).tolist() == list(roots[r])
        assert all(x >= 0 for x in ci) or all(x <= 0 for x in ci), f"{name} bad signs {ci}"
        coeffs_list.append((r, ci))
    lines.append(f"-- {name}: verified {len(coeffs_list)} orth roots are all-nonneg or all-nonpos int combos")
    lines.append(f"private def coeffs_{name} : List (V8 × List ℤ) := [")
    for r, ci in coeffs_list:
        lines.append(f"  ({fmt_v8(roots[r])}, [{', '.join(str(x) for x in ci)}]),")
    lines[-1] = lines[-1].rstrip(",")
    lines.append("]")

with open("sims/batch28/F_prep/f9_tables.txt", "w") as f:
    f.write("\n".join(lines) + "\n")
print("Wrote sims/batch28/F_prep/f9_tables.txt, lines:", len(lines))
