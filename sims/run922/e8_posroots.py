"""Write the 120 positive roots of E8 (Bourbaki order = Mathlib's CartanMatrix.E 8) as the
Lean literal used for `P8` in Physics/Storey922.lean. Lean checks the list itself (`P8_sub`, `cert8`)."""
edges = [(1, 3), (3, 4), (2, 4), (4, 5), (5, 6), (6, 7), (7, 8)]
A = [[2 if i == j else 0 for j in range(8)] for i in range(8)]
for a, b in edges:
    A[a - 1][b - 1] = A[b - 1][a - 1] = -1
simple = [tuple(int(j == i) for j in range(8)) for i in range(8)]
roots, frontier = set(simple), list(simple)
while frontier:
    new = []
    for v in frontier:
        for i in range(8):
            d = sum(A[i][j] * v[j] for j in range(8))
            w = tuple(v[j] - (d if j == i else 0) for j in range(8))
            if all(x >= 0 for x in w) and any(w) and w not in roots:
                roots.add(w)
                new.append(w)
    frontier = new
R = sorted(roots, key=lambda v: (sum(v), v))
assert len(R) == 120 and max(R, key=sum) == (2, 3, 4, 6, 5, 4, 3, 2)
rows = [", ".join("[" + ", ".join(map(str, v)) + "]" for v in R[i:i + 6]) for i in range(0, 120, 6)]
print("[\n" + ",\n".join("  " + r for r in rows) + "]")
