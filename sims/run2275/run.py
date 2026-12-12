"""Run 2275: every triangle through a chronon; light as two triangles glued along chi_i and -chi_j."""
from collections import Counter
from physics import screen, tick
from physics.e8 import ROOTS, inner, neg
from physics.labels import tick_frame_label as TL

R = set(ROOTS)
H = screen.five_chi()
add = lambda a, b: tuple(x + y for x, y in zip(a, b))
def name(r):
    L = TL(r)
    return f"{L.kind}({L.charge})"
def place(r):
    return str(TL(r).generation)

for sign, label in ((1, "chi"), (-1, "-chi")):
    c = H[0] if sign == 1 else neg(H[0])
    tri = Counter()
    for a in ROOTS:
        b = neg(add(a, c))
        if b in R and a < b:
            tri[tuple(sorted((name(a), name(b))))] += 1
    print(f"triangles a + b + {label} = 0 (chi_0): {sum(tri.values())}")
    for k, v in tri.most_common(): print("    ", v, k)

print("\nglued: a left electron takes in chi_i, gives out chi_j: a -> a + chi_i -> a + chi_i - chi_j")
eL = [r for r in ROOTS if TL(r).kind == "L" and TL(r).charge == -1]
out = Counter(); ticks = Counter()
for a in eL:
    for i in range(5):
        m = add(a, H[i])
        if m not in R: continue
        for j in range(5):
            f = add(m, neg(H[j]))
            if f in R:
                out[(i == j, name(f), place(a) == place(f))] += 1
for k, v in sorted(out.items()): print("   same chi:", k[0], " ends as", k[1], " same place:", k[2], " cases", v)

print("\nwhat the light pair is: chi_i - chi_j projected to space-time (Pi_5):",
      {screen.pi5(add(H[0], neg(H[j]))) for j in range(1, 5)}, " chi_i alone:", screen.pi5(H[0]))
print("left electron's place labels:", Counter(place(a) for a in eL))

print("\nevery kind: take in chi_i, give out chi_j (i != j), through a root in between")
res = Counter()
for a in ROOTS:
    for i in range(5):
        m = add(a, H[i])
        if m not in R: continue
        for j in range(5):
            if i == j: continue
            f = add(m, neg(H[j]))
            if f in R:
                res[(name(a), name(m), name(f))] += 1
for k, v in sorted(res.items()): print("   ", k[0], "->", k[1], "->", k[2], ":", v)
print("kinds that never take part:", sorted({name(a) for a in ROOTS} - {k[0] for k in res}))
