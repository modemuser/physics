"""Run 2337: the spin rule against the modes, and the whole table against NIST."""
from physics.matter import valence as V

for n in (1, 3, 5):
    print(n, [str(V.hund_spin_squared(n, k)) for k in range(2 * n + 1)],
          all(V.hund_spin_squared(n, k) == V.level_spin_squared(n, k) for k in range(2 * n + 1)))
for z in range(1, 104):
    try:
        nist = V.nist_multiplicity(z)
    except ValueError as e:
        print(z, "not comparable:", e)
        continue
    m = V.multiplicity(z)
    print(z, V.occupation(z)[-1], "rule", m, "NIST", nist, "" if m == nist else "MISS")
