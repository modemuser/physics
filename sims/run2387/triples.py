"""run2387: the shortfall of the many-body day split against its pairs at their own best (seesaws, one-off)."""
from math import comb
from physics.nuclei import spin_isospin
best = {0: 54.0, 1: 42.0, 2: 30.0}        # one pair alone at slot relation b (run 2384)
for A, Z in ((2, 1), (3, 1), (4, 2)):
    split, rel = spin_isospin.ground_pull(A, Z)
    many = split * comb(A, 2); pairs = sum(best[b] for b in rel); short = pairs - many
    print(f"A = {A}: relations {rel}; many-body {many:.4f} w, pairs at their best {pairs:.1f} w, shortfall {short:.4f} w"
          f" = {short / comb(A, 2):.4f} per pair" + (f" = {short / comb(A, 3):.4f} per triple" if A > 2 else ""), flush=True)
