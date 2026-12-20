"""Run 2338: the outlier pattern, and the engine on H, He, Li."""
from physics.atoms.field import self_consistent as F
from physics.atoms import valence as V

for o in V.outliers():
    print(o["z"], o["level"], round(o["z_c"], 2), "early" if o["early"] else "late", o["moved"])
H = F.HARTREE_EV
E = lambda z, c: F.solve(z, c)["E"]
h = E(1, {"1s": (1, 0)}); he = E(2, {"1s": (1, 1)}); hep = E(2, {"1s": (1, 0)})
trip = E(2, {"1s": (1, 0), "2s": (1, 0)}); mixed = E(2, {"1s": (1, 0), "2s": (0, 1)}); sing = 2 * mixed - trip
li = E(3, {"1s": (1, 1), "2s": (1, 0)}); lip = E(3, {"1s": (1, 1)}); li2p = E(3, {"1s": (1, 1), "2p": (1, 0)})
print(f"H {h:.5f} Ha; He {he:.5f} Ha; He IE {(hep - he) * H:.3f} eV (24.587)")
print(f"He 1s2s 3S {(trip - he) * H:.3f} (19.820), 1S {(sing - he) * H:.3f} (20.616), split {(sing - trip) * H:.3f} (0.796)")
print(f"Li IE {(lip - li) * H:.3f} (5.392), 2s-2p {(li2p - li) * H:.3f} (1.848)")
