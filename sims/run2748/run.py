"""Run 2748: the hot white dwarfs, logged as they go (PHYSICS_LOG=1 prints hot_star's iterations)."""
import sys
import time

from physics.data import bedard2020
from physics.nuclei import white_dwarf as WD

t0 = time.time()
jobs = [(1.018, 25369.0, "H"), (1.007, 25369.0, "H"), (1.029, 25369.0, "H")]
if len(sys.argv) > 1:
    jobs = [(float(a.split(",")[0]), float(a.split(",")[1]), a.split(",")[2]) for a in sys.argv[1:]]
for M, T, atm in jobs:
    s = WD.hot_star(M, T, atm)
    line = f"{M} {T:.0f} {atm}: R {s['R_sun']:.6f} R_sun ({s['R']:.5e} m), T_c {s['T_c']:.4g} K, L {s['L']:.4g} W"
    try:
        b = [round(x, 2) for x in bedard2020.masses("thick")]
        if atm == "H" and round(M, 2) in b:
            line += f"; Bedard R {bedard2020.at_teff(round(M, 2), 'thick', T, 'R'):.5e} m, T_c {bedard2020.at_teff(round(M, 2), 'thick', T, 'Tc'):.4g}"
    except ValueError:
        pass
    print(line, f"[{time.time() - t0:.0f} s]", flush=True)
