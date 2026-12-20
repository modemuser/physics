"""Run 2342: Dirac's equation (spin-free, exactly decoupled) in the exact-exchange engine; the outliers again."""
import importlib.util
import json
import sys
import time
from concurrent.futures import ProcessPoolExecutor

import numpy as np

from physics.atoms.field import hartree_fock as X

spec = importlib.util.spec_from_file_location("r2339", "sims/run2339/run.py")
r2339 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r2339)
H = X.HARTREE_EV


def job(args):
    z, which = args
    t = time.time()
    try:
        r = X.solve(z, X.hund(r2339.configs(z)[which]), max_iter=600, relativistic=True)
        return z, which, r["E"], r["iterations"], time.time() - t
    except RuntimeError as e:
        return z, which, None, str(e), time.time() - t


def ion(z, cfg, cfg_ion):
    out = []
    for rel in (False, True):
        e0 = X.solve(z, cfg, relativistic=rel)["E"]
        e1 = X.solve(z, cfg_ion, relativistic=rel)["E"]
        out.append((e1 - e0) * H)
    return out


if __name__ == "__main__":
    c = X.light_speed()
    for z in (20, 80):
        b = X.Basis(z, n_basis=46, zeta_max_per_z=30.0, relativistic=True)
        B = b.l(0)
        e = np.linalg.eigvalsh(B["X"].T @ B["h"] @ B["X"])
        g = np.sqrt(1 - (z / c) ** 2)
        print(f"one electron Z {z}: 1s {e[0]:.5f}  Dirac {c * c * (g - 1):.5f}", flush=True)
    core_ag = {"1s": (1, 1), "2s": (1, 1), "2p": (3, 3), "3s": (1, 1), "3p": (3, 3), "3d": (5, 5), "4s": (1, 1),
               "4p": (3, 3), "4d": (5, 5)}
    core_au = dict(core_ag, **{"4f": (7, 7), "5s": (1, 1), "5p": (3, 3), "5d": (5, 5)})
    nr, rel = ion(47, dict(core_ag, **{"5s": (1, 0)}), core_ag)
    print(f"Ag ionization: nonrelativistic {nr:.3f}  Dirac {rel:.3f}  (measured 7.576)", flush=True)
    nr, rel = ion(79, dict(core_au, **{"6s": (1, 0)}), core_au)
    print(f"Au ionization: nonrelativistic {nr:.3f}  Dirac {rel:.3f}  (measured 9.226)", flush=True)
    jobs = [(z, w) for z in r2339.MOVES for w in (0, 1)]
    out = {}
    with ProcessPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 3) as ex:
        for z, w, e, it, sec in ex.map(job, jobs):
            out.setdefault(z, {})[w] = (e, it)
            print(z, w, e, it, round(sec, 1), flush=True)
    nonrel = {row["z"]: row["delta_eV"] for row in json.load(open("sims/run2340/results.json"))}
    rows = []
    for z in sorted(out):
        if out[z][0][0] is None or out[z][1][0] is None:
            print(f"Z {z:3d} did not settle", flush=True)
            continue
        d = (out[z][1][0] - out[z][0][0]) * H
        moves, measured = d < 0, r2339.MOVES[z][3]
        rows.append({"z": z, "delta_eV": d, "delta_nonrel_eV": nonrel[z], "engine_moves": bool(moves),
                     "measured_moves": measured})
        print(f"Z {z:3d} {r2339.MOVES[z][0]}->{r2339.MOVES[z][1]}  Dirac {d:+.3f}  nonrel {nonrel[z]:+.3f}  "
              f"shift {d - nonrel[z]:+.3f}  engine {'moves' if moves else 'stays'}  "
              f"measured {'moves' if measured else 'stays'}  {'' if moves == measured else 'MISS'}", flush=True)
    print("right:", sum(r["engine_moves"] == r["measured_moves"] for r in rows), "of", len(rows), flush=True)
    json.dump(rows, open("sims/run2342/results.json", "w"), indent=1)
