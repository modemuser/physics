"""Run 2340: benchmarks, He and Li, and the 22 outliers with exact exchange (atoms.field.hartree_fock)."""
import importlib.util
import json
import sys
import time
from concurrent.futures import ProcessPoolExecutor

from physics.atoms.field import hartree_fock as X

spec = importlib.util.spec_from_file_location("r2339", "sims/run2339/run.py")
r2339 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r2339)
H = X.HARTREE_EV


def job(args):
    z, which = args
    t = time.time()
    try:
        r = X.solve(z, X.hund(r2339.configs(z)[which]), max_iter=600)
        return z, which, r["E"], r["iterations"], time.time() - t
    except RuntimeError as e:
        return z, which, None, str(e), time.time() - t


if __name__ == "__main__":
    E = lambda z, c: X.solve(z, c)["E"]
    for z, c, ref in ((1, {"1s": (1, 0)}, -0.5), (2, {"1s": (1, 1)}, -2.8616800),
                      (4, {"1s": (1, 1), "2s": (1, 1)}, -14.5730232),
                      (10, {"1s": (1, 1), "2s": (1, 1), "2p": (3, 3)}, -128.5470981),
                      (18, {"1s": (1, 1), "2s": (1, 1), "2p": (3, 3), "3s": (1, 1), "3p": (3, 3)}, -526.817513)):
        e = E(z, c)
        print(f"benchmark Z {z}: {e:.7f}  HF limit {ref}  {e - ref:+.1e}", flush=True)
    he, hep = E(2, {"1s": (1, 1)}), E(2, {"1s": (1, 0)})
    trip, mixed = E(2, {"1s": (1, 0), "2s": (1, 0)}), E(2, {"1s": (1, 0), "2s": (0, 1)})
    sing = 2 * mixed - trip
    li, lip, li2p = E(3, {"1s": (1, 1), "2s": (1, 0)}), E(3, {"1s": (1, 1)}), E(3, {"1s": (1, 1), "2p": (1, 0)})
    print(f"He IE {(hep - he) * H:.3f} (24.587); 3S {(trip - he) * H:.3f} (19.820); 1S {(sing - he) * H:.3f} (20.616); "
          f"split {(sing - trip) * H:.3f} (0.796)", flush=True)
    print(f"Li IE {(lip - li) * H:.3f} (5.392); 2s-2p {(li2p - li) * H:.3f} (1.848)", flush=True)
    jobs = [(z, w) for z in r2339.MOVES for w in (0, 1)]
    out = {}
    with ProcessPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 3) as ex:
        for z, w, e, it, sec in ex.map(job, jobs):
            out.setdefault(z, {})[w] = (e, it)
            print(z, w, e, it, round(sec, 1), flush=True)
    lda = {row["z"]: row["delta_eV"] for row in json.load(open("sims/run2339/results.json"))}
    rows = []
    for z in sorted(out):
        if out[z][0][0] is None or out[z][1][0] is None:
            print(f"Z {z:3d} did not settle", flush=True)
            continue
        d = (out[z][1][0] - out[z][0][0]) * H
        moves, measured = d < 0, r2339.MOVES[z][3]
        rows.append({"z": z, "delta_eV": d, "delta_local_eV": lda[z], "engine_moves": bool(moves),
                     "measured_moves": measured})
        print(f"Z {z:3d} {r2339.MOVES[z][0]}->{r2339.MOVES[z][1]}  exact {d:+.3f}  local {lda[z]:+.3f}  "
              f"engine {'moves' if moves else 'stays'}  measured {'moves' if measured else 'stays'}  "
              f"{'' if moves == measured else 'MISS'}", flush=True)
    print("right:", sum(r["engine_moves"] == r["measured_moves"] for r in rows), "of", len(rows), flush=True)
    json.dump(rows, open("sims/run2340/results.json", "w"), indent=1)
