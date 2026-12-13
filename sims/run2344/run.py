"""Run 2344: second-order correlation on the Dirac exact-exchange field; checks, then the 22 outliers."""
import importlib.util
import json
import sys
import time
from concurrent.futures import ProcessPoolExecutor

from physics.atoms.field import correlation as C
from physics.atoms.field import hartree_fock as X

spec = importlib.util.spec_from_file_location("r2339", "sims/run2339/run.py")
r2339 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r2339)
H = X.HARTREE_EV


def job(args):
    z, which = args
    t = time.time()
    try:
        r = C.second_order(z, X.hund(r2339.configs(z)[which]), l_max=4, relativistic=True)
        return z, which, r["E_field"], r["E"], r["n_occ"], time.time() - t
    except Exception as e:                                          # report and go on
        return z, which, None, repr(e), 0, time.time() - t


if __name__ == "__main__":
    for lm in (2, 4, 6):
        print(f"He E2 l_max {lm}: {C.second_order(2, {'1s': (1, 1)}, l_max=lm)['E2']:.6f}  (second-order limit -0.0374)",
              flush=True)
    he, hep = C.second_order(2, {"1s": (1, 1)}, l_max=6), C.second_order(2, {"1s": (1, 0)})
    print(f"He ionization {(hep['E'] - he['E']) * H:.3f}  field only {(hep['E_field'] - he['E_field']) * H:.3f}  (24.587)",
          flush=True)
    li, lip = C.second_order(3, {"1s": (1, 1), "2s": (1, 0)}, frozen=1e9), C.second_order(3, {"1s": (1, 1)}, frozen=1e9)
    print(f"Li ionization {(lip['E'] - li['E']) * H:.3f}  field only {(lip['E_field'] - li['E_field']) * H:.3f}  (5.392)",
          flush=True)
    ne = C.second_order(10, {"1s": (1, 1), "2s": (1, 1), "2p": (3, 3)}, frozen=1e9)
    print(f"Ne E2 (all electrons, l_max 4, cut 40 Ha): {ne['E2']:.5f}", flush=True)
    jobs = [(z, w) for z in r2339.MOVES for w in (0, 1)]
    out = {}
    with ProcessPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 3) as ex:
        for z, w, ef, e, n, sec in ex.map(job, jobs):
            out.setdefault(z, {})[w] = (ef, e)
            print(z, w, ef, e, n, round(sec, 1), flush=True)
    rows = []
    for z in sorted(out):
        if out[z][0][0] is None or out[z][1][0] is None:
            print(f"Z {z:3d} failed: {out[z]}", flush=True)
            continue
        dfield = (out[z][1][0] - out[z][0][0]) * H
        d = (out[z][1][1] - out[z][0][1]) * H
        moves, measured = d < 0, r2339.MOVES[z][3]
        rows.append({"z": z, "delta_eV": d, "delta_field_eV": dfield, "engine_moves": bool(moves),
                     "measured_moves": measured})
        print(f"Z {z:3d} {r2339.MOVES[z][0]}->{r2339.MOVES[z][1]}  with E2 {d:+.3f}  field {dfield:+.3f}  "
              f"E2 shift {d - dfield:+.3f}  engine {'moves' if moves else 'stays'}  "
              f"measured {'moves' if measured else 'stays'}  {'' if moves == measured else 'MISS'}", flush=True)
    print("right:", sum(r["engine_moves"] == r["measured_moves"] for r in rows), "of", len(rows), flush=True)
    json.dump(rows, open("sims/run2344/results.json", "w"), indent=1)
