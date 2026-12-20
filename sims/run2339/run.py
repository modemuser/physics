"""Run 2339: each outlier and its neighbours in both configurations, atoms.field.self_consistent (local exchange)."""
import json
import sys
import time
from concurrent.futures import ProcessPoolExecutor

from physics.atoms.field import self_consistent as F
from physics.atoms import valence as V

MOVES = {  # z: (from, to, electrons moved, measured moved?)
    23: ("4s", "3d", 1, False), 24: ("4s", "3d", 1, True), 25: ("4s", "3d", 1, False), 28: ("4s", "3d", 1, False),
    29: ("4s", "3d", 1, True), 41: ("5s", "4d", 1, True), 42: ("5s", "4d", 1, True), 43: ("5s", "4d", 1, False),
    46: ("5s", "4d", 2, True), 47: ("5s", "4d", 1, True), 74: ("6s", "5d", 1, False), 78: ("6s", "5d", 1, True),
    79: ("6s", "5d", 1, True), 57: ("4f", "5d", 1, True), 58: ("4f", "5d", 1, True), 63: ("4f", "5d", 1, False),
    64: ("4f", "5d", 1, True), 65: ("4f", "5d", 1, False), 90: ("5f", "6d", 2, True), 92: ("5f", "6d", 1, True),
    96: ("5f", "6d", 1, True), 97: ("5f", "6d", 1, False)}


def configs(z):
    built = V.built_configuration(z)
    src, dst, k, _ = MOVES[z]
    moved = dict(built)
    moved[src] -= k
    moved[dst] = moved.get(dst, 0) + k
    return {o: v for o, v in built.items() if v}, {o: v for o, v in moved.items() if v}


def job(args):
    z, which = args
    cfg = configs(z)[which]
    t = time.time()
    r = F.solve(z, F.hund(cfg), max_iter=800)
    return z, which, r["E"], r["iterations"], time.time() - t


if __name__ == "__main__":
    jobs = [(z, w) for z in MOVES for w in (0, 1)]
    out = {}
    with ProcessPoolExecutor(int(sys.argv[1]) if len(sys.argv) > 1 else 3) as ex:
        for z, w, e, it, sec in ex.map(job, jobs):
            out.setdefault(z, {})[w] = (e, it)
            print(z, w, round(e, 6), it, round(sec, 1), flush=True)
    rows = []
    for z in sorted(out):
        d = (out[z][1][0] - out[z][0][0]) * F.HARTREE_EV
        engine_moves, measured = d < 0, MOVES[z][3]
        rows.append({"z": z, "delta_eV": d, "engine_moves": bool(engine_moves), "measured_moves": measured,
                     "iterations": [out[z][0][1], out[z][1][1]]})
        print(f"Z {z:3d} {MOVES[z][0]}->{MOVES[z][1]} x{MOVES[z][2]}  Delta {d:+.3f} eV  engine "
              f"{'moves' if engine_moves else 'stays'}  measured {'moves' if measured else 'stays'}  "
              f"{'' if engine_moves == measured else 'MISS'}", flush=True)
    print("right:", sum(r["engine_moves"] == r["measured_moves"] for r in rows), "of", len(rows))
    json.dump(rows, open("sims/run2339/results.json", "w"), indent=1)
