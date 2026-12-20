"""Run 2746: compute and keep (atoms.levels.kept) every atom's levels H to Kr, six atoms at a time, so the tests read them.

    PYTHONPATH=src/python python sims/run2746/warm.py [z ...]
"""
import multiprocessing as mp
import sys
import time


def one(z: int) -> str:
    from physics.atoms import levels
    t = time.time()
    out = [f"Z={z}"]
    for name, f in (("ground", lambda: levels.ground_level(z, 0)), ("ion", lambda: levels.ground_level(z, 1) if z > 1 else None),
                    ("intervals", lambda: levels.ground_intervals(z)), ("excited", lambda: dict(levels.first_excited_by_multiplicity(z))),
                    ("lowest", lambda: levels.lowest_level(z)), ("ion lowest", lambda: levels.lowest_level(z, 1) if z > 1 else None), ("ionization", lambda: levels.first_ionization(z))):
        try:
            out.append(f"{name}={f()}")
        except Exception as e:  # noqa: BLE001
            out.append(f"{name}=ERR {type(e).__name__}: {str(e)[:80]}")
    out.append(f"{time.time() - t:.0f}s")
    return " | ".join(out)


if __name__ == "__main__":
    zs = [int(a) for a in sys.argv[1:]] or list(range(36, 0, -1))
    with mp.Pool(6) as pool:
        for line in pool.imap_unordered(one, zs):
            print(line, flush=True)
