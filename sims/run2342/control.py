"""Control: the same 46-function basis without relativity, so the shift is relativity's alone."""
import importlib.util
import sys
from concurrent.futures import ProcessPoolExecutor
from physics.atoms.field import hartree_fock as X
spec = importlib.util.spec_from_file_location("r2339", "sims/run2339/run.py")
r2339 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(r2339)


def job(a):
    z, w = a
    b = X.Basis(z, n_basis=46, zeta_max_per_z=30.0, relativistic=False)
    return z, w, X.solve(z, X.hund(r2339.configs(z)[w]), max_iter=600, basis=b)["E"]


if __name__ == "__main__":
    zs = [int(x) for x in sys.argv[1:]]
    out = {}
    with ProcessPoolExecutor(3) as ex:
        for z, w, e in ex.map(job, [(z, w) for z in zs for w in (0, 1)]):
            out.setdefault(z, {})[w] = e
    for z in zs:
        print(f"Z {z} {r2339.configs(z)}  nonrel, big basis: {(out[z][1] - out[z][0]) * X.HARTREE_EV:+.3f}", flush=True)
