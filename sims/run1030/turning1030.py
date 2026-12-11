"""Run 1030: what could a site do differently? (see lab_notes.md). usage: turning1030.py uneven | turning"""
import itertools, json, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
what = sys.argv[1]; OUT = {}
STEPS = list(itertools.product((1, -1), repeat=3)); E = np.array(STEPS, float)


def shift(f, e):
    """g(x) = f(x + e)"""
    return np.roll(f, (-e[0], -e[1], -e[2]), axis=(0, 1, 2))


if what == "uneven":
    n = 16; rng = np.random.default_rng(4); T = 14
    b0 = {e: rng.standard_normal((n, n, n)) * 0.0 for e in STEPS}              # start from an empty walk

    def run(writes):
        """writes: {step: {e: array added to the movers that leave along e}}; returns the readings at every step"""
        b = {e: a.copy() for e, a in b0.items()}; reads = []
        for t in range(T):
            read = sum(b.values()) / 8; reads.append(read)
            out = {e: 2 * read - b[e] for e in STEPS}
            for e, w in writes.get(t, {}).items():
                out[e] = out[e] + w
            b = {e: shift(out[tuple(-c for c in e)], e) for e in STEPS}        # what x + e sent back towards x arrives at x
        return np.array(reads)

    j = np.array([0.7, -0.3, 0.5]); site = (5, 6, 7)
    def delta(p, a=1.0):
        f = np.zeros((n, n, n)); f[tuple(c % n for c in p)] = a; return f
    uneven = run({3: {e: delta(site, float(j @ np.array(e))) for e in STEPS}})
    # one step later each neighbour site + e reads an eighth of what arrived on its link: (j.e) / 8
    first = uneven[4]; want = sum(delta(tuple(np.array(site) + np.array(e)), float(j @ np.array(e)) / 8) for e in STEPS)
    # and from then on the reading obeys the rule in time
    avg = lambda f: sum(shift(f, e) for e in STEPS) / 8
    rule = max(float(np.abs(uneven[t + 1] + uneven[t - 1] - 2 * avg(uneven[t])).max()) for t in range(5, T - 1))
    OUT = dict(first_step=float(np.abs(first - want).max()), rule_after=rule, size=float(np.abs(first).max()), sum_of_readings=float(uneven[-1].sum()))
    print(f"one uneven write (by direction) at one site: the reading one step later differs from (j.e) / 8 at the neighbours site + e by {OUT['first_step']:.1e} "
          f"(size {OUT['size']:.3f}); after that the reading obeys the rule in time to {rule:.1e}; the sum of all readings stays {OUT['sum_of_readings']:.1e}")

elif what == "turning":
    pats = {"all equal": [np.ones(8)], "direction": [E[:, i] for i in range(3)], "two directions": [E[:, 0] * E[:, 1], E[:, 0] * E[:, 2], E[:, 1] * E[:, 2]],
            "three": [E[:, 0] * E[:, 1] * E[:, 2]]}
    P = {k: sum(np.outer(v, v) / 8 for v in vs) for k, vs in pats.items()}
    R = np.zeros((8, 8))
    for i, e in enumerate(STEPS):
        R[i, STEPS.index(tuple(-c for c in e))] = 1
    dirs = {"axis": (1, 0, 0), "face": (1, 1, 0), "body": (1, 1, 1), "odd": (0.36, 0.48, 0.8)}; h = 0.02
    for lam in itertools.product((1, -1), repeat=4):
        if lam[0] != 1:
            continue                                           # an overall sign only swaps "stays" and "changes sign every step"
        Sm = sum(l * P[k] for l, k in zip(lam, P)); res = {}
        for name, d in dirs.items():
            q = h * np.array(d, float) / np.linalg.norm(d)
            ph = np.angle(np.linalg.eigvals(np.diag(np.exp(1j * E @ q)) @ R @ Sm))
            res[name] = sorted(round(float(min(abs(p), np.pi - abs(p)) / h), 3) for p in ph)
        travel = sum(1 for s in res["odd"] if s > 1e-3); same = all(np.allclose(res["axis"], r, atol=2e-3) for r in res.values())
        OUT[str(lam)] = dict(travelling=travel, alike=bool(same), speeds=res)
        print(f"rule (all equal, direction, two directions, three) = {lam}: modes that travel {travel}; alike in all directions: {same}; speeds along an axis {res['axis']}, in an odd direction {res['odd']}")
json.dump(OUT, open(os.path.join(HERE, f"res_{what}.json"), "w"), indent=1)
