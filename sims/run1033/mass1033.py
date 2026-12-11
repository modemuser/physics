"""Run 1033: an angle in the turning rule on the eight links (see lab_notes.md). usage: mass1033.py law | which"""
import itertools, json, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
what = sys.argv[1]; OUT = {}
STEPS = list(itertools.product((1, -1), repeat=3)); E = np.array(STEPS, float)
pats = {"all equal": [np.ones(8)], "direction": [E[:, i] for i in range(3)], "two directions": [E[:, 0] * E[:, 1], E[:, 0] * E[:, 2], E[:, 1] * E[:, 2]],
        "three": [E[:, 0] * E[:, 1] * E[:, 2]]}
P = {k: sum(np.outer(v, v) / 8 for v in vs) for k, vs in pats.items()}
R = np.zeros((8, 8))
for i, e in enumerate(STEPS):
    R[i, STEPS.index(tuple(-c for c in e))] = 1
FIELD = {"all equal": 1, "direction": -1, "two directions": -1, "three": -1}      # the field's rule: the mean passes, the rest bounces


def phases(q, extra):
    """the eight phases per step; `extra` gives extra angles to patterns, on top of the field's rule"""
    S = sum(FIELD[k] * np.exp(1j * extra.get(k, 0.0)) * P[k] for k in P)
    return np.angle(np.linalg.eigvals(np.diag(np.exp(1j * E @ q)) @ R @ S))


def modes(q, extra):
    S = sum(FIELD[k] * np.exp(1j * extra.get(k, 0.0)) * P[k] for k in P)
    w, v = np.linalg.eig(np.diag(np.exp(1j * E @ q)) @ R @ S)
    return np.angle(w), v


def thing(q, extra, D):
    """follow the two modes of the field's pair: the one most like the pattern all equal and the one most like the
    pattern by direction along q. Returns E (half their distance in phase), their centre, the law's E, and the rest."""
    ph, v = modes(q, extra)
    a = np.ones(8) / np.sqrt(8); bq = (E @ q); bq = bq / np.linalg.norm(bq)
    i = int(np.argmax(np.abs(a @ v) / np.linalg.norm(v, axis=0)))
    ov = np.abs(bq @ v) / np.linalg.norm(v, axis=0); ov[i] = -1; j = int(np.argmax(ov))
    c = np.cos(q[0]) * np.cos(q[1]) * np.cos(q[2]); want = np.arccos(np.clip(np.cos(D / 2) * c, -1, 1))
    half = np.angle(np.exp(1j * (ph[j] - ph[i]))) / 2
    centre = np.angle(np.exp(1j * (ph[i] + half)))
    return half, centre, want, np.delete(ph, [i, j])


rng = np.random.default_rng(5)
if what == "law":
    for D in (0.0, 0.2, 0.6, 1.5, 3.0, np.pi):
        extra = {"direction": D}; lw = []; rows = []
        for _ in range(300):
            q = rng.standard_normal(3); q *= rng.uniform(0.01, 0.1) / np.linalg.norm(q)
            Eq, cen, _, _ = thing(q, extra, D); lw.append(abs(Eq ** 2 - ((D / 2) ** 2 + q @ q)) / ((D / 2) ** 2 + q @ q))
        for qn in (0.2, 0.5, 1.0):
            for name, d in (("axis", (1, 0, 0)), ("face", (1, 1, 0)), ("body", (1, 1, 1))):
                q = qn * np.array(d, float) / np.linalg.norm(d)
                Eq, cen, want, _ = thing(q, extra, D); rows.append((qn, name, float(Eq), float(want), float(cen)))
        OUT[f"D{D:.3f}"] = dict(long_wave=float(max(lw)), rows=rows)
        print(f"angle {D:.4f} (mass {D / 2:.4f}): long waves (|q| <= 0.1), largest error of E^2 = m^2 + q^2: {max(lw):.1e}", flush=True)
        for qn in (0.2, 0.5, 1.0):
            print("      |q| = %.1f: " % qn + "; ".join(f"{n}: E {e:.4f}, law {w:.4f}, centre {c:.4f}" for (qq, n, e, w, c) in rows if qq == qn))

elif what == "which":
    D = 0.6; q = np.array([0.03, 0.04, 0.02])
    for name, extra in (("on the pattern by direction", {"direction": D}), ("on the pattern all equal, the other way", {"all equal": -D}),
                        ("on both odd patterns", {"direction": D, "three": D}), ("on the three patterns that bounce", {"direction": D, "two directions": D, "three": D})):
        ph = np.sort(phases(q, extra)); OUT[name] = ph.tolist()
        print(f"the angle {D} {name}: the eight phases at |q| = {np.linalg.norm(q):.4f}: {np.round(ph, 4)}")
    print(f"two levels {D} apart joined by q: {D / 2:.1f} +- {np.sqrt((D / 2) ** 2 + q @ q):.4f}")
json.dump(OUT, open(os.path.join(HERE, f"res_{what}.json"), "w"), indent=1)
