"""Run 1034: the body made from the field's rule (run 1033) against the body of paper II (see lab_notes.md).
usage: compare1034.py"""
import itertools, json, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "run1033"))
sys.argv = [sys.argv[0], "none"]
import mass1033 as A8                                           # body A: thing(q, extra, D)
SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]], complex); SZ = np.array([[1, 0], [0, -1]], complex); I2 = np.eye(2)
SIG = (SX, SY, SZ); STEPS = list(itertools.product((1, -1), repeat=3)); OUT = {}


def weyl(p, mirror=False):
    e = lambda s, q: np.cos(q) * I2 - 1j * np.sin(q) * s
    return e(SX, p[0]) @ e(SY, p[1]) @ e(SZ, p[2]) if not mirror else e(SZ, p[2]) @ e(SY, p[1]) @ e(SX, p[0])


def E_B(p, mu, mirror=False):
    """body B: the phase per step from its 4 x 4 step, the branch connected to +mu"""
    w = weyl(p, mirror); Z = np.zeros((2, 2))
    step = np.block([[np.cos(mu) * I2, -np.sin(mu) * I2], [np.sin(mu) * I2, np.cos(mu) * I2]]) @ np.block([[w, Z], [Z, w.conj().T]])
    return float(np.abs(np.angle(np.linalg.eigvals(step))).min())


rng = np.random.default_rng(9)
# B1: the move as a sum over the eight links
P = lambda s, a: (I2 + a * s) / 2
Ae = {e: P(SX, e[0]) @ P(SY, e[1]) @ P(SZ, e[2]) for e in STEPS}
tr = {e: np.trace(Ae[e]) / 2 for e in STEPS}
err_sum = np.abs(sum(Ae.values()) - I2).max()
err_tr = max(abs(tr[e] - (1 + 1j * e[0] * e[1] * e[2]) / 8) for e in STEPS); err_tr2 = max(abs(tr[e] - (1 - 1j * e[0] * e[1] * e[2]) / 8) for e in STEPS)
worst = worst_m = worst_w = 0.0
for _ in range(200):
    p = rng.uniform(-np.pi, np.pi, 3); c = np.cos(p); s = np.sin(p)
    Wp = sum(np.exp(-1j * (p @ np.array(e))) * Ae[e] for e in STEPS)
    worst_w = max(worst_w, np.abs(Wp - weyl(p)).max())
    worst = max(worst, abs(np.trace(weyl(p)).real / 2 - (c.prod() - s.prod())))        # with these spin matrices the sign is minus;
    worst_m = max(worst_m, abs(np.trace(weyl(p, True)).real / 2 - (c.prod() + s.prod())))  # `Dirac3.lean` writes the mirror image, with plus
OUT["B1"] = dict(sum_of_parts=float(err_sum), trace_plus=float(err_tr), trace_minus=float(err_tr2), move=float(worst_w), half_trace=float(worst), mirror=float(worst_m))
print(f"B's move is the sum over the eight links of A_e x (come from -e): largest difference {worst_w:.1e}; the A_e add up to one: {err_sum:.1e}")
print(f"half the trace of A_e is (1 + i e_x e_y e_z) / 8: {err_tr:.1e}   (with the other sign: {err_tr2:.1e})")
print(f"half the trace of the move = ccc - sss: {worst:.1e}; of the mirror image = ccc + sss: {worst_m:.1e}; so their average is ccc, the field's step")

# B2 to B4: the two bodies side by side
print("\nphase per step E; A = the field's walk with an angle, B = paper II's body, B' = its mirror image")
rows = []
for m in (0.0, 0.1, 0.3, 0.75, np.pi / 2):
    for qn in (0.2, 0.5, 1.0):
        for name, d in (("axis", (1, 0, 0)), ("face", (1, 1, 0)), ("body", (1, 1, 1)), ("body, other sense", (-1, -1, -1))):
            q = qn * np.array(d, float) / np.linalg.norm(d)
            EA = abs(A8.thing(q, {"direction": 2 * m}, 2 * m)[0]); EB = E_B(q, m); EBm = E_B(q, m, True)
            c = np.cos(q).prod(); law = float(np.arccos(np.clip(np.cos(m) * c, -1, 1))); cont = float(np.sqrt(m * m + qn * qn))
            rows.append(dict(m=m, q=qn, dir=name, A=float(EA), B=EB, Bmirror=EBm, ccc=law, continuum=cont))
    print(f"mass {m:.4f}")
    for r in rows:
        if r["m"] == m and r["q"] in (0.5, 1.0):
            print(f"   |q| = {r['q']}, {r['dir']:18s}: A {r['A']:.4f}   B {r['B']:.4f}   B' {r['Bmirror']:.4f}   arccos(cos m ccc) {r['ccc']:.4f}   sqrt(m^2 + q^2) {r['continuum']:.4f}")
OUT["rows"] = rows
ax = [r for r in rows if r["dir"] == "axis"]
print(f"\nalong an axis, largest |A - B| over all masses and momenta: {max(abs(r['A'] - r['B']) for r in ax):.1e}")
fc = [r for r in rows if r["dir"] == "face"]
print(f"on a face diagonal, largest |B - arccos(cos m ccc)|: {max(abs(r['B'] - r['ccc']) for r in fc):.1e}")
json.dump(OUT, open(os.path.join(HERE, "res_compare.json"), "w"), indent=1)
