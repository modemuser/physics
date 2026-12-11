"""Run 1103: slopes of a body's energy in the direction, with and without the parity sign (see lab_notes.md)."""
import math, json
import numpy as np
S0 = np.eye(2, dtype=complex); SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]], complex); SZ = np.array([[1, 0], [0, -1]], complex)
SIG = (SX, SY, SZ); I4 = np.eye(4, dtype=complex); Z2 = np.zeros((2, 2)); MU, TH = 0.3, 0.25
rot = lambda G, a: math.cos(a) * I4 - 1j * math.sin(a) * G
part = lambda p, a: math.cos(p) * S0 - 1j * math.sin(p) * SIG[a]
def pair(p, b, even):
    w = part(p[0], 0) @ part(p[1], 1) @ part(p[2], 2); mv = np.block([[w, Z2], [Z2, w.conj().T]]); mh = rot(np.kron(SY, S0), MU / 2); be = np.linalg.norm(b)
    def W(s):
        B = rot(np.kron(SY, sum(b[i] * SIG[i] for i in range(3)) / be), (1 if even else s) * be / 2) if be > 0 else I4
        return mh @ B @ rot(np.kron(SX, S0), s * TH) @ B @ mh @ mv
    return W(-1) @ W(+1)
def up(p, b, even):
    ev, V = np.linalg.eig(pair(p, b, even)); E = -np.angle(ev) / 2; o = np.argsort(E)[2:]; return E[o], V[:, o]
Er = math.asin(math.cos(TH) * math.sin(MU)); g = math.cos(TH) * math.cos(MU) / math.cos(Er); h = 1e-4; OUT = {}
print("rest energy %.5f; slope of the rest energy in the mass %.5f" % (Er, g))
for name, p in (("at rest", np.zeros(3)), ("moving along z, p = 0.3", np.array([0, 0, 0.3])), ("moving along x, p = 0.3", np.array([0.3, 0, 0])), ("moving askew", np.array([0.2, -0.1, 0.25]))):
    for even in (False, True):
        row = []
        for i in range(3):
            d = np.zeros(3); d[i] = h; Ep, Vp = up(p, d, even); Em, _ = up(p, -d, even); sl = (Ep - Em) / (2 * h)       # the two upper states, sorted
            # at +h the lower of the two is the state pushed down: its spin along axis i
            S = np.kron(S0, SIG[i]); sp = [float(np.real(np.vdot(Vp[:, j], S @ Vp[:, j]) / np.vdot(Vp[:, j], Vp[:, j]))) for j in range(2)]
            split = (Ep[1] - Ep[0]) / (2 * h); row.append((split, sp))
        print("%-26s %-28s half the split per unit of direction along x, y, z: %s; spin along that axis of the two states: %s" % (name, "even direction (no sign)" if even else "adopted direction (sign s)", np.round([r[0] for r in row], 5), [tuple(np.round(r[1], 2)) for r in row]))
        OUT["%s_%s" % (name, even)] = [[float(r[0]) for r in row], [r[1] for r in row]]
# mean of the two states: any part alike for both?
for name, p in (("at rest", np.zeros(3)), ("moving askew", np.array([0.2, -0.1, 0.25]))):
    m = []
    for i in range(3):
        d = np.zeros(3); d[i] = h; m.append((up(p, d, True)[0].mean() - up(p, -d, True)[0].mean()) / (2 * h))
    print("%-26s even direction: slope of the MEAN of the two states: %s" % (name, np.array2string(np.array(m), precision=2)))
json.dump(OUT, open("res.json", "w"), indent=1)
