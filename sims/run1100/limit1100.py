"""Run 1100: smooth limit of a winding direction and the kind of rest energy (see lab_notes.md)."""
import math, json
import numpy as np
S0 = np.eye(2, dtype=complex); SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]], complex); SZ = np.array([[1, 0], [0, -1]], complex)
SIG = (SX, SY, SZ); I4 = np.eye(4, dtype=complex); Z2 = np.zeros((2, 2))
rot = lambda G, a: math.cos(a) * I4 - 1j * math.sin(a) * G
part = lambda p, a: math.cos(p) * S0 - 1j * math.sin(p) * SIG[a]
def spectrum(p, N, beta, th, mu=0.0, sense=1, vecs=False):
    w = part(p[0], 0) @ part(p[1], 1) @ part(p[2], 2); mv = np.block([[w, Z2], [Z2, w.conj().T]]); mh = rot(np.kron(SY, S0), mu / 2); U = I4
    for t in range(N):
        s = 1 if t % 2 == 0 else -1; a = sense * 2 * math.pi * (t + 0.5) / N; B = rot(np.kron(SY, math.cos(a) * SX + math.sin(a) * SY), s * beta / 2)
        U = mh @ B @ rot(np.kron(SX, S0), s * th) @ B @ mh @ mv @ U
    ev, V = np.linalg.eig(U); E = -np.angle(ev) / N; o = np.argsort(E)
    return (E[o], V[:, o]) if vecs else E[o]
OUT = {}
print("L1. smooth limit at rest")
worst = 0.0
for th in (0.0, 0.25, 0.6):
    for beta in (0.1, 0.3, 0.7, 1.2):
        row = []
        for N in (100, 200, 400):
            E = spectrum(np.zeros(3), N, beta, th); f = 2 * math.pi / N * math.cos(th) ** 2 * (1 - math.cos(beta)) / 2; row.append(E[3] / f - 1)
        worst = max(worst, abs(row[-1])); print("   dwell %.2f size %.1f: energy over the formula, less one, at N = 100, 200, 400: %+.1e %+.1e %+.1e" % (th, beta, *row))
OUT["L1"] = worst
N, beta, th = 400, 0.5, 0.25; m = 2 * math.pi / N * math.cos(th) ** 2 * (1 - math.cos(beta)) / 2; c = math.cos(th); cp = math.cos(th) * math.sqrt(1 - math.sin(beta) ** 2 / 2)
print("L2. N %d, size %.1f, dwell %.2f: m = %.3e" % (N, beta, th, m))
for x in (0.5, 1.0, 2.0, 4.0):
    p = x * m / c; Ez = spectrum(np.array([0, 0, p]), N, beta, th); Ex = spectrum(np.array([p, 0, 0]), N, beta, th)
    turnz = np.sort([c * p + m, c * p - m, -c * p + m, -c * p - m]); massz = np.sort([math.hypot(c * p, m)] * 2 + [-math.hypot(c * p, m)] * 2); px = x * m / c; tx = np.sort([math.hypot(cp * px, m)] * 2 + [-math.hypot(cp * px, m)] * 2)
    print("   c p = %.1f m. along z: energies/m %s; turning says %s (off %.1e), a mass says %s (off %.1e)" % (x, np.round(Ez / m, 4), np.round(turnz / m, 4), np.abs(Ez - turnz).max() / m, np.round(massz / m, 3), np.abs(Ez - massz).max() / m))
    print("                 across z: energies/m %s; pairs sqrt(c'^2 p^2 + m^2) say %s (off %.1e)" % (np.round(Ex / m, 4), np.round(tx / m, 4), np.abs(Ex - tx).max() / m))
    OUT["L2_%s" % x] = [(Ez / m).tolist(), (Ex / m).tolist()]
print("L3. with the mass flip on")
for mu in (0.005, 0.01, 0.02):
    E = spectrum(np.zeros(3), N, beta, th, mu=mu); Em = math.asin(math.cos(th) * math.sin(mu)); guess = np.sort([Em + m, Em - m, -Em + m, -Em - m]); quad = math.hypot(Em, m)
    print("   mass flip %.3f (rest energy alone %.4e, m %.3e): energies %s; sum rule %s (off %.1e); root of squares would be +-%.4e" % (mu, Em, m, np.array2string(E, precision=5), np.array2string(guess, precision=5), np.abs(E - guess).max(), quad))
    OUT["L3_%s" % mu] = E.tolist()
print("L4. sense reversed")
E1, V1 = spectrum(np.array([0, 0, 2 * m / c]), N, beta, th, vecs=True); E2, V2 = spectrum(np.array([0, 0, 2 * m / c]), N, beta, th, sense=-1, vecs=True)
Sz = np.kron(S0, SZ); sp = lambda V: np.round([np.real(np.vdot(V[:, i], Sz @ V[:, i]) / np.vdot(V[:, i], V[:, i])) for i in range(4)], 3)
print("   energies/m %s, spin along z of each state %s" % (np.round(E1 / m, 4), sp(V1))); print("   reversed:  %s, spin along z %s" % (np.round(E2 / m, 4), sp(V2)))
json.dump(OUT, open("res.json", "w"), indent=1)
