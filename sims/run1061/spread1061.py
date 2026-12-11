"""Run 1061: the remainder per beat for a standing wave and for packets of different mass (see lab_notes.md)."""
import os, sys, json, math
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "run1023"))
sys.argv = [sys.argv[0]]
import adopted1023 as A
n = 4096; RES = {}
neg = lambda x: float(-x[x < 0].sum() / x.sum())

def step1s(R, L, V, sg, m):
    u = V / 2; mu = m * (1 + u) ** 2; c = np.minimum(A.cl(V), 1.0); sn = np.sqrt(1 - c * c)
    o1 = 2 * np.real(np.conj(R) * L); R, L = A.flip_x(R, L, mu / 2)
    od = 2 * np.imag(np.conj(R) * L); R, L = A.flip_y(R, L, sg * np.arccos(c))
    o2 = 2 * np.real(np.conj(R) * L); R, L = A.flip_x(R, L, mu / 2)
    return np.roll(R, 1), np.roll(L, -1), -m * (1 + u) * (o1 + o2) / 2 + sg * A.dcl(V) * od / sn

def beats(R, L, U0, m, T=32, freeze=None):
    V = np.full(n, U0); out = []
    for b in range(T // 2):
        R0, L0 = R, L
        R, L, s1 = step1s(R, L, V, +1, m); R, L, s2 = step1s(R, L, V, -1, m); out.append(neg(s1 + s2))
        if freeze is not None:      # control: undo the spreading, keep one common phase per beat
            R, L = R0 * freeze, L0 * freeze
    return float(np.mean(out)), float(np.max(out))

def eig(p, m, U0):
    w, v = np.linalg.eig(A.W1(p, m, U0, -1) @ A.W1(p, m, U0, +1)); k = int(np.argmin(np.angle(w)))
    j = 0 if abs(v[0, k]) > 1e-9 else 1
    return v[:, k] / (v[j, k] / abs(v[j, k])), w[k]

x = np.arange(n)
print("S: standing wave, m = 0.2")
for U0 in (1e-2, 1e-4, 1e-6, 1e-8):
    p = 2 * np.pi * 8 / n; m = 0.2
    up, _ = eig(p, m, U0); um, _ = eig(-p, m, U0)
    R = up[0] * np.exp(1j * p * x) + um[0] * np.exp(-1j * p * x); L = up[1] * np.exp(1j * p * x) + um[1] * np.exp(-1j * p * x)
    nrm = math.sqrt(float((abs(R) ** 2 + abs(L) ** 2).sum())); R, L = R / nrm, L / nrm
    r = beats(R, L, U0, m); RES[f"S_{U0}"] = r
    w = abs(R) ** 2 + abs(L) ** 2
    print("  field %g: negative share per beat %.3e (largest %.3e); weight between %.2e and %.2e" % (U0, *r, w.min(), w.max()), flush=True)
print("P: packets at rest, width 20")
for U0 in (1e-3, 1e-5):
    for m in (0.1, 0.2, 0.4, 0.8):
        R, L = A.packet1(m, U0, 0.0, n // 2, n, 20.0); r = beats(R, L, U0, m)
        _, w0 = eig(0.0, m, U0); r2 = beats(R, L, U0, m, freeze=w0)
        RES[f"P_{U0}_{m}"] = (r, r2)
        print("  field %g, mass %.1f: negative share per beat %.3e; with the spreading taken out %.3e" % (U0, m, r[0], r2[0]), flush=True)
json.dump(RES, open(os.path.join(HERE, "res_spread.json"), "w"), indent=1)
