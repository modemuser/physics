"""Run 2440: sum over ways on four links; (S) the bit as the step, (P) one link a tick with turns at bit ticks."""
from collections import defaultdict
import numpy as np
from physics import e8, particles as P
from physics.e8 import Root
from physics.machine import tick
from physics.modem.modem import SCREEN_LINKS

Wm = tick.tick_matrix(); ROW = np.array(e8.THETA) @ np.array(e8.CARTAN)
XS = SCREEN_LINKS[1]                       # x part of each link
SP = SCREEN_LINKS[1:]                      # spatial parts


def bits(r, n):
    x = np.array(r, dtype=np.int64); out = []
    for _ in range(n):
        x = Wm @ x; out.append(int(ROW @ x))
    return out


def propagate(g, version, n, slits=None, ts=None):
    amp = {((0, 0, 0, 0), j): 0.5 for j in range(4)}
    for t in range(n):
        new = defaultdict(complex)
        for (c, last), a in amp.items():
            for j in range(4):
                if j != last and version == "P" and g[t] == 0:
                    continue
                f = 1.0 if j == last else 1j
                step = g[t] if version == "S" else 1
                c2 = list(c); c2[j] += step
                new[(tuple(c2), j)] += a * f * 0.5
        amp = new
        if slits is not None and t + 1 == ts:
            amp = {k: v for k, v in amp.items() if round(2 * float(XS @ np.array(k[0])), 6) / 2 in slits}
    pts = defaultdict(complex)
    for (c, last), a in amp.items():
        pts[c] += a
    return pts


def packet(pts, n):
    w = np.array([abs(a) ** 2 for a in pts.values()]); cs = np.array(list(pts.keys()), float)
    x = (SP @ cs.T).T
    return float(np.sqrt((w * (x ** 2).sum(1)).sum() / w.sum())) / n


def screen(pts):
    I = defaultdict(float)
    for c, a in pts.items():
        I[round(float(XS @ np.array(c)), 6)] += abs(a) ** 2
    return I


def fringes(g, version, n, ts, d):
    A = screen(propagate(g, version, n, {-d}, ts)); B = screen(propagate(g, version, n, {d}, ts))
    AB = screen(propagate(g, version, n, {-d, d}, ts))
    keys = sorted(set(A) | set(B) | set(AB)); tot = sum(AB.values())
    cr = np.array([AB.get(k, 0) - A.get(k, 0) - B.get(k, 0) for k in keys]) / tot
    sig = cr[np.abs(cr) > 1e-9]
    return int(np.sum(np.diff(np.sign(sig)) != 0)), round(float(np.abs(cr).sum()), 3)


LIGHT = float(np.linalg.norm(SP[:, 0]))           # a link's spatial length: a straight way's speed in space
kinds = {}
for r in e8.ROOTS:
    nm = P.particle(Root(r)).name
    if nm not in kinds:
        kinds[nm] = r
N, TS, D = 14, 5, 0.5
print(f"light: a straight way moves {LIGHT:.3f} in space a tick (one link a tick)")
for nm, r in sorted(kinds.items()):
    g = bits(r, 30)
    omega = sum(1 for v in g if v) / 30; f = sum(g)
    straight_S = abs(f) / 30 * LIGHT
    line = f"{nm:6s} f={f:3d} omega={omega:.3f} | straight way, speed/light: S {straight_S / LIGHT:.3f}  P 1.000"
    for version in ("S", "P"):
        v = packet(propagate(g, version, N), N) / LIGHT
        ch, size = fringes(g, version, N, TS, D)
        line += f" | {version}: packet rms/light {v:.3f}, fringes {ch:2d} ({size:.3f})"
    print(line)
