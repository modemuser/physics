"""Run 2439: two slits on a 1+1 light cone of two links, the ways summed with three phases."""
import numpy as np
from physics import e8, particles as P
from physics.e8 import Root
from physics.machine import tick
from physics.nuclei import seesaws as S

Wm = tick.tick_matrix(); ROW = np.array(e8.THETA) @ np.array(e8.CARTAN)
N, TS, R = 60, 20, 130


def bits(r, n):
    x = np.array(r, dtype=np.int64); out = []
    for _ in range(n):
        x = Wm @ x; out.append(int(ROW @ x))
    return np.array(out)


def analytic(g):
    """z_t with Re z_t = g_t, from the day's Fourier parts (positive frequencies only)."""
    day = g[:30]; F = np.fft.fft(day); H = np.zeros(30); H[0] = 1; H[1:15] = 2; H[15] = 1
    z = np.fft.ifft(F * H)
    return np.array([z[t % 30] for t in range(len(g))])


def shift(a, g, axis):
    out = np.zeros_like(a)
    if g == 0:
        return a.copy()
    if axis == 0:
        if g > 0: out[g:, :] = a[:-g, :]
        else: out[:g, :] = a[-g:, :]
    else:
        if g > 0: out[:, g:] = a[:, :-g]
        else: out[:, :g] = a[:, -g:]
    return out


S_OF = np.subtract.outer(np.arange(-R, R + 1), np.arange(-R, R + 1))     # s = c0 - c1 on the grid


def run(g, rule, slits, d):
    z = analytic(g)
    a0 = np.zeros((2 * R + 1, 2 * R + 1), complex); a1 = np.zeros_like(a0)   # amplitude, last link 0 or 1
    a0[R, R] = 0.5; a1[R, R] = 0.5
    acc = np.zeros_like(a0)
    for t in range(N):
        gt = int(g[t])
        stay0, stay1 = shift(a0, gt, 0), shift(a1, gt, 1)        # keep the link
        turn0, turn1 = shift(a1, gt, 0), shift(a0, gt, 1)        # change it
        f = 1j if rule == "C" else 1.0
        a0, a1 = (stay0 + f * turn0) / np.sqrt(2), (stay1 + f * turn1) / np.sqrt(2)   # one fixed factor a tick
        if t + 1 == TS:
            keep = np.isin(S_OF, [s for s in slits])
            a0 = a0 * keep; a1 = a1 * keep
        if rule == "B":
            if t + 1 > TS and abs(z[t]) > 1e-12:
                acc += (a0 + a1) * z[t] / abs(z[t])
    psi = acc if rule == "B" else a0 + a1
    I = {}
    for s in range(-2 * R, 2 * R + 1):
        m = S_OF == s
        v = float((abs(psi[m]) ** 2).sum())
        if v > 1e-14:
            I[s] = v
    return I


def fringes(g, rule, d):
    A, B, AB = run(g, rule, [-d], d), run(g, rule, [d], d), run(g, rule, [-d, d], d)
    keys = sorted(set(A) | set(B) | set(AB))
    tot = sum(AB.values())
    cross = np.array([AB.get(s, 0) - A.get(s, 0) - B.get(s, 0) for s in keys]) / max(tot, 1e-30)
    sig = cross[np.abs(cross) > 1e-6]
    changes = int(np.sum(np.diff(np.sign(sig)) != 0))
    zeros = [keys[i] for i in range(1, len(keys)) if np.sign(cross[i]) != np.sign(cross[i - 1]) and abs(cross[i]) > 1e-6 and abs(cross[i - 1]) > 1e-6]
    return changes, round(float(np.abs(cross).sum()), 3), zeros[:8]


K0 = S.all_slots()[0]
roots = {"electron": S.electron(K0), "positron": S.proton(K0)}
for nm in ("u", "d", "Q", "L"):
    roots[nm] = next(r for r in e8.ROOTS if P.particle(Root(r)).name == nm)
for nm, r in roots.items():
    g = bits(r, N)
    print(f"{nm:9s} day sum f={int(g[:30].sum())}, bits over 60 sum {int(g.sum())}")
    for rule in ("A", "B", "C"):
        for d in (2, 4):
            ch, size, z = fringes(g, rule, d)
            print(f"   rule {rule} slits +-{d}: sign changes of the cross term {ch:3d}, size {size:7.3f}, first changes at s = {z}")
