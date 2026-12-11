"""Run 1231. The ten numbers on the wires: are the squares and the time-space products kept over time?  See lab_notes.md."""
import sys, numpy as np, itertools
sys.path.insert(0, 'sims/run1224'); from netlib import *
exec(open('sims/run1228/run.py').read().split("def tests")[0].split("from netlib import *")[1])   # the nets
def go(name, net4, w, T=40):
    pos, L, src, dst = net4; step = pos[dst] - pos[src]; step -= L * np.round(step / L); net = Net(pos, L, src, dst, 1.0)
    d = net.rel(np.array([L / 2] * 3)); r2 = (d ** 2).sum(1)
    f = np.exp(-r2 / (2 * w * w))[src] * (1 + 0.5 * step[:, 0] / np.abs(step[:, 0]).max())       # a lump with more going one way
    E, Pi, X, six = [], [], [], []
    for t in range(T + 1):
        s = np.bincount(dst, weights=f, minlength=net.P)                                          # the time wire: the sum of what arrives
        g = np.stack([np.bincount(dst, weights=f * step[:, i], minlength=net.P) for i in range(3)], 1)   # the space wires, by direction of travel
        e = np.bincount(dst, weights=f * f, minlength=net.P)
        E.append(e.sum()); Pi.append((s[:, None] * g).sum(0)); X.append((e[:, None] * d).sum(0) / e.sum())
        six.append([(g[:, 0] * g[:, 0]).sum(), (g[:, 1] * g[:, 1]).sum(), (g[:, 0] * g[:, 1]).sum()])
        f = (2 / net.q[src]) * s[src] - f[net.rev]
    E, Pi, X, six = map(np.array, (E, Pi, X, six)); v = (X[-1] - X[0]) / T
    print(f"{name}, lump of width {w}: squares kept to {np.abs(E / E[0] - 1).max():.1e}")
    print(f"   total of time wire x space wire along x, over the squares: start {Pi[0, 0] / E[0]:+.5f}; tick by tick it swings by {np.abs(Pi[:, 0] - Pi[:, 0].mean()).max() / abs(Pi[:, 0].mean()):.2e} of its mean;  mean of each two ticks in a row swings by {np.abs((Pi[1:, 0] + Pi[:-1, 0]) / 2 / ((Pi[1:, 0] + Pi[:-1, 0]) / 2).mean() - 1).max():.2e}")
    print(f"   the lump's middle drifts {v[0]:+.5f} a tick along x;  total product over squares, mean: {Pi[:, 0].mean() / E[0]:+.5f};  across (y, z): {np.abs(Pi[:, 1:]).max() / E[0]:.1e}")
    print(f"   space x space totals over the squares (xx, yy, xy), first and last tick: " + " ".join(f"{a / E[0]:+.4f}" for a in six[0]) + "  |  " + " ".join(f"{a / E[0]:+.4f}" for a in six[-1]))
for w in (3.0, 6.0):
    go('four links', four(56), w); go('eight links', eight(56), w)
# a look at the series (after the prediction failed): the total product tick by tick, and the drift
def series(net4, w, T=16):
    pos, L, src, dst = net4; step = pos[dst] - pos[src]; step -= L * np.round(step / L); net = Net(pos, L, src, dst, 1.0)
    d = net.rel(np.array([L / 2] * 3)); f = np.exp(-(d ** 2).sum(1) / (2 * w * w))[src] * (1 + 0.5 * step[:, 0] / np.abs(step[:, 0]).max()); out = []; xs = []
    for t in range(T):
        s = np.bincount(dst, weights=f, minlength=net.P); gx = np.bincount(dst, weights=f * step[:, 0], minlength=net.P); e = np.bincount(dst, weights=f * f, minlength=net.P)
        out.append((s * gx).sum() / e.sum()); xs.append((e * d[:, 0]).sum() / e.sum()); f = (2 / net.q[src]) * s[src] - f[net.rev]
    print("   total product, tick by tick: " + " ".join(f"{a:+.3f}" for a in out)); print("   the lump's middle:           " + " ".join(f"{a:+.3f}" for a in xs))
print("four links, width 6, the series:"); series(four(56), 6.0)
