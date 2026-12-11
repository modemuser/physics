"""Run 1226. Drag or inertia?  A body is given a push and left alone: no field, the clock one everywhere.
Body: `MassOnNet.turned` with turn m.  The push: every link out of a place carries the bell times e^{i k x}.
Nets: the lattice; the lattice with a share of its links taken out (both ways); the liquid net.
Measured: the speed of the packet's middle along the push, in stretches; the speed across; the sum of squares.
Keeps its speed = inertia only.  Slows by itself = the net takes its motion: drag."""
import sys, numpy as np
sys.path.insert(0, 'sims/run1224'); from netlib import *
def holes(net4, share):
    pos, L, src, dst = net4
    keep_pair = {}
    r = np.random.default_rng(7)
    for a, b in zip(src, dst):
        key = (min(a, b), max(a, b))
        if key not in keep_pair: keep_pair[key] = r.random() >= share
    m = np.array([keep_pair[(min(a, b), max(a, b))] for a, b in zip(src, dst)])
    return pos, L, src[m], dst[m]
def coast(name, net, k, w, m, T, every):
    mid = np.array([net.L / 2] * 3); d = net.rel(mid)
    f = net.packet(mid, w) * np.exp(1j * k * d[:, 0])[net.src]
    th = np.full(net.P, m); rho = net.density(f); tot0 = (np.abs(f) ** 2).sum(); xs = [(rho[:, None] * d).sum(0)]
    speeds = []
    for t in range(1, T + 1):
        f = net.step_body(f, th); rho = net.density(f); xs.append((rho[:, None] * d).sum(0))
        if t % every == 0: speeds.append((xs[t] - xs[t - every]) / every)
    sp = np.array(speeds); v0 = sp[0, 0]
    print(f"{name:22s} links a place {net.q.mean():5.2f} (from {int(net.q.min())} to {int(net.q.max())})   squares kept {abs((np.abs(f)**2).sum()/tot0 - 1):.0e}")
    print("     speed along the push, stretch by stretch: " + "  ".join(f"{v:.4f}" for v in sp[:, 0]))
    print("     as a share of the first:                  " + "  ".join(f"{v / v0:6.3f}" for v in sp[:, 0]))
    print(f"     speed across, largest: {np.abs(sp[:, 1:]).max():.4f};  moved {xs[-1][0] - xs[0][0]:.2f} along, {np.hypot(*xs[-1][1:]):.2f} across")
lat4 = lattice(44)          # box 88: second go; in a box of 48 the lattice packet's tails crossed the edge
k = 2 * np.pi * 2 / 88
coast('lattice', Net(*lat4, 1.0), k, 5.0, 1.0, 100, 20)
coast('lattice, 5% links out', Net(*holes(lat4, 0.05), 1.0), k, 5.0, 1.0, 100, 20)
coast('lattice, 20% links out', Net(*holes(lat4, 0.20), 1.0), k, 5.0, 1.0, 100, 20)
coast('liquid', Net(*liquid(48), 0.48), 2 * np.pi * 2 / 48, 5.0, 1.0, 160, 20)
