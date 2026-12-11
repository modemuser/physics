"""Run 1230. Four links a place, the tick as events of two.  (a) links that go forward in space too;
(b) two bodies at rest, (c) two bodies passing, each with one field in time.  See lab_notes.md."""
import sys, numpy as np, itertools
sys.path.insert(0, 'sims/run1224'); from netlib import *
src29 = open('sims/run1229/run.py').read()
exec(src29.split("class Thirds")[0].split("from netlib import *")[1])                      # Graph: events of two, single turns
exec(src29[src29.index("def build"):src29.index("\ndef tests(")])                                        # build
exec(open('sims/run1228/run.py').read().split("def tests")[0].split("from netlib import *")[1])   # the nets
tet = np.array(tetra, float)
# (a) the same four lines forward at every place and every tick: sent out on line a = half the sum - what came in on line a
print("(a) four lines that go forward in space too")
for name, dirn in (("along an axis", [1, 0, 0]), ("face diagonal", [1, 1, 0]), ("body diagonal", [1, 1, 1])):
    out = []
    for kk in (0.05, 0.1):
        k = kk * np.array(dirn) / np.linalg.norm(dirn)
        U = np.diag(np.exp(-1j * tet @ k)) @ (np.full((4, 4), 0.5) - np.eye(4)); lam, V = np.linalg.eig(U)
        i0 = np.argmax(np.abs(V.sum(0)) / np.linalg.norm(V, axis=0)); w = np.angle(lam); w2 = np.angle(-lam)
        out.append(f"|k|={kk}: the sum's phase a tick {w[i0]:+.2e} (over |k|: {w[i0] / kk:+.4f}); the other three, phase less a half turn, over |k|: " + " ".join(f"{x / kk:+.3f}" for x in sorted(np.delete(w2, i0))))
    print(f"   {name}: " + "\n      ".join(out))
L = 40; g = grid(L); P = g[(g % 2).sum(1) % 3 == 0]; d = P - L / 2; d -= L * np.round(d / L); r = np.sqrt((d ** 2).sum(1))
B = np.zeros((4, L, L, L)); B[:, P[:, 0], P[:, 1], P[:, 2]] = np.exp(-r ** 2 / (2 * 3.0 ** 2)) / 2; T = 12
for t in range(T):
    S = B.sum(0) / 2; B = np.stack([np.roll(S - B[a], tuple(tetra[a]), axis=(0, 1, 2)) for a in range(4)])
e = (B ** 2).sum(0)[P[:, 0], P[:, 1], P[:, 2]]
print(f"   a lump after {T} ticks: roundness {(e * (d ** 4).sum(1)).sum() / (e * r ** 4).sum():.3f} (round: 0.600); mean distance over ticks {np.sqrt((e * r * r).sum() / e.sum()) / T:.3f}")
# (b), (c) two bodies with one field in time
def slope(net, N, ax):
    step = net.pos[net.dst] - net.pos[net.src]; step -= net.L * np.round(step / net.L)
    return np.bincount(net.src, weights=(N[net.dst] - N[net.src]) * step[:, ax], minlength=net.P) / np.bincount(net.src, weights=step[:, ax] ** 2, minlength=net.P)
def two(name, net, plain, u_mid, D, b, k, w=4.0, m=1.0, T=60, every=10):
    mid = np.array([net.L / 2] * 3); d = net.rel(mid); kx = np.exp(1j * k * d[:, 0])[net.src]
    fA = net.packet(mid + np.array([-D / 2, -b / 2, 0]), w) * kx; fB = net.packet(mid + np.array([D / 2, b / 2, 0]), w) / kx
    rA, rB = net.density(fA), net.density(fB)
    u1, _ = plain.rest_field(rA + rB); S = u_mid / u1[net.nearest(mid + np.array([-D / 2, -b / 2, 0]))]     # same field at a body's middle on every net
    s = S * (rA + rB); u, c0 = plain.rest_field(s); up = u.copy(); uB, _ = plain.rest_field(S * rB); ax = 0 if b == 0 else 1
    a0 = -net.c ** 2 * m / np.tan(m) * (rA * slope(net, clock(uB), ax)).sum()
    x0a, x0b = (rA[:, None] * d).sum(0), (rB[:, None] * d).sum(0); row = []; tot0 = None
    for t in range(1, T + 1):
        th = m * clock(u); fA = net.step_body(fA, th); fB = net.step_body(fB, th); rA, rB = net.density(fA), net.density(fB)
        s = S * (rA + rB); c0 = (net.q * s).sum() / net.q.sum(); u, up = 2 * plain.mean_nb(u) - up + 2 * (s - c0), u
        if t % every == 0:
            xa, xb = (rA[:, None] * d).sum(0), (rB[:, None] * d).sum(0)
            if b == 0: row.append(f"{((x0b[0] - x0a[0]) - (xb[0] - xa[0])) / (a0 * t * t):.3f}")
            else: row.append(f"{((xa[1] - x0a[1]) - (xb[1] - x0b[1])) / 2:.4f}")
    xa, xb = (rA[:, None] * d).sum(0), (rB[:, None] * d).sum(0)
    if b == 0: print(f"   {name}: gap {x0b[0] - x0a[0]:.2f} to {xb[0] - xa[0]:.2f}; A moved {xa[0] - x0a[0]:+.3f}, B {xb[0] - x0b[0]:+.3f}; gap closed over a0 t^2, every {every} ticks: " + " ".join(row))
    else: print(f"   {name}: along x A went {xa[0] - x0a[0]:+.3f}, B {xb[0] - x0b[0]:+.3f}; bent towards each other, every {every} ticks: " + " ".join(row) + f";  pull at the start a0 = {a0:.2e}")
def alone(name, net, plain, u_mid, w=4.0, m=1.0, T=60):
    mid = np.array([net.L / 2] * 3); d = net.rel(mid); f = net.packet(mid, w); rho = net.density(f); u1, _ = plain.rest_field(rho); S = u_mid / u1[net.nearest(mid)]
    s = S * rho; u, c0 = plain.rest_field(s); up = u.copy()
    for t in range(T):
        f = net.step_body(f, m * clock(u)); rho = net.density(f); s = S * rho; c0 = (net.q * s).sum() / net.q.sum(); u, up = 2 * plain.mean_nb(u) - up + 2 * (s - c0), u
    print(f"   {name}: a lone body with its own field moved {np.linalg.norm((rho[:, None] * d).sum(0)):.5f} in {T} ticks")
Lb = 56; n4 = four(Lb); p4 = build(n4); g4 = build(n4, True); p8 = build(eight(Lb))
print(f"\nfour links: {p4.P} places, the tick as events of two (run 1229's graph);  eight links: {p8.P} places, the plain rule")
um = 0.05
print(f"(b) two bodies at rest, 16 apart, field at a body's middle {um}")
two('four links ', g4, p4, um, 16.0, 0.0, 0.0); two('eight links', p8, p8, um, 16.0, 0.0, 0.0)
alone('four links ', g4, p4, um); alone('eight links', p8, p8, um)
k = 2 * np.pi * 2 / Lb
print(f"(c) two bodies passing: 20 apart along x, 6 apart across, pushed towards each other (k = {k:.3f})")
two('four links ', g4, p4, um, 20.0, 6.0, k); two('eight links', p8, p8, um, 20.0, 6.0, k)
