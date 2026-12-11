"""Run 1233. Where a body takes back, with the one-angle rule.  See lab_notes.md.
What a body writes at a place goes with (time wire)^2 - (space wires)^2 = (2/q)|sum of what arrives|^2 - sum of |what arrives|^2
(times q).  Below nothing = taken back."""
import sys, numpy as np
sys.path.insert(0, 'sims/run1224'); from netlib import *
net = Net(*lattice(28), 1.0); mid = np.array([net.L / 2] * 3); d = net.rel(mid); r = np.sqrt((d ** 2).sum(1))
def written(f):
    S = np.bincount(net.dst, weights=f.real, minlength=net.P) + 1j * np.bincount(net.dst, weights=f.imag, minlength=net.P)
    return (2 / net.q) * np.abs(S) ** 2 - np.bincount(net.dst, weights=np.abs(f) ** 2, minlength=net.P)
def report(name, f):
    w = written(f); tot = w.sum(); neg = -w[w < 0].sum(); e = np.bincount(net.dst, weights=np.abs(f) ** 2, minlength=net.P)
    rn = (np.abs(np.minimum(w, 0)) * r).sum() / max(neg, 1e-300)
    print(f"   {name:46s} written over the squares {tot / e.sum():+.4f};  taken back, as a share of what is written {neg / abs(tot):.2e};  where: mean distance {rn:5.1f}")
print(f"eight links, box 56, {net.P} places; a body of turn m = 1")
print("at rest, by width:")
for w in (2.0, 4.0, 8.0): report(f"width {w:g}", net.packet(mid, w))
print("pushed along x (width 4), by wave number:")
for k in (0.224, 0.8, 1.2, 1.5):
    report(f"k = {k}", net.packet(mid, 4.0) * np.exp(1j * k * d[:, 0])[net.src])
print("width 4 at rest, left to itself for 30 ticks (turn 1 everywhere):")
f = net.packet(mid, 4.0); th = np.ones(net.P); tots = []
for t in range(31):
    if t in (0, 1, 2, 3, 10, 30): report(f"tick {t}", f)
    tots.append(written(f).sum() / (np.abs(f) ** 2).sum()); f = net.step_body(f, th)
print(f"   written over the squares, tick by tick (first 8): " + " ".join(f"{x:+.4f}" for x in tots[:8]))
print("one amount on one link only (nothing like a body at rest):")
f = np.zeros(len(net.src), complex); f[0] = 1.0; report("a single amount", f)
# One look after the result: the pushed packets above write with the other sign from k = pi/4 on.  Is that the body, or my packet?
# Along an axis a body is two amounts, A going forward and B going back, with the step: coin (cos m, -i sin m), then travel.
# Its two branches (the body and its mirror) at each wave number; what each writes is 8 Re(conj(A) B) per unit of squares.
print("along an axis, the two branches of a body of turn 1: phase a tick E, and what is written over the squares")
m = 1.0; c, s = np.cos(m), np.sin(m)
for k in (0.0, 0.224, 0.8, 1.2, 1.5):
    U = np.diag([np.exp(-1j * k), np.exp(1j * k)]) @ np.array([[c, -1j * s], [-1j * s, c]]); lam, V = np.linalg.eig(U)
    out = []
    for i in np.argsort(-np.angle(lam)):
        A, B = V[:, i]; out.append(f"E = {-np.angle(lam[i]):+.3f}: {2 * (np.conj(A) * B).real / (abs(A) ** 2 + abs(B) ** 2):+.4f}")
    print(f"   k = {k:5.3f}:  " + "   |   ".join(out) + f"   (my packet: cos 2k = {np.cos(2 * k):+.4f})")
