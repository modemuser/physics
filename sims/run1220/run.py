"""Run 1220. Two bodies held, each in two places 2 apart, A at 0 / 2, B at D / D+2 along one axis,
switched on at tick 0, read after T ticks, BEFORE any amount of one can have reached the other.
What A alone shows depends on B only through the delayed answer R (by the adopted form; not run).
Here: the loss part between the two bodies,  cross = (J_A - J_A') C (J_B - J_B'),  which enters the
joint table as exp(-(c/2) * cross) and is what could make it not a product before arrival.
Compared with each body's own part  own = (J_A - J_A') C (J_A - J_A')  (run 1219)."""
import numpy as np
g = 0.5
def modes(dim, N):
    q = 2 * np.pi * np.arange(N) / N
    if dim == 1: qx = q[1:]; cw = np.cos(qx)
    else:
        QX, QY, QZ = np.meshgrid(q, q, q, indexing='ij')
        cw = ((np.cos(QX) + np.cos(QY) + np.cos(QZ)) / 3).ravel()[1:]; qx = QX.ravel()[1:]
    om = np.arccos(np.clip(cw, -1, 1)); return qx, om, (2 * g / N ** dim) / (2 * np.sin(om))
def parts(dim, N, D, T):
    qx, om, wt = modes(dim, N); t = np.arange(T)[:, None]
    ep = np.exp(1j * om * t).sum(0); em = np.exp(-1j * om * t).sum(0)
    dA = 1 - np.exp(-2j * qx); dB = np.exp(-1j * qx * D) * (1 - np.exp(-2j * qx))
    cross = np.real((wt * (np.conj(dA * ep) * (dB * ep) + np.conj(dA * em) * (dB * em))).sum())
    own = np.real((wt * (np.abs(dA * ep) ** 2 + np.abs(dA * em) ** 2)).sum())
    return cross, own
print("three directions (speed of the field's waves 1/sqrt 3: D = 20 is reached after about 35 ticks)")
for T in (5, 10, 20, 30):
    c, o = parts(3, 81, 20, T); print(f"  T={T:3d}  cross {c:+.6f}   own {o:.4f}   cross/own {c/o:+.2e}")
print("three directions, T = 10, against the distance")
for D in (6, 10, 20, 30):
    c, o = parts(3, 81, D, 10); print(f"  D={D:3d}  cross {c:+.6f}   cross * D^2 {c * D * D:+.4f}")
print("a line (D = 40, reached after 40 ticks)")
for T in (5, 10, 20, 30):
    c, o = parts(1, 4001, 40, T); print(f"  T={T:3d}  cross {c:+.6f}   own {o:.4f}")
