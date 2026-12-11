"""Run 1219. A body's own waves: the loss between two of its histories,
   loss = (c/4) * Lam,   Lam = (J - J') C (J - J'),   C the cos partner of the field's answer R.
History 1: at place 0 throughout.  History 2: x'(t) along one axis.
Field's rule: U(t+1) + U(t-1) = 2 avg U(t) + 2 g s(t), avg = mean over the nearest neighbours,
on a line (2 neighbours) and in three directions (6 neighbours).  Waves: cos w = avg's factor.
Lam = sum over waves of (2g/number) / (2 sin w) * (|sum_t dJ e^{+iwt}|^2 + |sum_t dJ e^{-iwt}|^2)."""
import numpy as np
g = 0.5
def modes(dim, N):
    q = 2 * np.pi * np.arange(N) / N
    if dim == 1:
        qx = q[1:]; cw = np.cos(qx)
    else:
        QX, QY, QZ = np.meshgrid(q, q, q, indexing='ij')
        cw = ((np.cos(QX) + np.cos(QY) + np.cos(QZ)) / 3).ravel()[1:]; qx = QX.ravel()[1:]
    om = np.arccos(np.clip(cw, -1, 1))
    return qx, om, (2 * g / N ** dim) / (2 * np.sin(om))
def Lam(dim, N, xp):
    qx, om, wt = modes(dim, N)
    al = np.zeros(len(qx), complex); be = np.zeros(len(qx), complex)
    for t, x in enumerate(xp):
        if x == 0: continue
        dJ = 1 - np.exp(-1j * qx * x)
        al += dJ * np.exp(1j * om * t); be += dJ * np.exp(-1j * om * t)
    return float((wt * (np.abs(al) ** 2 + np.abs(be) ** 2)).sum())

print("(a) at rest in two places, 2 apart, switched on at tick 0: Lam against the ticks")
print("    ticks      line      three directions")
for T in (5, 10, 20, 40, 80):
    print(f"    {T:5d}  {Lam(1, 4001, [2] * T):10.4f}   {Lam(3, 81, [2] * T):10.4f}")
for T in (160, 320, 640):
    print(f"    {T:5d}  {Lam(1, 8001, [2] * T):10.4f}   (three directions: box too small beyond 80 ticks)")

print("(b) out to 2 and back, one hop every tau ticks, a wait of tau at the far place: Lam against tau")
print("    tau    three directions (hops of 1)    line (hops of 2, same colour)")
for tau in (1, 2, 4, 8):
    p3 = [0] * 1 + [1] * tau + [2] * tau + [1] * tau + [0] * 2
    p1 = [0] * 1 + [2] * tau + [4] * tau + [2] * tau + [0] * 2
    print(f"    {tau:3d}    {Lam(3, 81, p3):10.5f}                   {Lam(1, 4001, p1):10.5f}")
print("(c) three directions, out to d and straight back at one hop a tick, against d")
for d in (1, 2, 4, 8):
    p = [0] + list(range(1, d + 1)) + list(range(d - 1, -1, -1)) + [0]
    print(f"    d={d}:  Lam = {Lam(3, 81, p):.5f}")
