"""Run 1221. A spread-out body's own waves, three directions (box 81^3, good to about 80 ticks).
The body's amount is spread as a bell of width sigma round its middle X(t).
History 1: middle at 0 throughout.  History 2: out to d and back smoothly, X(t) = d sin^2(pi t / (2 tau)),
t = 0 .. 2 tau.   Lam = (J - J') C (J - J'),  loss = (c/4) Lam.   Same rule and waves as run 1219."""
import numpy as np
g = 0.5; N = 81
q = 2 * np.pi * np.arange(N) / N; qw = np.where(q > np.pi, q - 2 * np.pi, q)
QX, QY, QZ = np.meshgrid(qw, qw, qw, indexing='ij')
cw = ((np.cos(QX) + np.cos(QY) + np.cos(QZ)) / 3).ravel()[1:]
qx = QX.ravel()[1:]; q2 = (QX ** 2 + QY ** 2 + QZ ** 2).ravel()[1:]
om = np.arccos(np.clip(cw, -1, 1)); wt = (2 * g / N ** 3) / (2 * np.sin(om))
def Lam(sigma, X):
    rho = np.exp(-0.5 * sigma ** 2 * q2)
    al = np.zeros(len(qx), complex); be = np.zeros(len(qx), complex)
    for t, x in enumerate(X):
        if x == 0: continue
        dJ = rho * (1 - np.exp(-1j * qx * x))
        al += dJ * np.exp(1j * om * t); be += dJ * np.exp(-1j * om * t)
    return float((wt * (np.abs(al) ** 2 + np.abs(be) ** 2)).sum())
d = 2.0
print("out to 2 and back smoothly in 2*tau ticks: Lam against tau, for three widths")
print("   tau    sigma=1.5     sigma=3      sigma=5")
rows = {}
for tau in (2, 4, 8, 16, 32):
    X = d * np.sin(np.pi * np.arange(2 * tau + 1) / (2 * tau)) ** 2
    rows[tau] = [Lam(s, X) for s in (1.5, 3.0, 5.0)]
    print(f"   {tau:3d}   {rows[tau][0]:10.6f}  {rows[tau][1]:10.6f}  {rows[tau][2]:10.6f}")
print("fall from one tau to twice it (a factor 4 would be 'as one over tau squared'):")
ts = (2, 4, 8, 16, 32)
for a, b in zip(ts, ts[1:]):
    print(f"   {a:2d} -> {b:2d}:  " + "  ".join(f"{rows[a][i] / rows[b][i]:6.2f}" for i in range(3)))
print("for comparison, the same body held in two places 2 apart for 40 ticks (switched on at tick 0):")
for s in (1.5, 3.0, 5.0):
    print(f"   sigma={s}:  Lam = {Lam(s, [d] * 40):.6f}")
