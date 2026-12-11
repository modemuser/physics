"""Run 1077: checks for Physics/Direction.lean. (1) the inner identity with lengths not one, on 4x4 matrices;
(2) the coefficients for the last step (the scalar with the four unit lengths)."""
import numpy as np, sympy as sp
S0 = np.eye(2, dtype=complex); SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]], complex); SZ = np.array([[1, 0], [0, -1]], complex)
k = np.kron; rng = np.random.default_rng(3); I4 = np.eye(4)
X, Y, Zg = 1j * k(SX, S0), 1j * k(SY, S0), -1j * k(SY, SZ)          # the direction b along z
worst = 0
for _ in range(20):
    ch, sh, f0, f1, r, qx, qy, qp = rng.normal(size=8); qo = np.hypot(qx, qy)
    Qo, Qp = 1j * k(SZ, qx * SX + qy * SY), 1j * k(SZ, qp * SZ)
    Mh, Mht = ch * I4 - sh * Y, ch * I4 + sh * Y; m, mt = r * I4 - Qo - Qp, r * I4 + Qo + Qp
    F, Ft = f0 * I4 + f1 * Zg, f0 * I4 - f1 * Zg; S, Sc = Mh @ m @ Mh, Mht @ mt @ Mht
    cm, sm, NF = ch * ch - sh * sh, 2 * ch * sh, f0 * f0 + f1 * f1
    kap = 2 * NF * r * r * (cm * cm - sm * sm) - 2 * (cm * cm + sm * sm) * (NF * qo * qo + (f0 * f0 - f1 * f1) * qp * qp)
    worst = max(worst, np.abs(S @ F @ S @ Ft + F @ Sc @ Ft @ Sc - kap * I4).max() / (1 + abs(kap)))
print("inner identity, lengths not one, 20 random cases: off by %.1e" % worst)
ch, sh, b0, b1, r, qo, qp, ca, sa = sp.symbols("ch sh b0 b1 r qo qp ca sa")
f0, f1 = b0**2 - b1**2, 2 * b0 * b1; cm, sm, NF = ch**2 - sh**2, 2 * ch * sh, (b0**2 - b1**2)**2 + (2 * b0 * b1)**2
kap = 2 * NF * r**2 * (cm**2 - sm**2) - 2 * (cm**2 + sm**2) * (NF * qo**2 + (f0**2 - f1**2) * qp**2)
lhs = 2 * sa**2 * 1 + ca**2 * kap
target = 2 - 4 * ca**2 * (4 * ch**2 * sh**2 * r**2 + qo**2 + qp**2 - 4 * b0**2 * b1**2 * qp**2)
gs = [sa**2 + ca**2 - 1, sh**2 + ch**2 - 1, b1**2 + b0**2 - 1, r**2 + qo**2 + qp**2 - 1]
Q, rem = sp.reduced(sp.expand(lhs - target), gs, sa, sh, b1, r, ca, ch, b0, qo, qp, order="lex")
print("remainder:", rem)
for name, q in zip(("ha", "hh", "hb", "hm"), Q):
    print(name, ":", sp.sstr(sp.factor(q)).replace("**", "^"))
