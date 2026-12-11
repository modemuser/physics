"""run2134: second-order shape of the eight-link counts of a moving walk body against Doppler powers.
Closed form (moving.py check, 3e-15): t_j ~ 1 - cos(omega + q.s_j). By hand: t_j ~ 1 + 3x_j + (9/4)(1 - tan^2 m) x_j^2 + (uniform),
x_j = V_E12.s^_j; a Doppler power D^k gives 1 + k x + k(k+1)/2 x^2 + (uniform). Writes second_order.out."""
import numpy as np, walklib as W
out = []
d = np.array([0.37, 0.81, 0.45]); d /= np.linalg.norm(d)
for m in (0.05, 0.2, 0.5):
    for qq in (0.004, 0.01, 0.02):
        q = qq * d * (m / 0.05)   # keep V comparable
        om, vec = W.bands(W.U8(q, m))
        i = int(np.argmin(np.abs(np.exp(-1j * om) - np.exp(-2j * m))))
        t = np.abs(W.coin(8, m) @ vec[:, i]) ** 2
        V = (t @ W.S8V) / (np.sqrt(3) / 2); x = W.SHAT8 @ V
        # fit 8t = A (1 + a x + b x^2) with A free: least squares on log is fine at small x; use linear: 8t = A + Aa x + Ab x^2
        M = np.c_[np.ones(8), x, x**2]; c, *_ = np.linalg.lstsq(M, 8 * t, rcond=None)
        a, b = c[1] / c[0], c[2] / c[0]
        out.append(f"m={m:<5} |V|={np.linalg.norm(V):.5f}  8t = A(1 + a x + b x^2): a = {a:.5f}, b = {b:.5f};  by hand b = (9/4)(1 - tan^2 m) = {2.25*(1-np.tan(m)**2):.5f};  D^3: b = 6, D^4: a = 4, b = 10")
print("\n".join(out)); open("second_order.out", "w").write("\n".join(out) + "\n")
