import sys, time, numpy as np
from solver969 import Body, ball_mask, lazy_avg
from green969 import load, kernel_value
R = int(sys.argv[1]) if len(sys.argv) > 1 else 8
k = float(sys.argv[2]) if len(sys.argv) > 2 else 0.5
m, H = ball_mask(R)
b = Body(m, k)
for pc in (False, True):
    b.solve(use_pc=pc)
b.refine_core()
G, c5 = load()
X = np.stack(b.idx, 1)
D = X[:, None, :] - X[None, :, :]
t = time.time()
Gm = kernel_value(D[..., 0], D[..., 1], D[..., 2], G, c5)
Ad = (1 - k) * np.eye(len(X)) + k * Gm
Qd = np.linalg.solve(Ad, np.full(len(X), 2 * k))
print(f"dense n={len(X)} {time.time()-t:.1f}s; max|Q_fft - Q_dense| = {np.abs(b.Q - Qd).max():.2e} (max Q {Qd.max():.3f})")
Ud = Gm @ Qd
print("dense: 2 - U_max = %.6e at %s" % (2 - Ud.max(), X[np.argmax(Ud)] - H))
wd = 2 - Ud
c0 = tuple([H, H, H])
print("fft+CG+core: w(center) = %.6e ; min w = %.6e" % (b.w[c0], b.w[b.mask].min()))
print("M = %.6f  M/(R+1/2) = %.4f" % (b.Q.sum() / np.pi, b.Q.sum() / np.pi / (R + 0.5)))
