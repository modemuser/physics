"""Run 1116, part 2 again: a small closed loop of links as the source (steady by construction), against the far form."""
import math, numpy as np
N = 64; G = np.indices((N,) * 3); KF = 2 * np.pi * np.fft.fftfreq(N); kx, ky, kz = KF.reshape(N, 1, 1), KF.reshape(1, N, 1), KF.reshape(1, 1, N); c8 = np.cos(kx) * np.cos(ky) * np.cos(kz); gF = 0.4
def solve(src):
    den = c8 - 1; ok = np.abs(den) > 1e-9; h = np.zeros((N,) * 3, complex); h[ok] = (-gF * np.fft.fftn(src))[ok] / den[ok]; h[0, 0, 0] = 0; return np.real(np.fft.ifftn(h))
for side in (2, 4):
    c = 32 - side // 2; s = [np.zeros((N,) * 3) for _ in range(3)]
    for i in range(side):                                   # round a square of links in the x-y plane, anticlockwise seen from +z
        s[0][c + i, c, 32] += 1; s[1][c + side, c + i, 32] += 1; s[0][c + i, c + side, 32] -= 1; s[1][c, c + i, 32] -= 1
    div = sum(s[a] - np.roll(s[a], 1, axis=a) for a in range(3)); cm = c + side / 2; X = [G[0] - cm, G[1] - cm, G[2] - 32.0]
    X = [x + 0.5 if i == a else x for i, x in enumerate(X) for a in [None]]            # (links sit half a cell along their axis; ignored in the far form)
    Mom = np.array([[float((X[b] * s[a]).sum()) for a in range(3)] for b in range(3)]); F = [solve(x) for x in s]; r = np.sqrt(sum(x ** 2 for x in X))
    far = [gF / (2 * math.pi) * sum(Mom[b, a] * X[b] for b in range(3)) / np.where(r > 0, r, 1) ** 3 for a in range(3)]
    print("loop of side %d: divergence %.0e; first moment M_xy %.2f, M_yx %.2f, others up to %.1e" % (side, np.abs(div).max(), Mom[0, 1], Mom[1, 0], max(abs(Mom[i, j]) for i in range(3) for j in range(3) if (i, j) not in ((0, 1), (1, 0)))))
    for lo, hi in ((5, 7), (7, 10), (10, 13), (13, 16), (16, 20), (20, 26)):
        sh_ = (r >= lo) & (r < hi); num = np.sqrt(sum(((F[a] - far[a]) ** 2)[sh_].sum() for a in range(3))); den = np.sqrt(sum((far[a] ** 2)[sh_].sum() for a in range(3)))
        circ = float(((X[0] * F[1] - X[1] * F[0])[sh_]).sum() / ((X[0] * far[1] - X[1] * far[0])[sh_]).sum())
        print("   distance %2d to %2d: lattice against the far form, root mean square difference %3.0f%%; the part going round the axis, lattice over far form %.3f" % (lo, hi, 100 * num / den, circ))
