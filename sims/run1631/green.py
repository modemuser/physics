"""Lattice Green function of the 8-neighbour mean on A3* (BCC), exact double integral (numpy Gauss-Legendre, graded panels).
Cube side 1 (M units): sites (X,Y,Z) all integer or all half-integer; n_i = 2 X_i. Nearest neighbours (+-1/2,+-1/2,+-1/2), distance sqrt3/2.
G(x) = < exp(i q.n) / (1 - cos qx cos qy cos qz) > over q in [-pi,pi]^3  solves G - mean_8 G = delta_0.
After the qz integral: (1/2pi) int cos(n3 qz)/(1 - c cos qz) dqz = rho^|n3|/sqrt(1-c^2), c = cos qx cos qy, rho = (1-sqrt(1-c^2))/c.
"""
import numpy as np, mpmath as mp

def gl_panels(a, b, breaks, order=40):
    xs, ws = np.polynomial.legendre.leggauss(order)
    X = []; W = []
    pts = sorted(set([a, b] + list(breaks)))
    for lo, hi in zip(pts[:-1], pts[1:]):
        X.append(0.5 * (hi - lo) * xs + 0.5 * (hi + lo)); W.append(0.5 * (hi - lo) * ws)
    return np.concatenate(X), np.concatenate(W)

def graded(a, b, n=14, ratio=0.35):
    # geometric panels toward both ends of [a,b]
    L = b - a
    br = []
    for k in range(1, n):
        d = L * ratio ** k
        br += [a + d, b - d]
    br += [a + L / 2]
    return br

def G(n1, n2, n3, order=40, ngrade=16):
    # integrate over qx,qy in [0,pi] (even in each), weight 1/pi^2 ... average over the q-cube = (1/pi^2) int_0^pi int_0^pi
    pts, wts = gl_panels(0.0, np.pi, graded(0.0, np.pi, ngrade), order)
    qx, qy = np.meshgrid(pts, pts, indexing='ij')
    W = np.outer(wts, wts)
    c = np.cos(qx) * np.cos(qy)
    u = np.sin((qx + qy) / 2) ** 2 + np.sin((qx - qy) / 2) ** 2      # 1 - cos qx cos qy
    v = np.cos((qx + qy) / 2) ** 2 + np.cos((qx - qy) / 2) ** 2      # 1 + cos qx cos qy
    s = np.sqrt(u * v)
    rho = c / (1 + s)                                                # = (1 - s)/c, stable
    if abs(n3) == 0:
        f3 = 1.0 / s
    else:
        f3 = rho ** abs(n3) / s
    # if c == 0 exactly and n3 != 0: rho = 0 -> f3 = 0 (correct since rho^n/s -> 0)
    f = np.cos(n1 * qx) * np.cos(n2 * qy) * f3
    return float((f * W).sum() / np.pi ** 2)

def G0_exact():
    mp.mp.dps = 30
    k = lambda th: mp.ellipk(mp.cos(th) ** 2)
    return (4 / mp.pi ** 2) * mp.quad(k, [mp.mpf('1e-40'), mp.pi / 2])

if __name__ == '__main__':
    print('G0 exact (elliptic K)', G0_exact())
    print('Watson Gamma(1/4)^4/(4 pi^3)', mp.gamma(mp.mpf(1) / 4) ** 4 / (4 * mp.pi ** 3))
    for o, g in [(30, 12), (40, 16), (60, 20)]:
        print(o, g, G(0, 0, 0, o, g), G(1, 1, 1, o, g))
