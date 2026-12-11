"""Run 1089: the body's gain of momentum against the sum of (amount written) x (slope of the tilt), exactly."""
import os, sys, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "..", "run1088", "field1088.py")).read().split("p0 = (0.0, 0.3, 0.25)")[0].replace('HERE = os.path.dirname(os.path.abspath(__file__))', 'HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "run1088")')
exec(src)
p0 = (0.0, 0.3, 0.25)
D3 = [lambda f, sh=sh: np.real(np.fft.ifftn(1j * KF.reshape(sh) * np.fft.fftn(f))) for sh in ((N, 1, 1), (1, N, 1), (1, 1, N))]
OUT = {}
for name, cen, pp in (("bump beside along x", (N // 2 + 8, N // 2, N // 2), p0), ("bump ahead and to the side", (N // 2, N // 2 - 2, N // 2 + 10), p0), ("at rest, bump beside along x", (N // 2 + 8, N // 2, N // 2), (0.0, 0.0, 0.0))):
    r2 = (J.GX - cen[0]) ** 2 + (J.GY - cen[1]) ** 2 + (J.GZ - cen[2]) ** 2; bump = 0.05 * np.exp(-r2 / (2 * 8.0 ** 2)); read = C(bump); grads = [D(read) for D in D3]
    P, M = both_sublattices(pp, 5.0, 0.0); ps = mom(P, M); tot = np.zeros(3); worst = 0.0; prev = ps
    for t in range(30):
        P, M, a = step(P, M, read, sgf); now = mom(P, M)
        st = np.array([float((a * g).sum()) for g in grads]); tot += st; worst = max(worst, np.abs((now - prev) - st)[1:].max()); prev = now
    gain = mom(P, M) - ps
    print("%s: gained %s; sum of written x slope %s; largest difference in one step (y, z) %.1e" % (name, np.array2string(gain, precision=6), np.array2string(tot, precision=6), worst), flush=True)
    OUT[name] = dict(gain=gain.tolist(), sum=tot.tolist(), worst=worst)
json.dump(OUT, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "res_exact.json"), "w"), indent=1)
