"""Run 1096 A: the count's table as a sum of one-direction parts (see lab_notes.md)."""
import numpy as np, json
N = 64; G = np.indices((N,) * 3).astype(float); k1 = 2 * np.pi * np.fft.fftfreq(N); K = [k1.reshape([N if i == a else 1 for i in range(3)]) for a in range(3)]
k2 = K[0] ** 2 + K[1] ** 2 + K[2] ** 2; k2[0, 0, 0] = 1.0; F = np.fft.fftn; IF = lambda f: np.real(np.fft.ifftn(f)); D = lambda f, a: IF(1j * K[a] * F(f))
def invlap(f): h = -F(f) / k2; h[0, 0, 0] = 0; return IF(h)
r2 = lambda c: sum((G[i] - c[i]) ** 2 for i in range(3)); OUT = {}
for name, U in (("one round lump", 0.3 * np.exp(-r2((32, 32, 32)) / 50.0)), ("two lumps", 0.3 * np.exp(-r2((24, 30, 32)) / 50.0) + 0.2 * np.exp(-r2((41, 35, 30)) / 32.0))):
    g = [D(U, a) for a in range(3)]; T = np.zeros((N, N, N, 3, 3))
    for a in range(3):
        for b in range(a, 3):
            src = g[a] * g[b]; t = -4 * invlap(src - src.mean()); T[..., a, b] = T[..., b, a] = t      # periodic box: the mean of the source has no potential; it only shifts the diagonal alike
    ev = np.linalg.eigvalsh(T); l3, l2, l1 = ev[..., 0], ev[..., 1], ev[..., 2]; tr = l1 - l3; big = tr > 0.05 * tr.max()
    share = (l2 - l3)[big] / tr[big]; aniso = T - np.eye(3) * (np.trace(T, axis1=3, axis2=4) / 3)[..., None, None]
    print("%s: T's entries up to %.2e; smallest eigenvalue of the part that varies by direction, relative: see share. Share of T beyond the dwell that one direction cannot show: median %.2f, quarter of the cells above %.2f, largest %.2f (cells where T varies by direction by at least a twentieth of its largest)" % (name, np.abs(T).max(), np.median(share), np.quantile(share, 0.75), share.max()))
    # positivity: add back the mean source's part exactly is not possible in a periodic box; test instead the direct sum on a few points
    pts = [(32, 32, 32), (40, 30, 28), (20, 44, 36), (33, 20, 50)]; mins = []
    for p in pts:
        d = np.sqrt(r2(p)); d[p] = np.inf; w = 1.0 / (np.pi * d); Td = np.array([[(w * g[a] * g[b]).sum() for b in range(3)] for a in range(3)]); mins.append(np.linalg.eigvalsh(Td)[0] / np.trace(Td))
    print("   direct sum over cells at four points: smallest eigenvalue over trace %s" % np.round(mins, 3)); OUT[name] = [float(np.median(share)), float(share.max()), [float(m) for m in mins]]
json.dump(OUT, open("res_count.json", "w"))
