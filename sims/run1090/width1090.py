"""Run 1090, F3 again: does the gap between the link form and U d_a d_b U fall as one over the width squared?"""
import numpy as np, itertools
N = 64; G = np.indices((N,) * 3).astype(float); k = 2 * np.pi * np.fft.fftfreq(N)
D = [lambda f, a=a: np.real(np.fft.ifftn(1j * k.reshape([N if i == a else 1 for i in range(3)]) * np.fft.fftn(f))) for a in range(3)]
L = [np.array(e) for e in itertools.product((-1, 1), repeat=3)]; sh = lambda f, e: np.roll(f, shift=tuple(-e), axis=(0, 1, 2))
for w2 in (9.0, 18.0, 36.0, 72.0):
    U = 0.3 * np.exp(-((G[0] - 30) ** 2 + (G[1] - 32) ** 2 + (G[2] - 33) ** 2) / (2 * w2)); out = []
    for a, b in ((0, 1), (1, 2), (2, 0)):
        got = U * sum(e[a] * e[b] * sh(U, e) for e in L) / 8; want = U * D[a](D[b](U)); big = np.abs(want) > 0.2 * np.abs(want).max()
        out.append(np.abs(got[big] / want[big] - 1).max())
    print("width squared %5.1f: largest gap %s; gap x width squared %s" % (w2, np.round(out, 4), np.round(np.array(out) * w2, 2)))
