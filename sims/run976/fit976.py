"""Run 976, refit: add the 1/r^3 lattice term; block mean referred to the on-sublattice site."""
import json, numpy as np
out = {}
for N in (256, 384):
    k = 2 * np.pi * np.fft.fftfreq(N); kz = 2 * np.pi * np.fft.rfftfreq(N)
    S = (np.sin(k) ** 2)[:, None, None] + (np.sin(k) ** 2)[None, :, None] + (np.sin(kz) ** 2)[None, None, :]
    zero = S < 1e-12
    phi = np.fft.irfftn(np.where(zero, 0.0, 1.0 / np.where(zero, 1.0, S)), s=(N, N, N), axes=(0, 1, 2))
    def fit(r, v):
        r = np.array(r, float); v = np.array(v)
        M = np.stack([1 / (4 * np.pi * r), np.ones_like(r), r ** 2, 1 / r ** 3], axis=1)
        return float(np.linalg.lstsq(M, v, rcond=None)[0][0])
    js = list(range(12, N // 4 + 1, 2)); jd = list(range(8, N // 6 + 1, 2)); jf = list(range(10, N // 5 + 1, 2))
    res = dict(A_axis=fit(js, [phi[j, 0, 0] for j in js]),
               A_face=fit([j * np.sqrt(2) for j in jf], [phi[j, j, 0] for j in jf]),
               A_diag=fit([j * np.sqrt(3) for j in jd], [phi[j, j, j] for j in jd]),
               A_block=fit(js, [phi[j:j + 2, 0:2, 0:2].mean() for j in js]),
               off_max=float(np.abs(phi[1::2]).max()))
    out[N] = res; print(N, {a: round(b, 5) for a, b in res.items()}, flush=True)
json.dump(out, open("fit976.json", "w"), indent=1)
