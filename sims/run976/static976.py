"""Run 976: static field of the walk-carried wave (run 949's rule squared): sum_i sin^2(k_i) phi_k = s_k.
Unit point source at the origin, periodic N^3, the eight zero modes removed (they are constants per parity class).
Fit phi(r) = A/(4 pi r) + B + C r^2 on the axis and on the body diagonal; read off-sublattice sites."""
import time, json
import numpy as np
out = {}
for N in (128, 256):
    t0 = time.time()
    k = 2 * np.pi * np.fft.fftfreq(N)
    kz = 2 * np.pi * np.fft.rfftfreq(N)
    S = (np.sin(k) ** 2)[:, None, None] + (np.sin(k) ** 2)[None, :, None] + (np.sin(kz) ** 2)[None, None, :]
    zero = S < 1e-12
    inv = np.where(zero, 0.0, 1.0 / np.where(zero, 1.0, S))
    phi = np.fft.irfftn(inv, s=(N, N, N))                 # unit source at 0: s_k = 1
    res = {"N": N, "zero_modes": int(zero.sum()), "seconds": None}
    # off-sublattice: any site with an odd coordinate
    odd = [phi[1, 0, 0], phi[1, 1, 0], phi[1, 1, 1], phi[3, 2, 0], phi[8, 1, 0], phi[9, 9, 9]]
    res["off_sublattice_max_abs"] = float(np.max(np.abs(odd)))
    mask = np.ones((N, N, N), bool); mask[::2, ::2, ::2] = False
    res["off_sublattice_max_abs_all"] = float(np.abs(phi[mask]).max())
    def fit(rs, vals, tag):
        r = np.array(rs, float); v = np.array(vals)
        M = np.stack([1 / (4 * np.pi * r), np.ones_like(r), r ** 2], axis=1)
        A, B, C = np.linalg.lstsq(M, v, rcond=None)[0]
        res[f"A_{tag}"] = float(A); res[f"B_{tag}"] = float(B)
        res[f"raw_4pir_phi_{tag}"] = {int(x): float(4 * np.pi * x * y) for x, y in zip(r, v)}
    js = list(range(8, N // 4 + 1, 2))
    fit(js, [phi[j, 0, 0] for j in js], "axis")
    jd = list(range(6, N // 6 + 1, 2))
    fit([j * np.sqrt(3) for j in jd], [phi[j, j, j] for j in jd], "diag")
    # 2x2x2 block mean around the on-axis site, relative to 1/(4 pi r) with the same fit
    blk = lambda j: phi[j:j + 2, 0:2, 0:2].mean()
    r = np.array(js, float) + 0.5
    v = np.array([blk(j) for j in js])
    rr = np.sqrt((r) ** 2 + 0.5)                           # block centre (j+.5, .5, .5)
    M = np.stack([1 / (4 * np.pi * rr), np.ones_like(rr), rr ** 2], axis=1)
    res["A_block_mean"] = float(np.linalg.lstsq(M, v, rcond=None)[0][0])
    res["seconds"] = time.time() - t0
    out[N] = res
    print(N, {k_: (round(v_, 6) if isinstance(v_, float) else v_) for k_, v_ in res.items() if not k_.startswith("raw")}, flush=True)
json.dump(out, open("static976.json", "w"), indent=1)
