"""Quick verification of 2D BCC scattering (Grover) walk and H_BCC_2D band counts (q odd vs q even)."""
import json
import numpy as np
from lib_bcc_mag import _bloch_phase

def H_bcc_2d(p, q, K1, K2_2d):
    beta = np.pi * p / q
    H = np.zeros((q, q), dtype=complex)
    for m_src in range(q):
        X0, Y0 = 2 * m_src, 0
        for sx in (-1, 1):
            for sy in (-1, 1):
                X1, Y1 = X0 + sx, Y0 + sy
                r2 = Y1
                diff = (X1 - Y1) // 2
                m_dst = diff % q
                r1 = (diff - m_dst) // q
                geom = beta * (r2 * (r2 + 1) // 2)
                bloch_ph = np.exp(1j * (K1 * r1 + K2_2d * r2 + geom))
                link_ph = np.exp(1j * beta * (X0 + 0.5 * sx) * sy)
                H[m_dst, m_src] += np.conj(bloch_ph) * link_ph
    return H / 4.0

out = {}
for q in [2, 3, 4, 5, 6, 8, 12]:
    nk = 48 if q <= 6 else 32
    k1s = np.linspace(0, 2 * np.pi, nk, endpoint=False)
    k2s = np.linspace(0, 2 * np.pi, nk, endpoint=False)
    Es = np.array([np.sort(np.linalg.eigvalsh(H_bcc_2d(1, q, K1, K2))) for K1 in k1s for K2 in k2s])
    mins, maxs = Es.min(axis=0), Es.max(axis=0)
    gaps = [round(float(mins[j+1] - maxs[j]), 6) for j in range(q - 1)]
    n_bands = 1 + sum(1 for g in gaps if g > 1e-4)
    out[f"1/{q}"] = {"q": q, "n_gapped_bands": n_bands, "gaps": gaps}
    print(f"H_BCC_2D 1/{q:2d} ({'even' if q%2==0 else 'odd '}): {n_bands:2d}/{q:2d} bands, gaps={gaps}")

with open("<local-path>", "w") as f:
    json.dump(out, f, indent=2)
