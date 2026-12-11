"""Run 1060, fourth part: the adopted step in one dimension; amounts per step and per pair of steps."""
import os, sys, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "run1023"))
sys.argv = [sys.argv[0]]
import adopted1023 as A
n, m, T = 4096, 0.2, 64
RES = {}

def step1s(R, L, V, sg):
    u = V / 2; mu = m * (1 + u) ** 2; c = np.minimum(A.cl(V), 1.0); sn = np.sqrt(1 - c * c)
    o1 = 2 * np.real(np.conj(R) * L); R, L = A.flip_x(R, L, mu / 2)
    od = 2 * np.imag(np.conj(R) * L); R, L = A.flip_y(R, L, sg * np.arccos(c))
    o2 = 2 * np.real(np.conj(R) * L); R, L = A.flip_x(R, L, mu / 2)
    smooth = -m * (1 + u) * (o1 + o2) / 2; sharp = sg * A.dcl(V) * od / sn
    return np.roll(R, 1), np.roll(L, -1), smooth, sharp

neg = lambda x: float(-x[x < 0].sum() / x.sum())
for p0 in (0.0, 0.3):
    for width in (20.0, 40.0):
        for U0 in (1e-2, 1e-3, 1e-4, 1e-5, 1e-6):
            R, L = A.packet1(m, U0, p0, n // 2, n, width); V = np.full(n, U0); S = []; Sh = []
            for t in range(T):
                R, L, sm, sh = step1s(R, L, V, 1 if t % 2 == 0 else -1); S.append(sm + sh); Sh.append(sh)
            S = np.array(S); Sh = np.array(Sh)
            per_step = np.mean([neg(S[t]) for t in range(T)])
            pair = np.mean([neg(S[t] + S[t + 1]) for t in range(0, T, 2)])
            pair_odd = np.mean([neg(S[t] + S[t + 1]) for t in range(1, T - 1, 2)])
            sharp_step = np.abs(Sh).sum(axis=1).mean() / S.sum(axis=1).mean()
            sharp_pair = np.mean([np.abs(Sh[t] + Sh[t + 1]).sum() for t in range(0, T, 2)]) / (2 * S.sum(axis=1).mean())
            RES[f"{p0}_{width}_{U0}"] = (float(per_step), float(pair), float(pair_odd), float(sharp_step), float(sharp_pair))
            print("p %.1f width %2.0f field %g: negative share per step %.3e, per pair %.3e (other pairing %.3e); sharp term over total: per step %.3e, per pair %.3e"
                  % (p0, width, U0, per_step, pair, pair_odd, sharp_step, sharp_pair), flush=True)
json.dump(RES, open(os.path.join(HERE, "res_pair.json"), "w"), indent=1)
