"""run2346: the 8 Dec balance with each frequency of the day carried by its own turn per step (no mu put in)."""
import itertools, json, sys
import numpy as np
from physics.machine.tick import bits
from physics.nuclei.force import exchange as nf

P, N = list(nf.protons()), list(nf.neutrons())
ROOTS = P + N; isP = np.array([1] * len(P) + [0] * len(N))
V = np.array([bits(r) for r in ROOTS], float)
assert np.allclose((V * V).sum(1), 15)
Fv = np.fft.fft(V, axis=1)
KS = sorted({min(k, 30 - k) for k in range(30) if np.abs(Fv[:, k]).max() > 1e-9})
print("frequencies present (k of 30):", KS)
# overlap matrices by frequency class
OV = {}
for k in KS:
    ks = {k, (30 - k) % 30}
    OV[k] = sum(np.real(np.outer(Fv[:, q], Fv[:, q].conj())) for q in ks) / 30
assert np.allclose(sum(OV.values()), V @ V.T)
for k in KS:
    print(f"  k={k:2d}: self {OV[k][0,0]:.3f}; p-p {OV[k][0,1]:.3f}..{OV[k][:10,:10][~np.eye(10,dtype=bool)].min():.3f}"
          f"; values over all pairs {sorted(set(np.round(OV[k][~np.eye(20,dtype=bool)],4)))}")

L = 144
kk = 2 * np.pi * np.arange(L) / L; cc = np.cos(kk)
cx, cy, cz = cc[:, None, None], cc[None, :, None], cc[None, None, :]
lam = (cx * cy + cy * cz + cz * cx) / 3
d = 1 - lam; sing = d < 1e-12
F0 = np.fft.ifftn(np.where(sing, 0, 1 / np.where(sing, 1, d))).real
g0 = 1.3446611832; g = g0 - (F0[0, 0, 0] - F0)
KER = {}
for k in KS:
    if k == 0:
        KER[k] = g / g0
    else:
        w = 2 * np.pi * k / 30
        Kc = np.fft.ifftn(1 / (1 - np.exp(1j * w) * lam))
        KER[k] = Kc.real / Kc.real[0, 0, 0]
for k in KS:
    K = KER[k]
    print(f"  kernel k={k:2d}: K(0)=1, first neighbour {K[1,1,0]:+.4f}, second {K[2,0,0]:+.4f}, third {K[2,1,1]:+.4f}, far (8,8,0) {K[8,8,0]:+.4f}")

def D(sites, s):
    o = np.array(sites); dif = np.abs(o[:, None, :] - o[None, :, :]) % L
    s = np.array(s); tot = 0.0; parts = {}
    for k in KS:
        Km = KER[k][dif[..., 0], dif[..., 1], dif[..., 2]]
        v = float((OV[k][np.ix_(s, s)] * Km).sum()); parts[k] = v; tot += v
    return tot, parts

T = [(0, 0, 0), (1, 1, 0), (1, 0, 1), (0, 1, 1)]
meas = {"deuteron": 2.224, "triton": 8.482, "helium-3": 7.718, "helium-4": 28.296}
U = 1.345
out = {"light": {}}
print("--- the four lightest, one nucleon root a pixel, exhaustive over roots (gain = 15 A - D, counts)")
for name, k, Z in (("deuteron", 2, 1), ("triton", 3, 1), ("helium-3", 3, 2), ("helium-4", 4, 2)):
    best = None
    for s in itertools.product(range(20), repeat=k):
        if isP[list(s)].sum() != Z: continue
        t, parts = D(T[:k], s)
        if best is None or t < best[0]: best = (t, parts, s)
    gain = 15 * k - best[0]
    loss = {kk_: round(-(v - sum(OV[kk_][i, i] for i in best[2])), 3) for kk_, v in best[1].items()}
    print(f"  {name:9s}: gain {gain:7.3f}   by frequency (gain) {loss}   measured {meas[name]/U:6.2f} counts")
    out["light"][name] = {"gain": gain, "by_k": loss, "measured_counts": meas[name] / U}

pts = [p for p in itertools.product(range(-6, 7), repeat=3) if sum(p) % 2 == 0]
def round_(n):
    return sorted(pts, key=lambda p: (sum(x * x for x in p), p))[:n]
rng = np.random.default_rng(5)
def lowest(sites, starts=20):
    o = np.array(sites); dif = np.abs(o[:, None, :] - o[None, :, :]) % L
    Km = {k: KER[k][dif[..., 0], dif[..., 1], dif[..., 2]] for k in KS}
    n = len(sites); best = (1e18, None)
    for _ in range(starts):
        s = rng.integers(20, size=n)
        for sweep in range(80):
            ch = False
            for x in rng.permutation(n):
                e = np.zeros(20)
                for k in KS:
                    w = Km[k][x].copy(); w[x] = 0
                    e += 2 * OV[k][:, s] @ w
                t = int(np.argmin(e))
                if e[t] < e[s[x]] - 1e-10: s[x] = t; ch = True
            if not ch: break
        tot = sum(float((OV[k][np.ix_(s, s)] * Km[k]).sum()) for k in KS)
        if tot < best[0]: best = (tot, s.copy())
    return best
print("--- round clusters, roots free (lowest by sweeps, not proven lowest)")
out["clusters"] = []
for n in (2, 4, 6, 8, 10, 12, 16, 20, 28, 36, 44, 56):
    tot, s = lowest(round_(n))
    z = int(isP[s].sum())
    print(f"  A={n:3d}: gain/nucleon {(15*n - tot)/n:7.3f} counts ({(15*n-tot)/n*U:6.2f} MeV), protons chosen {z}")
    out["clusters"].append({"A": n, "gain_per_nucleon": (15 * n - tot) / n, "Z": z})
json.dump(out, open("sims/run2346/results.json", "w"), indent=1)
