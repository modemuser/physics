"""Run 1222. Does anything travel on a net that is not a lattice?
The scattering rule on any net: an amount sits on a link going one way and reaches the link's far place in
one tick; at a place with q links, sent out on a link = (2/q) * (sum of what came in) - (what came in on it).
Nets: 'lattice' = the body-centred one (8 links a place);
      'liquid'  = places thrown at random (one a unit volume), each linked to its 7 nearest, links made two-way.
The dynamics uses only the links.  Positions are used ONLY to measure how far things got.
A lump of width w is put in at rest (every link out of a place carries the same) and let go.
Measured: R(t)^2 = mean squared distance of the squares of the amounts from the middle; the power p in
R^2 - R0^2 ~ t^p over the last ticks (2 = travels, 1 = smears); how alike the three directions are;
the sum of squares."""
import numpy as np
from scipy.spatial import cKDTree
rng = np.random.default_rng(1)
def lattice(n):
    g = np.stack(np.meshgrid(*[np.arange(n)] * 3, indexing='ij'), -1).reshape(-1, 3)
    pos = np.concatenate([2 * g, 2 * g + 1]).astype(float); L = 2.0 * n
    idx = {tuple(p): i for i, p in enumerate(pos.astype(int))}
    src, dst = [], []
    for i, p in enumerate(pos.astype(int)):
        for s in [(a, b, c) for a in (1, -1) for b in (1, -1) for c in (1, -1)]:
            src.append(i); dst.append(idx[tuple((p + s) % int(L))])
    return pos, L, np.array(src), np.array(dst)
def liquid(n, k=7):
    L = float(n); pos = rng.random((n ** 3, 3)) * L
    _, nb = cKDTree(pos, boxsize=L).query(pos, k + 1)
    pairs = set()
    for i in range(len(pos)):
        for j in nb[i, 1:]:
            pairs.add((i, int(j))); pairs.add((int(j), i))
    a = np.array(sorted(pairs)); return pos, L, a[:, 0], a[:, 1]
def run(name, pos, L, src, dst, w, T):
    P = len(pos); key = src.astype(np.int64) * P + dst
    order = np.argsort(key); rev = order[np.searchsorted(key[order], dst.astype(np.int64) * P + src)]
    q = np.bincount(dst, minlength=P).astype(float)
    d = pos - L / 2; d -= L * np.round(d / L); r2 = (d ** 2).sum(1)
    f = np.exp(-r2 / (2 * w * w))[src] / 2
    out = []
    for t in range(T + 1):
        e = np.bincount(dst, weights=f * f, minlength=P)
        tot = e.sum(); R2 = (e * r2).sum() / tot; ax = [(e * d[:, i] ** 2).sum() / tot for i in range(3)]
        out.append((t, tot, R2, ax))
        S = np.bincount(dst, weights=f, minlength=P)
        f = (2 / q[src]) * S[src] - f[rev]
    R0 = out[0][2]; t1, t2 = T // 2, T
    p = np.log((out[t2][2] - R0) / (out[t1][2] - R0)) / np.log(t2 / t1)
    ax = np.array(out[T][3]) - np.array(out[0][3])
    print(f"{name:8s} w={w:4.1f}  links a place {q.mean():5.2f}  sum of squares kept to {abs(out[T][1] / out[0][1] - 1):.1e}  "
          f"power {p:4.2f}  speed sqrt((R^2-R0^2))/t at the end {np.sqrt(out[T][2] - R0) / T:.3f}  "
          f"three directions alike to {(ax.max() - ax.min()) / ax.mean():.3f}")
T = 14
lat = lattice(20); liq = liquid(36)
print(f"lattice: {len(lat[0])} places, box {lat[1]:.0f};  liquid: {len(liq[0])} places, box {liq[1]:.0f};  {T} ticks")
for w in (1.0, 2.0, 4.0):
    run('lattice', *lat, w, T); run('liquid', *liq, w, T)
