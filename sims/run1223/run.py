"""Run 1223. A body falling on a net that is not a lattice.
The body's rule on any net (`MassOnNet.turned`): complex amounts on links, one link a tick; at a place with
q links and turn th: sent out on a link = (2 cos th / q)(sum of what came in) - e^{i th}(what came in on it).
The turn follows the clock: th = m * N(place).  The clock's slope is PUT IN: N = 1 - s * (x - middle).
Nets as in run 1222: the body-centred lattice, and a liquid net (places at random, 7 nearest, two-way).
A packet at rest (all links out of a place alike, bell of width w) is let go.
Law (run 1210, `walk_fall`): speed = c * sqrt(1 - sin^2(m N)/sin^2(m N0)), c the net's own wave speed,
c^2 = the mean over links of (the link's step along x)^2."""
import numpy as np
src_code = open('sims/run1222/run.py').read().split("\ndef run(")[0]; exec(src_code)
def fall(name, pos, L, src, dst, m, s, w, T, every):
    P = len(pos); key = src.astype(np.int64) * P + dst
    order = np.argsort(key); rev = order[np.searchsorted(key[order], dst.astype(np.int64) * P + src)]
    q = np.bincount(dst, minlength=P).astype(float)
    d = pos - L / 2; d -= L * np.round(d / L)
    step = pos[dst] - pos[src]; step -= L * np.round(step / L)
    c = np.sqrt((step[:, 0] ** 2).mean()); cyz = np.sqrt((step[:, 1] ** 2).mean()), np.sqrt((step[:, 2] ** 2).mean())
    N = 1 - s * d[:, 0]; th = m * N
    ct, ph = np.cos(th), np.exp(1j * th)
    f = (np.exp(-(d ** 2).sum(1) / (4 * w * w))[src]).astype(complex)
    def mean(f):
        e = np.bincount(dst, weights=np.abs(f) ** 2, minlength=P); tot = e.sum()
        return tot, (e[:, None] * d).sum(0) / tot
    tot0, x0 = mean(f); xs = [x0]; N0 = 1 - s * x0[0]
    print(f"{name}: {P} places, {q.mean():.2f} links a place, wave speed {c:.4f} (across: {cyz[0]:.4f}, {cyz[1]:.4f}), m={m}, slope {s}, width {w}")
    print("   tick   fallen    speed    law's speed   speed/law   sideways drift   sum of squares")
    for t in range(1, T + 1):
        Sr = np.bincount(dst, weights=f.real, minlength=P) + 1j * np.bincount(dst, weights=f.imag, minlength=P)
        f = (2 * ct[src] / q[src]) * Sr[src] - ph[src] * f[rev]
        tot, x = mean(f); xs.append(x)
        if t % every == 0:
            v = (xs[t][0] - xs[t - every][0]) / every
            xm = 0.5 * (xs[t][0] + xs[t - every][0]); Nm = 1 - s * xm
            law = c * np.sqrt(max(0.0, 1 - np.sin(m * Nm) ** 2 / np.sin(m * N0) ** 2))
            print(f"   {t:4d}  {x[0] - x0[0]:7.3f}  {v:8.5f}   {law:8.5f}     {v / law if law > 0 else float('nan'):6.3f}     {np.hypot(x[1] - x0[1], x[2] - x0[2]):8.4f}       {tot / tot0 - 1:+.1e}")
fall('lattice', *lattice(32), 1.0, 2e-3, 8.0, 60, 10)
fall('liquid', *liquid(56), 1.0, 6e-3, 6.0, 100, 20)
