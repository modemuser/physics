"""Run 1222, second look: where is the front?  Same nets and rule as run.py.
For each tick: the radius inside which half, and nine tenths, of the squares of the amounts lie (r50, r90),
and the same for the squares of the field at the places, U = (2/q) * sum of what comes in.
Travelling: these radii grow by the same step every tick.  Smearing: they grow as the root of the ticks."""
import numpy as np
src_code = open('sims/run1222/run.py').read().split("\ndef run(")[0]; exec(src_code)
def front(name, pos, L, src, dst, w, T, show):
    P = len(pos); key = src.astype(np.int64) * P + dst
    order = np.argsort(key); rev = order[np.searchsorted(key[order], dst.astype(np.int64) * P + src)]
    q = np.bincount(dst, minlength=P).astype(float)
    d = pos - L / 2; d -= L * np.round(d / L); r = np.sqrt((d ** 2).sum(1)); o = np.argsort(r); rs = r[o]
    f = np.exp(-r ** 2 / (2 * w * w))[src] / 2
    def rad(wt, frac):
        c = np.cumsum(wt[o]); return rs[np.searchsorted(c, frac * c[-1])]
    rows = []
    for t in range(T + 1):
        S = np.bincount(dst, weights=f, minlength=P)
        if t in show:
            e = np.bincount(dst, weights=f * f, minlength=P); U2 = (2 * S / q) ** 2
            rows.append((t, rad(e, .5), rad(e, .9), rad(U2, .5), rad(U2, .9), (U2).sum()))
        f = (2 / q[src]) * S[src] - f[rev]
    print(f"{name}, lump of width {w}:   tick   r50(amounts) r90(amounts)   r50(field) r90(field)   sum of field squared")
    for t, a, b, c_, d_, u in rows: print(f"                         {t:4d}   {a:8.2f}    {b:8.2f}      {c_:8.2f}  {d_:8.2f}     {u:10.3f}")
    (t1, _, b1, _, d1, _), (t2, _, b2, _, d2, _) = rows[len(rows) // 2], rows[-1]
    print(f"      r90 grows as ticks to the power: amounts {np.log(b2 / b1) / np.log(t2 / t1):.2f}, field {np.log(d2 / d1) / np.log(t2 / t1):.2f}\n")
show = (0, 4, 8, 12, 16, 20, 24)
lat = lattice(32); liq = liquid(56)
for w in (2.0, 4.0):
    front('lattice', *lat, w, 24, show); front('liquid', *liq, w, 24, show)
