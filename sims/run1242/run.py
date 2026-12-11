"""Run 1242. Two bodies in space fall towards each other in the field they write, the field in time.  See lab_notes.md.
The four-link net (diamond), the plain net rule (the turn follows the clock, m*N), no two-angle step, no fixed centre.
Each writes its amount times its density over the ruler, (1+u)^2 (STA-071, the form at rest)."""
import sys, numpy as np
sys.path.insert(0, 'sims/run1224'); from netlib import *
tetra = [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
def four(L):
    g = np.stack(np.meshgrid(*[np.arange(L)] * 3, indexing='ij'), -1).reshape(-1, 3); a = g[((g % 2).sum(1) == 0) & (g.sum(1) % 4 == 0)]; b = (a + 1) % L
    pts = np.concatenate([a, b]); idx = {tuple(p): i for i, p in enumerate(pts)}; A = {tuple(p) for p in a}; src, dst = [], []
    for i, p in enumerate(pts):
        for s in (tetra if tuple(p) in A else [tuple(-np.array(s)) for s in tetra]): src.append(i); dst.append(idx[tuple((p + np.array(s)) % L)])
    return pts.astype(float), float(L), np.array(src), np.array(dst)
L = int(sys.argv[1]) if len(sys.argv) > 1 else 80; T = int(sys.argv[2]) if len(sys.argv) > 2 else 240
m, wdt, D, nA, nB, U0 = 1.0, 5.0, 20.0, 3.0, 1.0, 0.03
net = Net(*four(L), 1.0); mid = np.array([L / 2] * 3); d = net.rel(mid)
xA0 = mid + np.array([-D / 4, 0, 0]); xB0 = mid + np.array([3 * D / 4, 0, 0])            # centre of weight at the middle
fA = net.packet(xA0, wdt); fB = net.packet(xB0, wdt); rA, rB = net.density(fA), net.density(fB)
u1, _ = net.rest_field(nA * rA); S = U0 / (u1 * rB).sum()                                # the heavy one's field at the light one: U0
def settle(src_of):
    u = np.zeros(net.P)
    for it in range(80):
        un, _ = net.rest_field(src_of(u)); dd = np.abs(un - u).max(); u = 0.5 * (u + un)
        if dd < 1e-11: break
    return u
pos = lambda rho: (rho[:, None] * d).sum(0)[0]
print(f"four links, box {L}, {net.P} places; amounts {nA:.0f} and {nB:.0f}, width {wdt:.0f}, {D:.0f} apart, turn {m}; the heavy one's field at the light one {U0}")
# control: the light one alone in the heavy one's field, laid down and held
uA = settle(lambda u: S * nA * rA / (1 + u) ** 2); th = m * clock(uA); f = fB.copy(); ctl = [pos(net.density(f))]
for t in range(T): f = net.step_body(f, th); ctl.append(pos(net.density(f)))
# together: both move, both write, the field in time
u = settle(lambda u: S * (nA * rA + nB * rB) / (1 + u) ** 2); up = u.copy(); XA, XB, W = [pos(rA)], [pos(rB)], []
print(f"   field at the heavy one {(u * rA).sum():.4f}, at the light one {(u * rB).sum():.4f}")
for t in range(T):
    th = m * clock(u); fA = net.step_body(fA, th); fB = net.step_body(fB, th); rA, rB = net.density(fA), net.density(fB)
    s = S * (nA * rA + nB * rB) / (1 + u) ** 2; c0 = (net.q * s).sum() / net.q.sum(); u, up = 2 * net.mean_nb(u) - up + 2 * (s - c0), u
    XA.append(pos(rA)); XB.append(pos(rB)); W.append(s.sum())
    if not np.isfinite(u).all(): print("   the field ran away at tick", t); break
XA, XB, ctl = np.array(XA), np.array(XB), np.array(ctl)
print("   tick   heavy moved   light moved   light/heavy   apart    centre of weight moved   light alone in the held field moved   together/alone   written (start = 1)")
for t in range(T // 8, T + 1, T // 8):
    a, b = XA[t] - XA[0], XB[t] - XB[0]; cw = (nA * a + nB * b) / (nA + nB)
    print(f"  {t:5d}   {a:+9.4f}     {b:+9.4f}     {-b / a:7.3f}     {XB[t] - XA[t]:6.2f}      {cw:+9.5f}                {ctl[t] - ctl[0]:+9.4f}                    {b / (ctl[t] - ctl[0]):6.3f}          {W[t - 1] / W[0]:.4f}")
print(f"largest field at the end {u.max():.4f}, lowest {u.min():.4f}")
