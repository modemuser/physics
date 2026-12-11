"""Run 1243. As run 1242, with the exact writing: the slope of the tick in the turn, read against the tick (WAL-085).  See lab_notes.md.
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
def written(f, th):
    # what goes with the turn at each place: -Im sum over the links out of it of conj(out) * d(out)/d(turn)
    S = np.bincount(net.dst, weights=f.real, minlength=net.P) + 1j * np.bincount(net.dst, weights=f.imag, minlength=net.P)
    out = (2 * np.cos(th)[net.src] / net.q[net.src]) * S[net.src] - np.exp(1j * th)[net.src] * f[net.rev]
    dout = -(2 * np.sin(th)[net.src] / net.q[net.src]) * S[net.src] - 1j * np.exp(1j * th)[net.src] * f[net.rev]
    g = -np.bincount(net.src, weights=(out.conj() * dout).imag, minlength=net.P); return g / (np.abs(f) ** 2).sum()
pos = lambda rho: (rho[:, None] * d).sum(0)[0]
print(f"four links, box {L}, {net.P} places; amounts {nA:.0f} and {nB:.0f}, width {wdt:.0f}, {D:.0f} apart, turn {m}; the heavy one's field at the light one {U0}")
# control: the light one alone in the heavy one's field, laid down and held
uA = settle(lambda u: S * nA * rA / (1 + u) ** 2); th = m * clock(uA); f = fB.copy(); ctl = [pos(net.density(f))]
for t in range(T): f = net.step_body(f, th); ctl.append(pos(net.density(f)))
def together(exact):
    global fA, fB
    fA = net.packet(xA0, wdt); fB = net.packet(xB0, wdt); rA, rB = net.density(fA), net.density(fB); th0 = np.full(net.P, m)
    wr = (lambda f, th, rho: written(f, th)) if exact else (lambda f, th, rho: rho)
    u = np.zeros(net.P)
    for it in range(80):
        th = m * clock(u); un, _ = net.rest_field(S * (nA * wr(fA, th, rA) + nB * wr(fB, th, rB)) / (1 + u) ** 2); dd = np.abs(un - u).max(); u = 0.5 * (u + un)
        if dd < 1e-11: break
    up = u.copy(); XA, XB, W, low = [pos(rA)], [pos(rB)], [], 0.0
    for t in range(T):
        th = m * clock(u); s = S * (nA * wr(fA, th, rA) + nB * wr(fB, th, rB)) / (1 + u) ** 2; low = min(low, (s / S).min())
        fA = net.step_body(fA, th); fB = net.step_body(fB, th); rA, rB = net.density(fA), net.density(fB)
        c0 = (net.q * s).sum() / net.q.sum(); u, up = 2 * net.mean_nb(u) - up + 2 * (s - c0), u
        XA.append(pos(rA)); XB.append(pos(rB)); W.append(s.sum())
        if not np.isfinite(u).all(): print("   the field ran away at tick", t); break
    return np.array(XA), np.array(XB), np.array(W), low, u
ctl = np.array(ctl)
for exact in (False, True):
    XA, XB, W, low, u = together(exact)
    print("\n" + ("the exact writing (slope of the tick in the turn)" if exact else "the writing of run 1242 (density, the form at rest)") + f";  lowest amount written at any place, as a share of one body: {low:+.2e}")
    print("   tick   heavy moved   light moved   light/heavy   apart    centre of weight moved   as a share of the light one's move   together/alone   written (start = 1)")
    for t in range(T // 8, T + 1, T // 8):
        a, b = XA[t] - XA[0], XB[t] - XB[0]; cw = (nA * a + nB * b) / (nA + nB)
        print(f"  {t:5d}   {a:+9.4f}     {b:+9.4f}     {-b / a:7.3f}     {XB[t] - XA[t]:6.2f}      {cw:+9.5f}                 {100 * abs(cw / b):6.2f}%                  {b / (ctl[t] - ctl[0]):6.3f}          {W[t - 1] / W[0]:.4f}")
    print(f"   largest field at the end {u.max():.4f}, lowest {u.min():.4f}")
