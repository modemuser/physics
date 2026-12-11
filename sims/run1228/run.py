"""Run 1228. Nets alike at every place: the same tests as on the random net.  See lab_notes.md."""
import sys, numpy as np, itertools
sys.path.insert(0, 'sims/run1224'); from netlib import *
def crystal(points, steps_of, L):
    pts = np.array(points); idx = {tuple(p): i for i, p in enumerate(pts)}
    src, dst = [], []
    for i, p in enumerate(pts):
        for s in steps_of(p):
            src.append(i); dst.append(idx[tuple((p + np.array(s)) % L)])
    return pts.astype(float), float(L), np.array(src), np.array(dst)
def grid(L): return np.stack(np.meshgrid(*[np.arange(L)] * 3, indexing='ij'), -1).reshape(-1, 3)
axes = [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
corners = [(a,b,c) for a in (1,-1) for b in (1,-1) for c in (1,-1)]
faces = [s for s in itertools.product((-1,0,1), repeat=3) if sum(abs(x) for x in s) == 2]
tetra = [(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
def six(L):    return crystal(grid(L), lambda p: axes, L)
def eight(L):  g = grid(L); return crystal(g[(g % 2).sum(1) % 3 == 0], lambda p: corners, L)      # all even or all odd
def twelve(L): g = grid(L); return crystal(g[g.sum(1) % 2 == 0], lambda p: faces, L)
def four(L):
    g = grid(L); a = g[((g % 2).sum(1) == 0) & (g.sum(1) % 4 == 0)]; b = (a + 1) % L
    A = {tuple(p) for p in a}
    return crystal(np.concatenate([a, b]), lambda p: tetra if tuple(p) in A else [tuple(-np.array(s)) for s in tetra], L)
def tests(name, net4, w=5.0, r0=16.0, m=1.0):
    pos, L, src, dst = net4
    step = pos[dst] - pos[src]; step -= L * np.round(step / L); c = np.sqrt((step[:, 0] ** 2).mean())
    net = Net(pos, L, src, dst, c); mid = np.array([L / 2] * 3); h = net.nearest(mid); hp = net.pos[h]; d = net.rel(hp); r = np.sqrt((d ** 2).sum(1))
    print(f"\n{name}: {net.P} places, {net.q.mean():.0f} links a place, box {L:.0f}, wave speed from the links {c:.4f}")
    # a wave: how round
    f = np.exp(-r ** 2 / (2 * 3.0 ** 2))[net.src] / 2; T = int(0.3 * L / c)
    for t in range(T):
        S = np.bincount(net.dst, weights=f, minlength=net.P); f = (2 / net.q[net.src]) * S[net.src] - f[net.rev]
    e = np.bincount(net.dst, weights=f * f, minlength=net.P)
    print(f"   wave after {T} ticks: roundness {(e * (d ** 4).sum(1)).sum() / (e * r ** 4).sum():.4f}  (a round shell: 0.6000);  mean distance over ticks {np.sqrt((e * r * r).sum() / e.sum()) / T:.3f}")
    # a push
    k = 2 * np.pi * 2 / L; f = net.packet(hp, w) * np.exp(1j * k * d[:, 0])[net.src]; th = np.full(net.P, m)
    xs = [(net.density(f)[:, None] * d).sum(0)]; Tp = int(min(100, 0.25 * L / (c * c * k / np.tan(m) + 1e-9) , 0.22 * L / (c * c / (2 * w * np.tan(m)))))
    for t in range(Tp): f = net.step_body(f, th); xs.append((net.density(f)[:, None] * d).sum(0))
    q4 = Tp // 4; sp = [(xs[(i + 1) * q4][0] - xs[i * q4][0]) / q4 for i in range(4)]
    print(f"   push, {Tp} ticks in four stretches: speed as a share of the first: " + "  ".join(f"{v / sp[0]:.3f}" for v in sp) + f";  first speed over c^2 k cot m: {sp[0] / (c * c * k / np.tan(m)):.3f}")
    # a fall in a heavy body's laid-down field
    s = np.zeros(net.P); s[h] = 1.0; u1, _ = net.rest_field(s); S = 0.012 / u1[np.abs(r - r0) < 0.7].mean()
    u = S * u1; N = clock(u); th = m * N
    edr = np.arange(0.5, r0 + 12, 1.0); mr = 0.5 * (edr[1:] + edr[:-1])
    pr = np.array([N[(r >= a) & (r < b)].mean() if ((r >= a) & (r < b)).any() else np.nan for a, b in zip(edr[:-1], edr[1:])]); ok = ~np.isnan(pr)
    Nr = lambda x: np.interp(x, mr[ok], pr[ok])
    f = net.packet(hp + np.array([r0, 0, 0]), w); xs = [(net.density(f)[:, None] * d).sum(0)]; N0 = Nr(np.linalg.norm(xs[0]))
    Tf = int(60 / c); ev = Tf // 6; out = []
    for t in range(1, Tf + 1):
        f = net.step_body(f, th); xs.append((net.density(f)[:, None] * d).sum(0))
        if t % ev == 0:
            v = -(np.linalg.norm(xs[t]) - np.linalg.norm(xs[t - ev])) / ev; rm = 0.5 * (np.linalg.norm(xs[t]) + np.linalg.norm(xs[t - ev]))
            out.append(v / (c * np.sqrt(max(1e-30, 1 - np.sin(m * Nr(rm)) ** 2 / np.sin(m * N0) ** 2))))
    sel = np.abs(r - 12) < 0.5; sel2 = np.abs(r - 13) < 0.5
    print(f"   fall, {Tf} ticks in six stretches: speed over law: " + "  ".join(f"{x:.3f}" for x in out) + f";  off the line {np.hypot(*xs[-1][1:]):.4f}")
    print(f"   the heavy body's field at distance 12: spread over slope {u[sel].std() / (u[sel].mean() - u[sel2].mean()):.2f}")
    # a lone body with its own field in time
    f = net.packet(hp, w); rho = net.density(f); s = S * rho; u, c0 = net.rest_field(s); up = u.copy(); x0 = (rho[:, None] * d).sum(0)
    for t in range(Tf):
        f = net.step_body(f, m * clock(u)); rho = net.density(f); s = S * rho; c0 = (net.q * s).sum() / net.q.sum()
        u, up = 2 * net.mean_nb(u) - up + 2 * (s - c0), u
    print(f"   lone body with its own field, {Tf} ticks: moved {np.linalg.norm((rho[:, None] * d).sum(0) - x0):.5f}")
tests('six links (plain cubic)', six(56))
tests('eight links (body-centred)', eight(56))
tests('twelve links (face-centred)', twelve(56))
tests('four links (diamond)', four(56))
