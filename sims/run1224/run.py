"""Run 1224. A light body falling in the field a heavy body lays down on the net itself.
Heavy body: a fixed source at one place; its field u at rest by the plain rule on the net; clock (1-u)/(1+u).
Light body: `MassOnNet.turned` with turn m * clock; it does not write.  A packet at rest, r0 away, is let go.
Law: speed towards the heavy body = c * sqrt(1 - sin^2(m Nbar)/sin^2(m Nbar0)), Nbar the clock averaged over
the packet (weights: the squares of its amounts), c the net's wave speed (lattice 1; liquid 0.48, run 1222)."""
import sys, numpy as np
sys.path.insert(0, 'sims/run1224'); from netlib import *
def fall(name, net, S, r0, w, m, T, every):
    mid = np.array([net.L / 2] * 3); h = net.nearest(mid); hp = net.pos[h]
    s = np.zeros(net.P); s[h] = S
    u, _ = net.rest_field(s); N = clock(u); th = m * N
    start = hp + np.array([r0, 0, 0]); f = net.packet(start, w)
    d = net.rel(hp); r = np.sqrt((d ** 2).sum(1))
    for rr in (4, 8, r0):
        sel = np.abs(r - rr) < 0.6
        print(f"   field at distance {rr}: u = {u[sel].mean():.4f}, clock = {N[sel].mean():.4f}")
    rho = net.density(f); x0 = (rho[:, None] * d).sum(0); N0 = (rho * N).sum(); xs = [x0]
    edges = np.arange(0.5, r0 + 12, 1.0); mids = 0.5 * (edges[1:] + edges[:-1])
    prof = np.array([N[(r >= a) & (r < b)].mean() for a, b in zip(edges[:-1], edges[1:])])
    Nat = lambda rr: np.interp(rr, mids, prof); Nc0 = Nat(np.linalg.norm(x0))
    print(f"{name}: {net.P} places; source {S}; packet {w} wide starts {r0} away; m = {m}")
    print("   tick   distance   speed inward   law's speed   speed/law   off the line   clock over the packet")
    for t in range(1, T + 1):
        f = net.step_body(f, th); rho = net.density(f); x = (rho[:, None] * d).sum(0); xs.append(x)
        if t % every == 0:
            v = -(xs[t][0] - xs[t - every][0]) / every
            Nb = (rho * N).sum(); law = net.c * np.sqrt(max(0.0, 1 - np.sin(m * Nb) ** 2 / np.sin(m * N0) ** 2))
            rm = 0.5 * (np.linalg.norm(xs[t]) + np.linalg.norm(xs[t - every])); Nc = Nat(rm)
            lawc = net.c * np.sqrt(max(0.0, 1 - np.sin(m * Nc) ** 2 / np.sin(m * Nc0) ** 2))
            print(f"   {t:4d}   {x[0]:7.3f}    {v:9.5f}     {law:9.5f}     {v / law if law > 0 else float('nan'):6.3f}      {np.hypot(x[1], x[2]):7.4f}        {Nb:.5f}"
                  f"    | clock at the middle {Nc:.5f}: law {lawc:.5f}, speed/law {v / lawc if lawc > 0 else float('nan'):.3f}")
print("lattice"); fall('lattice', Net(*lattice(28), 1.0), 0.6, 16.0, 5.0, 1.0, 60, 10)
print("liquid");  fall('liquid', Net(*liquid(48), 0.48), 1.0, 13.0, 4.0, 1.0, 100, 20)
