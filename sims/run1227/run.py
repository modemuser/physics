"""Run 1227. The random net measured with light.  See lab_notes.md."""
import sys, numpy as np
sys.path.insert(0, 'sims/run1224'); from netlib import *
def arrival(net, h, T):
    dd = net.rel(net.pos[h]); f = np.exp(-(dd ** 2).sum(1) / (2 * 2.5 ** 2))[net.src]      # a broad pulse, 2.5 wide (second go)
    cum = np.zeros((T + 1, net.P), np.float32); run = np.zeros(net.P)
    for t in range(1, T + 1):
        S = np.bincount(net.dst, weights=f, minlength=net.P)
        run += (2 * S / net.q) ** 2; cum[t] = run
        f = (2 / net.q[net.src]) * S[net.src] - f[net.rev]
    tot = cum[T]; tau = np.full(net.P, np.nan)
    ok = tot > 0
    idx = (cum >= 0.5 * tot[None, :]).argmax(0)                       # tick by which half has passed
    lo = cum[np.maximum(idx - 1, 0), np.arange(net.P)]; hi = cum[idx, np.arange(net.P)]
    frac = np.where(hi > lo, (0.5 * tot - lo) / np.where(hi > lo, hi - lo, 1), 0)
    tau[ok] = (idx - 1 + frac)[ok]
    return tau
def go(name, net, S, r0, w, m, T, every, Tp):
    mid = np.array([net.L / 2] * 3); h = net.nearest(mid); hp = net.pos[h]
    d = net.rel(hp); r = np.sqrt((d ** 2).sum(1))
    tau = arrival(net, h, Tp)
    near = r < 0.42 * net.L
    cfit = np.polyfit(tau[near & (r > 4)], r[near & (r > 4)], 1)
    print(f"{name}: {net.P} places.  distance against arrival time: r = {cfit[0]:.3f} * tau + {cfit[1]:.2f};  spread of r at one tau: {np.std(r[near & (r>4)] - np.polyval(cfit, tau[near & (r>4)])):.3f} spacings")
    s = np.zeros(net.P); s[h] = S; u, _ = net.rest_field(s); N = clock(u)
    dt = 1.0 / cfit[0]                                                  # one spacing's worth of arrival time
    print("   the field at rest, shell by shell:   spread/slope by position   spread/slope by arrival time")
    for rr in (6, 9, 12, 15):
        a = u[np.abs(r - rr) < 0.5]; b = u[np.abs(r - rr - 1) < 0.5]
        tt = (rr - cfit[1]) / cfit[0]
        a2 = u[np.abs(tau - tt) < dt / 2]; b2 = u[np.abs(tau - tt - dt) < dt / 2]
        print(f"      distance {rr:3d}:                      {a.std() / (a.mean() - b.mean()):5.2f}                       {a2.std() / (a2.mean() - b2.mean()):5.2f}")
    # the fall, measured in arrival time
    tau_f = np.where(np.isnan(tau) | ~near, (r - cfit[1]) / cfit[0], tau)
    th = m * N; f = net.packet(hp + np.array([r0, 0, 0]), w); rho = net.density(f)
    edges = np.linspace(np.nanmin(tau_f[r < r0 + 3 * w]), np.nanmax(tau_f[r < r0 + 3 * w]), 40); mids = 0.5 * (edges[1:] + edges[:-1])
    prof = np.array([N[(tau_f >= a) & (tau_f < b)].mean() if ((tau_f >= a) & (tau_f < b)).any() else np.nan for a, b in zip(edges[:-1], edges[1:])])
    good = ~np.isnan(prof); Nat = lambda x: np.interp(x, mids[good], prof[good])
    taus = [(rho * tau_f).sum()]; xs = [(rho[:, None] * d).sum(0)]; N0t = Nat(taus[0]); N0r = None
    print("   the fall:  tick   speed/law by position (c from the fit)   speed/law by arrival time")
    edr = np.arange(0.5, r0 + 12, 1.0); mr = 0.5 * (edr[1:] + edr[:-1]); pr = np.array([N[(r >= a) & (r < b)].mean() for a, b in zip(edr[:-1], edr[1:])])
    Nr = lambda x: np.interp(x, mr, pr); N0r = Nr(np.linalg.norm(xs[0]))
    for t in range(1, T + 1):
        f = net.step_body(f, th); rho = net.density(f); taus.append((rho * tau_f).sum()); xs.append((rho[:, None] * d).sum(0))
        if t % every == 0:
            vt = -(taus[t] - taus[t - every]) / every; tm = 0.5 * (taus[t] + taus[t - every])
            lawt = np.sqrt(max(0, 1 - np.sin(m * Nat(tm)) ** 2 / np.sin(m * N0t) ** 2))
            vr = -(np.linalg.norm(xs[t]) - np.linalg.norm(xs[t - every])) / every; rm = 0.5 * (np.linalg.norm(xs[t]) + np.linalg.norm(xs[t - every]))
            lawr = cfit[0] * np.sqrt(max(0, 1 - np.sin(m * Nr(rm)) ** 2 / np.sin(m * N0r) ** 2))
            print(f"              {t:4d}          {vr / lawr:6.3f}                                {vt / lawt:6.3f}")
go('lattice', Net(*lattice(32), 1.0), 0.6, 16.0, 5.0, 1.0, 60, 10, 40)
go('liquid', Net(*liquid(56), 0.48), 1.0, 13.0, 4.0, 1.0, 100, 20, 70)
