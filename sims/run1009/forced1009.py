"""Run 1009: conversion rules at rest under the rule in time, matter on every site (see lab_notes.md).
usage: forced1009.py lattice | ruler"""
import sys, os, json, math, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "run1005"))
from bcc1005 import down, up, gauss_blob  # noqa: E402


def ramp(t, tr):
    return 1.0 if t >= tr else float(np.sin(0.5 * np.pi * t / tr) ** 2)


def written(rule, k, A, own):
    """ticks written per step at matter sites: k = strength, A = ticks arriving, own = the site's own value."""
    if rule == "absorber":
        return k * A
    if rule == "clocked":
        return k * A / (2 - A)
    if rule == "forced":
        return k / (2 - A) ** 2
    if rule == "forcedC":
        return k / (2 - own) ** 2
    raise ValueError(rule)


def sim(N, T, bodies, tr, rule):
    """bodies: list of {'E': (idx, k), 'O': (idx, k)}. Returns E, O, Q[t][body], largest |T| seen."""
    E = np.ones((N, N, N)); Eo = E.copy(); O = np.ones((N, N, N)); Oo = O.copy()
    Qh = []; big = 1.0
    for t in range(T):
        uO = up(O); dE = down(E)
        En = 2 * uO - Eo; On = 2 * dE - Oo
        a = ramp(t + 1, tr); q = []
        for body in bodies:
            qb = 0.0
            idx, k = body["E"]; d = 2 * a * written(rule, k, uO[idx], E[idx]); np.subtract.at(En, idx, d); qb += float(d.sum())
            idx, k = body["O"]; d = 2 * a * written(rule, k, dE[idx], O[idx]); np.subtract.at(On, idx, d); qb += float(d.sum())
            q.append(qb)
        Qh.append(q)
        Eo, E, Oo, O = E, En, O, On
        big = max(big, float(np.abs(E).max()), float(np.abs(O).max()))
        if not np.isfinite(big) or big > 1e6:
            break
    return E, O, np.array(Qh), big


def U_at(E, p, N):
    return 2 - 2 * float(E[(p[0] // 2) % N, (p[1] // 2) % N, (p[2] // 2) % N])


def blob(center, K, N, sigma=1.5):
    b = gauss_blob(center, sigma, K, N)
    return {s: (b[s][0], b[s][1]) for s in b}


what = sys.argv[1]; OUT = {}
if what == "lattice":
    N, T, TR, D = 128, 140, 48, 16
    for K in (0.02, 0.1, 0.5, 2.0):
        for rule in ("absorber", "clocked", "forced", "forcedC"):
            t0 = time.time()
            E1, O1, Q1, big1 = sim(N, T, [blob((0.0, 0.0, 0.0), K, N)], TR, rule)
            if big1 > 50:
                OUT[f"K{K}_{rule}"] = dict(stable=False, largest=big1, steps=int(len(Q1)))
                print(f"K = {K:5.2f} {rule:8s}: unstable, |T| reached {big1:.2e} after {len(Q1)} steps", flush=True)
                continue
            Q = float(Q1[-1, 0]); drift = float(abs(Q1[-1, 0] - Q1[-11, 0]) / Q)
            rU = [d * U_at(E1, (d, 0, 0), N) / (2 * Q / math.pi) for d in (16, 32)]
            Uo = U_at(E1, (D, 0, 0), N)
            E2, O2, Q2, big2 = sim(N, T, [blob((0.0, 0.0, 0.0), K, N), blob((float(D), 0.0, 0.0), K, N)], TR, rule)
            Qe = float(Q2[-1, 0])
            frac = (Q - Qe) / Q / Uo
            s = 1 - Q / (2 * K)
            OUT[f"K{K}_{rule}"] = dict(stable=True, Q=Q, drift=drift, rU=rU, U_other=Uo, Q_pair=Qe, frac=frac, s=s,
                                      U_centre=U_at(E1, (0, 0, 0), N), T_min=float(min(E1.min(), O1.min())))
            print(f"K = {K:5.2f} {rule:8s}: Q = {Q:.6f} (change over 10 steps {drift:.1e}); r U/(2Q/pi) at 16, 32: {rU[0]:.4f}, {rU[1]:.4f}; "
                  f"own shielding s = {s:.4f}; U at centre {U_at(E1, (0, 0, 0), N):.4f}; pair: drop per unit potential {frac:.4f}, "
                  f"1/(1 + 1.5 s) = {1 / (1 + 1.5 * s):.4f}   [{time.time() - t0:.0f} s]", flush=True)
    json.dump(OUT, open(os.path.join(HERE, "res_lattice.json"), "w"), indent=1)
elif what == "ruler":
    # one cell and a reservoir, as in run 1001: W walkers, each lands with chance 1/2 as a tick; then ticks are written
    rng = np.random.default_rng(1009); k = 0.5; steps = 400_000
    for W in (16, 64, 256, 1024):
        for rule in ("absorber", "clocked", "forced"):
            m = rng.binomial(W, 0.5, size=steps)
            c = k * W / 2
            if rule == "absorber":
                h = rng.binomial(m, k)
            else:
                for _ in range(3):
                    h = np.empty(steps, dtype=np.int64); hp = int(round(c))
                    for i in range(steps):
                        if rule == "clocked":
                            q = k * c / (c + hp)                                 # chance per tick, paced by the bits there
                        else:
                            want = (k * W / 2) * (c / max(hp, 1)) ** 2            # demand ~ 1/H^2 around the same mean
                            q = min(1.0, want / max(m[i], 1))                     # so that the mean number written is the demand
                        hp = rng.binomial(m[i], q); h[i] = hp
                    c = h.mean()
            th = h.mean() / m.mean()
            R = (h * (h - 1.0)).mean() / (th ** 2 * (m * (m - 1.0)).mean())
            B = 20; hb = h.reshape(B, -1); mb = m.reshape(B, -1)
            Rb = [(a * (a - 1.0)).mean() / ((a.mean() / b.mean()) ** 2 * (b * (b - 1.0)).mean()) for a, b in zip(hb, mb)]
            se = float(np.std(Rb) / np.sqrt(B))
            OUT[f"W{W}_{rule}"] = dict(theta=float(th), mean_bits=float(h.mean()), R=float(R), se=se)
            print(f"W = {W:5d} {rule:8s}: mean bits {h.mean():7.2f}, bit share {th:.4f}; R - 1 = {R - 1:+.5f} +- {se:.5f}; "
                  f"(R - 1) x mean bits = {(R - 1) * h.mean():+.3f}", flush=True)
    json.dump(OUT, open(os.path.join(HERE, "res_ruler.json"), "w"), indent=1)
elif what == "ruler2":
    # as "ruler", but a landed walker is already a bit with chance th0 (bits from elsewhere); ticks are then written
    rng = np.random.default_rng(10092); k = 0.1; th0 = 0.45; steps = 400_000
    for W in (64, 256, 1024):
        for rule in ("absorber", "clocked", "forced"):
            m = rng.binomial(W, 0.5, size=steps)                 # walkers in the cell
            b0 = rng.binomial(m, th0)                            # of these, bits from elsewhere
            tk = m - b0                                          # ticks that land
            c = th0 * W / 2 + k * (1 - th0) * W / 2              # mean bits, refined below
            wmean = k * (1 - th0) * W / 2                        # mean number written
            if rule == "absorber":
                h = b0 + rng.binomial(tk, k)
            else:
                for _ in range(3):
                    h = np.empty(steps, dtype=np.int64); hp = int(round(c))
                    for i in range(steps):
                        if rule == "clocked":
                            q = min(1.0, k * c / max(hp, 1))
                        else:
                            q = min(1.0, wmean * (c / max(hp, 1)) ** 2 / max(tk[i], 1))
                        hp = b0[i] + rng.binomial(tk[i], q); h[i] = hp
                    c = h.mean()
            th = h.mean() / m.mean()
            R = (h * (h - 1.0)).mean() / (th ** 2 * (m * (m - 1.0)).mean())
            B = 20; hb = h.reshape(B, -1); mb = m.reshape(B, -1)
            Rb = [(a * (a - 1.0)).mean() / ((a.mean() / b.mean()) ** 2 * (b * (b - 1.0)).mean()) for a, b in zip(hb, mb)]
            se = float(np.std(Rb) / np.sqrt(B))
            own = 1 - b0.mean() / h.mean()
            OUT[f"W{W}_{rule}"] = dict(theta=float(th), mean_bits=float(h.mean()), own_share=float(own), R=float(R), se=se)
            print(f"W = {W:5d} {rule:8s}: mean bits {h.mean():7.2f}, own share {own:.3f}; R - 1 = {R - 1:+.5f} +- {se:.5f}; "
                  f"(R - 1) x mean bits = {(R - 1) * h.mean():+.3f}", flush=True)
    json.dump(OUT, open(os.path.join(HERE, "res_ruler2.json"), "w"), indent=1)

