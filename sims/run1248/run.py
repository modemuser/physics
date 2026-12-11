"""Run 1248: one thing a tick (B1, B2, B3) against an amount a tick (A, the turned walk)."""
import numpy as np, json
rng = np.random.default_rng(1248)
Ns = [1, 2, 3, 5, 10]
out = {}
log = []
def P(*a):
    s = " ".join(str(x) for x in a); print(s); log.append(s)

def tick(f, b, m):
    c, s = np.cos(m), np.sin(m)
    f2 = c * f - 1j * s * b
    b2 = -1j * s * f + c * b
    return np.roll(f2, 1), np.roll(b2, -1)

def Mk(k, m):
    c, s = np.cos(m), np.sin(m)
    T = np.array([[c, -1j * s], [-1j * s, c]])
    return np.diag([np.exp(-1j * k), np.exp(1j * k)]) @ T

def E_of(k, m):
    w, v = np.linalg.eig(Mk(k, m))
    i = int(np.argmin(np.imag(w))) if abs(np.imag(w[0]) - np.imag(w[1])) > 1e-14 else 0
    return -np.angle(w[i]), v[:, i]

def packet(k, m, L, x0, sd):
    E, vec = E_of(k, m)
    x = np.arange(L)
    g = np.exp(-(x - x0) ** 2 / (4 * sd ** 2)) * np.exp(1j * k * x)
    f, b = g * vec[0], g * vec[1]
    n = np.sqrt(np.sum(abs(f) ** 2 + abs(b) ** 2))
    return f / n, b / n

def stats(f, b):
    p = abs(f) ** 2 + abs(b) ** 2
    x = np.arange(len(p)); mu = np.sum(x * p) / p.sum()
    return mu, np.sqrt(np.sum((x - mu) ** 2 * p) / p.sum())

P("== A: the turned walk, cos m = 1/N")
L, T, sd = 6000, 400, 60.0
for N in Ns:
    m = float(np.arccos(1.0 / N))
    r = {"m": m, "m_deg": np.degrees(m), "vmax_law": np.cos(m), "tan_m": np.tan(m)}
    # speed at several k
    sp = {}
    for k in [0.3, 0.8, np.pi / 2, 2.2]:
        f, b = packet(k, m, L, 1500, sd)
        x0, _ = stats(f, b)
        for _ in range(T): f, b = tick(f, b, m)
        x1, _ = stats(f, b)
        law = np.cos(m) * np.sin(k) / np.sqrt(1 - (np.cos(m) * np.cos(k)) ** 2)
        sp[f"{k:.3f}"] = {"measured": (x1 - x0) / T, "law": law}
    r["speeds"] = sp
    # E''(0) from eigenvalues
    h = 1e-3
    Es = [E_of(kk, m)[0] for kk in (-h, 0.0, h)]
    Epp = (Es[0] - 2 * Es[1] + Es[2]) / h ** 2
    r["E0_rest_phase"] = Es[1]; r["Epp0"] = Epp
    r["inertia_measured"] = (1 / Epp) if abs(Epp) > 1e-9 else None
    # front from a single place
    f = np.zeros(L, complex); b = np.zeros(L, complex); f[3000] = 1
    fronts = []
    for t in range(1, 201):
        f, b = tick(f, b, m)
        nz = np.nonzero(abs(f) ** 2 + abs(b) ** 2 > 1e-300)[0]
        fronts.append(int(nz.max() - 3000))
    r["front_after_200"] = fronts[-1]
    # width against time, k = 0.3, narrow packet sd 10
    f, b = packet(0.3, m, L, 3000, 10.0)
    ws = []
    for t in range(401):
        if t in (0, 100, 200, 400): ws.append(stats(f, b)[1])
        f, b = tick(f, b, m)
    r["width_t0_100_200_400"] = ws
    out[f"A_N{N}"] = r
    P(f"N={N} m={np.degrees(m):.2f}deg vmax law {np.cos(m):.4f} measured {sp['1.571']['measured']:.4f} | "
      f"speeds k=.3 {sp['0.300']['measured']:.4f}/{sp['0.300']['law']:.4f} k=.8 {sp['0.800']['measured']:.4f}/{sp['0.800']['law']:.4f} k=2.2 {sp['2.200']['measured']:.4f}/{sp['2.200']['law']:.4f} | "
      f"1/E''(0) {r['inertia_measured']} tan m {np.tan(m):.4f} | rest phase {Es[1]:.4f} | front {fronts[-1]}/200 | widths {[round(w,2) for w in ws]}")

P("== B1: N things, one hops a tick, in turn")
for N in Ns:
    pos = np.zeros(N, int); centre = []
    for t in range(1, 401):
        i = (t - 1) % N; pos[i] += 1
        centre.append(pos.mean())
    spread_places = 2 if N > 1 else 1
    # impulse: one extra forward hop at t = 200
    pos2 = np.zeros(N, int)
    for t in range(1, 401):
        pos2[(t - 1) % N] += 1
        if t == 200: pos2[0] += 1
    dx = pos2.mean() - pos.mean()
    whole = [int(np.floor(c + 1e-12)) if False else int(pos.min()) for c in [0]]
    out[f"B1_N{N}"] = {"speed": centre[-1] / 400, "law_1_over_N": 1 / N, "impulse_dx": dx, "inertia": 1 / dx,
                       "tan_m_A": float(np.sqrt(N * N - 1)), "places_spanned_max": spread_places}
    P(f"N={N} speed {centre[-1]/400:.4f} (1/N {1/N:.4f}) one extra hop moves centre {dx:.4f}: inertia {1/dx:.3f}, A's tan m {np.sqrt(N*N-1):.3f}")

P("== B2: one of N chosen by chance hops, forward with chance p")
B, T2 = 4000, 400
for p in [1.0, 0.5]:
    for N in Ns:
        pos = np.zeros((B, N))
        for t in range(T2):
            i = rng.integers(0, N, B)
            step = np.where(rng.random(B) < p, 1, -1)
            pos[np.arange(B), i] += step
        c = pos.mean(1)
        inner = pos.std(1)  # spread of things about the body's centre
        pred_drift = (2 * p - 1) / N
        pred_csd = np.sqrt(T2 * (1 - (2 * p - 1) ** 2)) / N
        pred_inner = np.sqrt(T2 * (1 / N) * (1 - 1 / N)) if p == 1 else np.sqrt(T2 / N * (1 - 1 / N))
        r = {"drift": c.mean() / T2, "drift_pred": pred_drift, "centre_sd": c.std(), "centre_sd_pred": pred_csd,
             "things_rms_about_centre": float(np.sqrt((inner ** 2).mean())), "things_pred": float(pred_inner)}
        out[f"B2_p{p}_N{N}"] = r
        P(f"p={p} N={N} drift {r['drift']:.4f} (pred {pred_drift:.4f}) centre sd {r['centre_sd']:.3f} (pred {pred_csd:.3f}) "
          f"things about centre rms {r['things_rms_about_centre']:.3f} (pred {pred_inner:.3f})")

P("== B3: carry rule on 1/N against B1's whole cells; A's centre at k=pi/2 against t/N")
for N in Ns:
    cnt = 0.0; ones = 0; same = True; pos = np.zeros(N, int); maxgap = 0.0
    for t in range(1, 401):
        cnt += 1.0 / N
        if cnt >= 1 - 1e-12: ones += 1; cnt -= 1
        pos[(t - 1) % N] += 1
        if ones != int(pos.min()): same = False
        maxgap = max(maxgap, t / N - ones)
    m = float(np.arccos(1.0 / N))
    f, b = packet(np.pi / 2, m, 6000, 1500, 60.0)
    x0, _ = stats(f, b); dev = 0.0
    for t in range(1, 401):
        f, b = tick(f, b, m)
        if t % 50 == 0: dev = max(dev, abs(stats(f, b)[0] - x0 - t / N))
    out[f"B3_N{N}"] = {"carry_equals_B1_whole_cells": same, "max_tN_minus_ones": maxgap, "A_centre_minus_tN_max": dev}
    P(f"N={N} carry stream = B1 whole cells at every tick: {same}; t/N - ones max {maxgap:.4f}; A centre - t/N max {dev:.4f}")

P("== bounce reading m = pi/(2n) against cos m = 1/N")
for n in [1, 2, 3, 4, 6, 10, 100]:
    P(f"n={n} m={90/n:.2f}deg vmax cos m {np.cos(np.pi/(2*n)):.4f}  ->  N=1/cos m = {1/np.cos(np.pi/(2*n)) if n>1 else float('inf'):.4f}")

json.dump(out, open("results.json", "w"), indent=1, default=float)
open("log.txt", "w").write("\n".join(log) + "\n")
