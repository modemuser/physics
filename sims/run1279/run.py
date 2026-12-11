"""Run 1279: layer sizes from the clock law; the bubble of the observer chain. numpy + decimal."""
import json, os, random, sys, time
from decimal import Decimal, getcontext
import numpy as np
getcontext().prec = 80
HERE = os.path.dirname(os.path.abspath(__file__))
T0 = time.time()
TMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 40
rng = random.Random(1279)

# ---------------- clock law (old code of run 614, run 1276's update)
def clock_law(ticks):
    h = Decimal(3) / 4 * Decimal(3).ln() / Decimal(2).ln(); keep = 2 - h
    N = Decimal(1); H = Decimal(0); Ns = [N]; cs = [None]; fs = [None]
    for t in range(1, ticks + 1):
        c = Decimal(1) if H == 0 else min(Decimal(1), keep * N / H)
        f = c * N; H += h * f; N += f
        Ns.append(N); cs.append(c); fs.append(f)
    return h, Ns, cs, fs
def sizes_rule(rule, Ns, fs, T):
    eps = Decimal("1e-30"); out = [1]
    for t in range(1, T + 1):
        if rule == "A": n = int((fs[t] + Decimal("0.5")).to_integral_value(rounding="ROUND_FLOOR"))
        else: n = int((Ns[t] + eps).to_integral_value(rounding="ROUND_FLOOR")) - int((Ns[t - 1] + eps).to_integral_value(rounding="ROUND_FLOOR"))
        out.append(max(1, n))
    return out

# ---------------- wirings
def mix(x):
    with np.errstate(over='ignore'):
        x = (x ^ (x >> np.uint64(30))) * np.uint64(0xBF58476D1CE4E5B9)
        x = (x ^ (x >> np.uint64(27))) * np.uint64(0x94D049BB133111EB)
        return x ^ (x >> np.uint64(31))
def inputs(kind, seed, t, j, M, n):
    first = (j * M) // n
    if kind == "RAND":
        with np.errstate(over='ignore'):
            x = j.astype(np.uint64) + np.uint64(0x9E3779B97F4A7C15) * np.uint64(t + 1) + np.uint64(0xD1B54A32D192ED03) * np.uint64(seed)
        second = (mix(x) % np.uint64(M)).astype(np.int64)
    elif kind == "DETH":
        lo = -((-first * n) // M); r = j - lo
        with np.errstate(over='ignore'):
            x = first.astype(np.uint64) + np.uint64(0x9E3779B97F4A7C15) * np.uint64(t + 1)
        second = ((mix(x) % np.uint64(M)).astype(np.int64) + r) % M
    else:
        lo = -((-first * n) // M); r = j - lo
        second = (first + M // 2 + r) % M
    return first, second
def bubble(sizes, kind, seed, T, j):
    S = np.array([j], dtype=np.int64); per = [0] * (T + 1); per[T] = 1
    for t in range(T, 0, -1):
        f, s = inputs(kind, seed, t, S, sizes[t - 1], sizes[t])
        S = np.unique(np.concatenate([f, s])); per[t - 1] = int(S.size)
    return per
def twins(sizes, kind, seed, t):
    j = np.arange(sizes[t], dtype=np.int64); f, s = inputs(kind, seed, t, j, sizes[t - 1], sizes[t])
    key = f.astype(object) * sizes[t - 1] + s.astype(object) if sizes[t - 1] * sizes[t - 1] > 2**62 else f * sizes[t - 1] + s
    return int(sizes[t] - np.unique(key).size)
def summarize(sizes, per, T):
    whole = [s for s in range(T + 1) if per[s] == sizes[s]]
    cont = -1
    for s in range(T + 1):
        if per[s] == sizes[s]: cont = s
        else: break
    S = sum(min(sizes[s], 2 ** (T - s)) for s in range(T + 1)); G = sum(sizes[:T + 1]); B = sum(per)
    return dict(B=B, G=G, S=S, B_over_G=B / G, B_over_S=B / S, last_whole=(whole[-1] if whole else -1), contiguous_whole=cont,
                T_minus_last_whole=T - (whole[-1] if whole else -1), s_star_bound=T / 1.7512)
def med(x): x = sorted(x); return x[len(x) // 2]

R = {"params": dict(TMAX=TMAX)}
h, Ns, cs, fs = clock_law(TMAX + 2)
R["clock"] = dict(h=str(h)[:20], clock=[None] + [float(c) for c in cs[1:]], N=[float(x) for x in Ns],
                  factor=[float(Ns[t + 1] / Ns[t]) for t in range(TMAX + 1)], locked_clock=float((2 - h) / h), locked_factor=float(1 + (2 - h) / h))
LF = 1 + float((2 - h) / h)
R["clock"]["first_tick_within_1pct"] = next(t for t in range(TMAX) if abs(R["clock"]["factor"][t] - LF) < 0.01 * LF and all(abs(R["clock"]["factor"][u] - LF) < 0.01 * LF for u in range(t, TMAX)))
R["clock"]["first_tick_within_1pct_note"] = "first t with N_{t+1}/N_t within 1 percent of 1.6825 for every later t up to TMAX"

R["clock_layers"] = {}
SEEDS = [1, 2, 3, 4, 5]
for rule in ("A", "B"):
    sizes = sizes_rule(rule, Ns, fs, TMAX)
    G = list(np.cumsum(sizes)); assert min(sizes) >= 1
    rr = dict(sizes=sizes, G=[int(g) for g in G], G_factor=[float(G[t + 1] / G[t]) for t in range(TMAX)], wirings={})
    # rounding margin: how near a half (rule A) any firing count is
    rr["rule_A_margin_min"] = float(min(abs((fs[t] + Decimal("0.5")) - (fs[t] + Decimal("0.5")).to_integral_value()) for t in range(1, TMAX + 1))) if rule == "A" else None
    runs = [("DET", 0), ("DETH", 0)] + [("RAND", s) for s in SEEDS]
    for kind, seed in runs:
        key = f"{kind}{seed or ''}"; rows = {}; per_mid = {}
        for T in range(0, TMAX + 1):
            n = sizes[T]; obs = {"mid": n // 2}
            for r in range(3): obs[f"rand{r}"] = rng.randrange(n)
            row = {}
            for nm, j in obs.items():
                per = bubble(sizes, kind, seed, T, j); sm = summarize(sizes, per, T); sm["j"] = int(j)
                if nm == "mid": sm["per_layer"] = per
                row[nm] = sm
            rows[T] = row
        mid = [rows[T]["mid"]["B"] for T in range(TMAX + 1)]
        fac = [mid[T + 1] / mid[T] for T in range(TMAX)]
        last = fac[2 * TMAX // 3:]
        tw = {t: twins(sizes, kind, seed, t) for t in range(1, min(TMAX, 20) + 1) if sizes[t] < 400000}
        rr["wirings"][key] = dict(mid_B=mid, mid_factor=fac, late_factor_median=med(last), late_factor_min=min(last), late_factor_max=max(last),
                                  mid_B_over_G=[rows[T]["mid"]["B_over_G"] for T in range(TMAX + 1)],
                                  mid_B_over_S=[rows[T]["mid"]["B_over_S"] for T in range(TMAX + 1)],
                                  mid_S=[rows[T]["mid"]["S"] for T in range(TMAX + 1)],
                                  mid_last_whole=[rows[T]["mid"]["last_whole"] for T in range(TMAX + 1)],
                                  mid_contiguous_whole=[rows[T]["mid"]["contiguous_whole"] for T in range(TMAX + 1)],
                                  rand_obs_B_over_S={f"rand{r}": [rows[T][f"rand{r}"]["B_over_S"] for T in range(TMAX + 1)] for r in range(3)},
                                  twins_by_layer=tw, per_layer_mid_at_T=rows[TMAX]["mid"]["per_layer"])
        print(rule, key, "T=%d B=%d G=%d S=%d late factor %.4f" % (TMAX, mid[-1], rr["G"][TMAX], rows[TMAX]["mid"]["S"], med(last)), "t=%.0fs" % (time.time() - T0), flush=True)
    R["clock_layers"][rule] = rr

# ---------------- (a) own ticks
cumc = [Decimal(0)]
for t in range(1, TMAX + 1): cumc.append(cumc[-1] + cs[t])
ownA = {"k_of_T": [float(x) for x in cumc], "layers_per_own_tick_late": float((cumc[TMAX] - cumc[2 * TMAX // 3]) and Decimal(TMAX - 2 * TMAX // 3) / (cumc[TMAX] - cumc[2 * TMAX // 3]))}
Lk = {}
for T in range(0, TMAX + 1):
    k = int(cumc[T].to_integral_value(rounding="ROUND_FLOOR"))
    if k not in Lk: Lk[k] = T
ownA["layer_of_own_tick"] = {int(k): int(v) for k, v in Lk.items()}
ownA["by_wiring"] = {}
for rule in ("A", "B"):
    for key, w in R["clock_layers"][rule]["wirings"].items():
        mid = w["mid_B"]; ks = sorted(Lk); k2 = ks[-1]; ks_late = [k for k in ks if k >= ks[-1] * 2 // 3]
        fac = [mid[Lk[k + 1]] / mid[Lk[k]] for k in ks[:-1]]
        late = [mid[Lk[k + 1]] / mid[Lk[k]] for k in ks[:-1] if k >= 2 * k2 // 3]
        geo = float(np.exp(np.mean(np.log(late))))
        T1, T2 = TMAX * 2 // 3, TMAX
        expo = float(np.exp(np.log(mid[T2] / mid[T1]) / float(cumc[T2] - cumc[T1])))
        ownA["by_wiring"][f"{rule}-{key}"] = dict(per_own_tick_factor=fac, late_median=med(late), late_geomean=geo, fitted_per_own_tick=expo, late_layer_factor=w["late_factor_median"])
R["own_ticks"] = ownA

# ---------------- (b) power-law layers
def power_sizes(k, T): return [1] + [max(1, s ** k) for s in range(1, T + 1)]
R["power"] = {}
TS = {2: [5, 10, 20, 40, 60, 80, 100, 150, 200, 300, 600], 3: [5, 10, 20, 30, 40, 60, 80, 100]}
for k, Ts in TS.items():
    sizes = power_sizes(k, max(Ts)); rows = {}
    for T in Ts:
        row = {}
        for kind, seed in (("DET", 0), ("DETH", 0), ("RAND", 1), ("RAND", 2), ("RAND", 3)):
            per = bubble(sizes, kind, seed, T, sizes[T] // 2); sm = summarize(sizes, per, T)
            sm["missing"] = sm["G"] - sm["B"]; sm["one_minus_B_over_G"] = 1 - sm["B"] / sm["G"]; sm["one_minus_S_over_G"] = 1 - sm["S"] / sm["G"]
            row[f"{kind}{seed or ''}"] = sm
        rows[T] = row
        print("power k=%d T=%d" % (k, T), {a: round(b["B_over_G"], 4) for a, b in row.items()}, "S/G %.4f" % (row["DET"]["S"] / row["DET"]["G"]), "t=%.0fs" % (time.time() - T0), flush=True)
    R["power"][f"k{k}"] = rows
R["runtime_s"] = time.time() - T0
json.dump(R, open(os.path.join(HERE, "results.json"), "w"), default=str)
print("done %.0fs" % (time.time() - T0))
