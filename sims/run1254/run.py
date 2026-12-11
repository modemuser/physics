"""Run 1254: where the meeting place's starting remainder could come from. numpy only.
No chance inside the model. The experimenter's random choice of settings: numpy default_rng(seed).
"""
import json, math, sys
import numpy as np

A = [0.0, math.pi / 4]; B = [math.pi / 8, 3 * math.pi / 8]
P = np.array([[math.cos(B[y] - A[x]) ** 2 for y in range(2)] for x in range(2)])
EXACT = np.array([[math.cos(2 * (B[y] - A[x])) for y in range(2)] for x in range(2)])
SIGN = np.array([[1, -1], [1, 1]])  # S = E00 - E01 + E10 + E11
EPS = 1e-12
GOLD = (math.sqrt(5) - 1) / 2
NS = [8, 100, 1000, 10000, 100000]
PAIRS = [(0, 0), (0, 1), (1, 0), (1, 1)]


def carry(feed, c0=0.0):
    """carry rule: returns (ones, remainder BEFORE each pair)"""
    c = c0; out = np.zeros(len(feed), dtype=np.int8); rem = np.zeros(len(feed))
    for i, f in enumerate(feed):
        rem[i] = c
        if c + f >= 1 - EPS: out[i] = 1; c = c + f - 1
        else: c = c + f
    return out, rem


def pm(b): return 2 * np.asarray(b, dtype=np.int64) - 1


def start_values(kind, par, n, xs, ys, f):
    """remainder c_n handed to M for each pair, or None for 'kept'."""
    idx = np.arange(n)
    if kind == "fresh": return np.zeros(n)
    if kind == "c0": return np.full(n, par)
    if kind in ("clockS", "clockA"): return (par[1] + idx * par[0]) % 1.0
    if kind == "A_half":  # remainder of A's own half-counter, kept at A, sent with the record
        return carry(np.full(n, 0.5))[1]
    if kind == "A_own":  # remainder of a counter at A fed cos^2 of A's OWN settings (earlier pairs)
        return carry(np.cos(np.array(A)[xs]) ** 2)[1]
    return None


def same_bits(kind, par, f, xs, ys):
    n = len(f)
    if kind == "kept": return carry(f)[0]
    c = start_values(kind, par, n, xs, ys, f)
    return (c + f >= 1 - EPS).astype(np.int8)


def marks(same, n):
    a = pm(carry(np.full(n, 0.5))[0])
    return a, a * pm(same)


def fixed_runs(kind, par, n):
    out = {}
    for (x, y) in PAIRS:
        f = np.full(n, P[x, y]); xs = np.full(n, x); ys = np.full(n, y)
        s = same_bits(kind, par if kind != "clockS_p" else None, f, xs, ys)
        a, b = marks(s, n)
        out[(x, y)] = dict(E=float(np.mean(a * b)), dev=float(s.sum() - n * P[x, y]), b=b, a=a, same=s)
    S = sum(SIGN[x, y] * out[(x, y)]["E"] for (x, y) in PAIRS)
    # single places: B's share of ones for own setting y, far setting x; differences with far setting
    sp = {}
    for y in range(2):
        sh = [float((out[(x, y)]["b"] == 1).mean()) for x in range(2)]
        diff = int((out[(0, y)]["b"] != out[(1, y)]["b"]).sum())
        sp[f"B setting {y}: share of + with a0, a1"] = sh; sp[f"B setting {y}: pairs where B's mark differs when only a changes"] = diff
    for x in range(2):
        sp[f"A setting {x}: share of +"] = [float((out[(x, y)]["a"] == 1).mean()) for y in range(2)]
    return dict(S=S, E={f"{x}{y}": out[(x, y)]["E"] for x, y in PAIRS},
                maxEerr=max(abs(out[k]["E"] - EXACT[k]) for k in PAIRS),
                dev={f"{x}{y}": out[(x, y)]["dev"] for x, y in PAIRS}, maxdev=max(abs(out[k]["dev"]) for k in PAIRS), single=sp)


def mixed_run(kind, par, n, seed):
    rng = np.random.default_rng(seed)
    xs = rng.integers(0, 2, n); ys = rng.integers(0, 2, n)
    f = P[xs, ys]
    s = same_bits(kind, par, f, xs, ys)
    a, b = marks(s, n)
    E = np.zeros((2, 2)); dev = {}; cnt = {}
    for (x, y) in PAIRS:
        m = (xs == x) & (ys == y)
        cnt[f"{x}{y}"] = int(m.sum())
        E[x, y] = float(np.mean(a[m] * b[m])) if m.sum() else float("nan")
        dev[f"{x}{y}"] = float(s[m].sum() - m.sum() * P[x, y])
    S = float((SIGN * E).sum())
    sp = {}
    for y in range(2):
        sp[f"B setting {y}: share of + given a0, a1"] = [float((b[(ys == y) & (xs == x)] == 1).mean()) for x in range(2)]
    for x in range(2):
        sp[f"A setting {x}: share of + given b0, b1"] = [float((a[(xs == x) & (ys == y)] == 1).mean()) for y in range(2)]
    return dict(S=S, E={f"{x}{y}": float(E[x, y]) for x, y in PAIRS}, maxEerr=float(np.nanmax(np.abs(E - EXACT))),
                dev=dev, maxdev=max(abs(v) for v in dev.values()), counts=cnt, single=sp)


res = {"seed": 1254, "N": NS}
CASES = {"a kept (start 0)": ("kept", None), "b fresh (0)": ("fresh", None)}
for N in NS:
    row = {}
    for name, (k, par) in CASES.items():
        row[name] = {"fixed": fixed_runs(k, par, N), "mixed": mixed_run(k, par, N, 1254)}
    res[f"N={N}"] = row

# (c) scan c0
cscan = {}
for N in [100, 10000]:
    rows = []
    for j in range(0, 100):
        c0 = j / 100
        r = fixed_runs("c0", c0, N); m = mixed_run("c0", c0, N, 1254)
        rows.append(dict(c0=c0, S_fixed=r["S"], E_fixed=r["E"], S_mixed=m["S"], maxEerr_fixed=r["maxEerr"]))
    cscan[N] = rows
res["c_scan"] = cscan

# (d)/(f)
mean_share_mixed = float(np.mean(P))  # settings equally weighted
deltas = {"1/2": 0.5, "1/3": 1 / 3, "1/4": 0.25, "golden frac": GOLD, "sqrt2-1": math.sqrt(2) - 1, "mean share (mixed: 0.6768)": mean_share_mixed}
dres = {}
for dn, d in deltas.items():
    for phi0 in ([0.0, 0.3] if dn in ("golden frac", "sqrt2-1") else [0.0]):
        for N in NS:
            if dn == "mean share (mixed: 0.6768)":
                # fixed runs: delta = that run's own p; handled below. mixed: delta = mean share
                fr = {}
                S = 0; Ev = {}; dv = {}
                for (x, y) in PAIRS:
                    f = np.full(N, P[x, y]); xs = np.full(N, x); ys = np.full(N, y)
                    s = same_bits("clockS", (P[x, y], phi0), f, xs, ys); a, b = marks(s, N)
                    Ev[f"{x}{y}"] = float(np.mean(a * b)); dv[f"{x}{y}"] = float(s.sum() - N * P[x, y]); S += SIGN[x, y] * Ev[f"{x}{y}"]
                fixed = dict(S=float(S), E=Ev, dev=dv, maxdev=max(abs(v) for v in dv.values()), maxEerr=max(abs(Ev[f"{x}{y}"] - EXACT[x, y]) for x, y in PAIRS))
            else:
                fixed = fixed_runs("clockS", (d, phi0), N)
            mixed = mixed_run("clockS", (d, phi0), N, 1254)
            dres[f"delta={dn} phi0={phi0} N={N}"] = {"fixed": fixed, "mixed": mixed}
res["d_clockS"] = dres

# (f)
fres = {}
for N in NS:
    for name, kind in [("f2 A's own half-counter remainder", "A_half"), ("f3 remainder of A's counter fed cos^2 of A's own settings", "A_own")]:
        fres[f"{name} N={N}"] = {"fixed": fixed_runs(kind, None, N), "mixed": mixed_run(kind, None, N, 1254)}
res["f_clockA"] = fres
# f1 (clock kept at A, stepping by delta) is the same arithmetic as (d); run again for golden to show equal numbers
res["f1_equals_d"] = {str(N): fixed_runs("clockA", (GOLD, 0.0), N)["S"] == fixed_runs("clockS", (GOLD, 0.0), N)["S"] for N in NS}

# seed spread for main cases
spread = {}
for seed in [1254, 1255, 1256, 1257, 1258]:
    for name, (k, par) in {"kept": ("kept", None), "golden clock": ("clockS", (GOLD, 0.0)), "sqrt2-1 clock": ("clockS", (math.sqrt(2) - 1, 0.0)), "1/2 clock": ("clockS", (0.5, 0.0))}.items():
        for N in [1000, 100000]:
            m = mixed_run(k, par, N, seed)
            spread[f"seed {seed} {name} N={N}"] = dict(S=m["S"], maxEerr=m["maxEerr"], maxdev=m["maxdev"])
res["seed_spread"] = spread

json.dump(res, open(__file__.replace("run.py", "results.json"), "w"), indent=1, default=float)
print("done")
