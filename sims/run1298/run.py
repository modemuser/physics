"""Run 1298: redo of tower runs 777, 778, 781, 782, 783 (EIN-107 to EIN-110). numpy only; fixed seeds are settings."""
import math, json, random, itertools, sys
import numpy as np
OUT = {}

# ---------- A. run 777: NOR ring clock fed a flow ----------
def pattern(k, n):
    return [(((i + 1) * k) // n - (i * k) // n) for i in range(n)]
def ring777(k, n=24, starts=30, W=24 * 60, rng=None):
    pat = pattern(k, n); res = []
    for _ in range(starts):
        s = [rng.randint(0, 1) for _ in range(3)]; t0 = rng.randrange(n); beats = 0
        for t in range(W):
            f = pat[(t + t0) % n]
            new = [int(not (s[2] or f)), int(not s[0]), int(not s[1])]
            if new[0] and not s[0]: beats += 1
            s = new
        res.append(beats / W)
    return sum(res) / len(res)
def table777(n, seed, ks):
    rng = random.Random(seed); b0 = ring777(0, n, rng=rng); rows = []
    for k in ks:
        u = k / n; rows.append((u, ring777(k, n, rng=rng) / b0 if b0 else float('nan'), math.sqrt(max(0, 1 - u * u)), 1 - u))
    return b0, rows
a = {}
for n, seed, ks in ((24, 52, range(0, 25, 2)), (24, 7, range(0, 25, 2)), (12, 52, range(0, 13, 1))):
    b0, rows = table777(n, seed, ks)
    a[f"n{n}_seed{seed}"] = {"base_beats_per_tick": b0, "rows(u,beats_rel,sqrt(1-u2),1-u)": [[round(x, 3) for x in r] for r in rows],
        "max_miss_vs_root": max(abs(r[1] - r[2]) for r in rows), "max_miss_vs_1-u": max(abs(r[1] - r[3]) for r in rows)}
OUT["A_777"] = a

# ---------- B. zigzag walker, even streams (778 block 3), exact formula ----------
def walker_even(rL, rR, N=6, T=300000):
    x = 0; d = 1; cnt = 0; fl = 0
    for t in range(T):
        a0 = math.floor(rL * (x + t)); b0 = math.floor(rR * (t - x))
        x += d
        a1 = math.floor(rL * (x + t + 1)); b1 = math.floor(rR * (t + 1 - x))
        cnt += (a1 - a0) if d == 1 else (b1 - b0)
        if cnt >= N: d = -d; cnt = 0; fl += 1
    return x / T, fl / T
def formula(rL, rR, r):
    v = (rR - rL) / (rR + rL)
    return v, 2 * rL * rR / (r * (rL + rR))     # v sign by direction, rel turns per tick vs rate r
B = []
for r, N in ((0.05, 6), (0.02, 6), (0.1, 3), (0.05, 12)):
    base = walker_even(r, r, N)[1]
    for rule, ks in (("Doppler rL=rk,rR=r/k", (1.5, 2, 3, 4)), ("Galilean rL=r(1+f),rR=r(1-f)", (0.25, 0.5, 0.75)), ("wrong product rL=rk,rR=r/k^2", (1.5, 2, 3))):
        for k in ks:
            if rule.startswith("Doppler"): rL, rR = r * k, r / k
            elif rule.startswith("Galilean"): rL, rR = r * (1 + k), r * (1 - k)
            else: rL, rR = r * k, r / (k * k)
            v, b = walker_even(rL, rR, N); b = b / base
            vf, bf = formula(rL, rR, r)
            B.append({"r": r, "N": N, "rule": rule, "k_or_f": k, "v_meas": round(abs(v), 4), "v_formula": round(abs(vf), 4),
                      "rel": round(b, 4), "rel_formula": round(bf, 4), "sqrt(1-v2)": round(math.sqrt(max(0, 1 - v * v)), 4), "1-v2": round(1 - v * v, 4),
                      "rel/sqrt(1-v2)": round(b / math.sqrt(1 - v * v), 4), "sqrt(rL rR)/r": round(math.sqrt(rL * rR) / r, 4)})
OUT["B_even_walker"] = B

# ---------- C. random Bernoulli background (781), seeds, r, N ----------
def walker_rand(rL, rR, N, T, seed):
    rng = np.random.default_rng(seed); U = int(2 * T + 10)
    L = rng.random(U) < rL; R = rng.random(U) < rR
    cL = np.concatenate([[0], np.cumsum(L)]).tolist(); cR = np.concatenate([[0], np.cumsum(R)]).tolist()
    u = 0; w = 0; d = 1; cnt = 0; fl = 0; x = 0
    for t in range(T):
        if d == 1: cnt += cL[u + 2] - cL[u]; u += 2
        else: cnt += cR[w + 2] - cR[w]; w += 2
        x += d
        if cnt >= N: d = -d; cnt = 0; fl += 1
    return x / T, fl / T
C = []
def runC(r, N, T, seeds, ks, label):
    base = np.mean([walker_rand(r, r, N, T, s)[1] for s in seeds])
    for k in ks:
        res = [walker_rand(r * k, r / k, N, T, s) for s in seeds]
        v = np.mean([p for p, q in res]); b = np.mean([q for p, q in res]) / base
        sd = [ (q / base) - math.sqrt(1 - p * p) for p, q in res]
        C.append({"label": label, "r": r, "N": N, "T": T, "seeds": list(seeds), "k": k, "v": round(abs(v), 4), "rel": round(b, 4),
                  "sqrt(1-v2)": round(math.sqrt(1 - v * v), 4), "diff": round(b - math.sqrt(1 - v * v), 4), "single-seed max |diff|": round(max(abs(x) for x in sd), 4)})
runC(0.05, 6, 300000, range(4), (1.25, 1.5, 2, 2.5, 3, 4), "781 as in notebook")
runC(0.05, 6, 300000, range(4, 12), (2, 4), "other seeds 4..11")
runC(0.02, 6, 300000, range(4), (2, 4), "r=0.02")
runC(0.2, 6, 300000, range(4), (2, 4), "r=0.2")
runC(0.05, 2, 300000, range(4), (2, 4), "N=2")
runC(0.05, 24, 300000, range(4), (2, 4), "N=24")
OUT["C_random_walker"] = C

# ---------- D. run 782: falling ----------
def fall(power, M=200.0, x0=4000.0, rho=0.05, N=6, nwalk=60, Tmax=12000, seed=8, sign=+1, stop=2.3):
    """sign=+1: block 1's convention (inward leg meets the dense stream); sign=-1: block 2's convention as printed."""
    rng = np.random.default_rng(seed)
    x = np.full(nwalk, x0); d = -np.ones(nwalk); cnt = np.zeros(nwalk); alive = np.ones(nwalk, bool)
    X = []; flips = []
    for t in range(Tmax):
        v = -np.minimum((2 * M / np.maximum(x, 1e-9)) ** power, 0.999)
        k = np.sqrt((1 + v) / (1 - v))
        if sign == 1: rR = rho / k; rL = rho * k
        else: rR = rho * k; rL = rho / k
        p = 2 * np.where(d == 1, rL, rR)
        hit = rng.random(nwalk) < p
        cnt += hit; x = x + d
        fl = cnt >= N; d = np.where(fl, -d, d); cnt = np.where(fl, 0, cnt); flips.append(fl.copy()); X.append(x.copy())
        if np.mean(x) < stop * M: break
    return np.array(X), np.array(flips)
def euler(power, M=200.0, x0=4000.0, T=12000, stop=2.3):
    x = x0; out = [x]
    for t in range(T):
        x -= min((2 * M / x) ** power, 0.999); out.append(x)
        if x < stop * M: break
    return np.array(out)
def newton(t, M=200.0, x0=4000.0):
    q = x0 ** 1.5 - 1.5 * math.sqrt(2 * M) * t
    return q ** (2 / 3) if q > 0 else float('nan')
D = []
for power, sign, seed in ((0.5, 1, 8), (0.5, -1, 8), (0.5, -1, 9), (0.5, -1, 10), (0.75, -1, 8), (0.25, -1, 8)):
    X, F = fall(power, sign=sign, seed=seed); m = X.mean(axis=1); E = euler(power)
    T = min(len(m), len(E))
    ts = [int(i) for i in np.linspace(0, T - 1, 8)]
    rows = [(t, round(float(m[t]), 1), round(float(E[t]), 1), round(newton(t), 1) if not math.isnan(newton(t)) else None) for t in ts]
    dE = max(abs(m[t] - E[t]) / E[t] for t in range(T))
    dE_far = max([abs(m[t] - E[t]) / E[t] for t in range(T) if E[t] > 10 * 200.0] or [float('nan')])
    dN = max(abs(m[t] - newton(t)) / newton(t) for t in range(T) if not math.isnan(newton(t)))
    D.append({"flow power p": power, "sign": sign, "seed": seed, "ticks run": len(m), "end x": round(float(m[-1]), 1),
              "rows (t, walkers' mean x, own flow integrated, Newton from rest at x0)": rows,
              "max rel gap to OWN flow": round(float(dE), 4), "max rel gap to OWN flow while own x > 10M": round(float(dE_far), 4), "max rel gap to Newton's law": round(float(dN), 4)})
OUT["D_fall"] = D

# ---------- E. run 783: heat only at meetings, exhaustive ----------
def nor_table(n):
    outs = {}
    for ins in itertools.product((0, 1), repeat=n):
        o = int(not any(ins)); outs.setdefault(o, []).append(ins)
    return {o: len(v) for o, v in outs.items()}
E_ = {"truth tables: output value -> number of input tuples": {n: nor_table(n) for n in (1, 2, 3, 4)}}
def ring(n, off): return [[off + (i - 1) % n] for i in range(n)]
def nu(e=False):
    ins = [[1], [0]] + ring(3, 2) + [[0, 9]] + ring(8, 6) + ring(4, 14)
    ins[14].append(5); ins[6].append(17)
    if e: ins[14].append(1)
    return ins
def image_bits(ins):
    n = len(ins); img = set()
    for s in range(1 << n):
        bits = [(s >> i) & 1 for i in range(n)]
        t = 0
        for i in range(n):
            if not any(bits[j] for j in ins[i]): t |= 1 << i
        img.add(t)
    return n, len(img)
def node_heat_uniform(ins):
    # per tick, uniform states: P(out=0) = 1 - 2^-k; heat log2(2^k-1) per zero output of a k>=2-input NOR
    h = 0.0
    for i in ins:
        k = len(i)
        if k >= 2: h += (1 - 2.0 ** -k) * math.log2(2 ** k - 1)
    return h
pieces = {"colour triangle alone": ring(3, 0), "E8 ring alone": ring(8, 0), "latch alone": [[1], [0]], "neutrino": nu(), "electron": nu(True)}
E_["pieces"] = {}
for name, ins in pieces.items():
    n, im = image_bits(ins)
    E_["pieces"][name] = {"nodes": n, "image size of the one-tick map on all 2^n states": im, "bits lost from uniform states (n - log2 image)": round(n - math.log2(im), 4),
                          "per-node count at uniform states": round(node_heat_uniform(ins), 4), "map is a permutation": im == (1 << n)}
OUT["E_783"] = E_

json.dump(OUT, open("sims/run1298/results.json", "w"), indent=1, ensure_ascii=False)
print("done")
