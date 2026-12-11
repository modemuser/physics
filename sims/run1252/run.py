"""Run 1252: one meeting counter kept over all pairs, settings switched pair by pair.
The only random draws are the experimenter's choice of settings (numpy RandomState, fixed seeds).
Nothing inside the model is random: carry rule only."""
import json, math
import numpy as np

A0, A1, B0, B1 = 0.0, math.pi / 4, math.pi / 8, 3 * math.pi / 8
SA = [A0, A0, A1, A1]; SB = [B0, B1, B0, B1]          # setting pair k = (SA[k], SB[k])
FEED = [math.cos(b - a) ** 2 for a, b in zip(SA, SB)]
COS2 = [math.cos(2 * (b - a)) for a, b in zip(SA, SB)]
SIG = [1, -1, 1, 1]
NS = [8, 100, 1000, 10000, 100000]


def step(c, f):
    if c + f >= 1.0 - 1e-12:
        return 1, c + f - 1.0
    return 0, c + f


def run_K(pat):
    c, out = 0.0, np.empty(len(pat), dtype=np.int8)
    for i, k in enumerate(pat):
        out[i], c = step(c, FEED[k])
    return out


def run_F4(pat):
    c = [0.0] * 4; out = np.empty(len(pat), dtype=np.int8)
    for i, k in enumerate(pat):
        out[i], c[k] = step(c[k], FEED[k])
    return out


def run_F(pat):
    return np.array([step(0.0, FEED[k])[0] for k in pat], dtype=np.int8)


def run_Kblock(pat, nblocks=4):      # QUA-088's case: a fresh counter in each fixed-setting block
    out = np.empty(len(pat), dtype=np.int8); n = len(pat)
    edges = [round(j * n / nblocks) for j in range(nblocks + 1)]
    for j in range(nblocks):
        out[edges[j]:edges[j + 1]] = run_K(pat[edges[j]:edges[j + 1]])
    return out


def A_marks(n):                      # carry stream fed 1/2: 0,1,0,1...
    c, out = 0.0, np.empty(n, dtype=np.int8)
    for i in range(n):
        out[i], c = step(c, 0.5)
    return out


def pm(x): return 2 * x.astype(int) - 1


def patterns(n, seed=0):
    P = {}
    P["blocks"] = np.repeat([0, 1, 2, 3], [round((j + 1) * n / 4) - round(j * n / 4) for j in range(4)])
    for nm, order in [("cycle0123", [0, 1, 2, 3]), ("cycle0213", [0, 2, 1, 3]), ("cycle0321", [0, 3, 2, 1])]:
        P[nm] = np.array([order[i % 4] for i in range(n)])
    return P


def rand_pat(n, seed):
    return np.random.RandomState(seed).randint(0, 4, n)


def adversary(n):
    """sees K's counter; picks the setting pair that pushes S down most; each pair used >= 1/8 of the time."""
    c = 0.0; cnt = [0] * 4; dev = [0.0] * 4; pat = np.empty(n, dtype=int)
    for i in range(n):
        low = [k for k in range(4) if cnt[k] < i // 8]
        if low:
            k = low[0]
        else:
            gains = []
            for k in range(4):
                one, _ = step(c, FEED[k])
                gains.append(-SIG[k] * (one - FEED[k]))
            k = int(np.argmax(gains))
        one, c = step(c, FEED[k]); cnt[k] += 1; pat[i] = k
    return pat


def measure(pat, s):
    n = len(pat); A = A_marks(n); B = pm(A) * pm(s)       # B's mark = A's or its opposite
    r = {}
    nk = [int((pat == k).sum()) for k in range(4)]
    E = [float(np.mean(pm(s)[pat == k])) if nk[k] else None for k in range(4)]
    dev = [float(s[pat == k].sum() - nk[k] * FEED[k]) for k in range(4)]
    r["n_k"] = nk; r["E"] = E; r["dev"] = dev
    r["S"] = None if None in E else E[0] - E[1] + E[2] + E[3]
    r["maxerr"] = None if None in E else max(abs(E[k] - COS2[k]) for k in range(4))
    # single places: share of ones
    sh = lambda x, m: float(np.mean(x[m] == 1)) if m.sum() else None
    Aone = (A == 1); Bone = (B == 1)
    r["A_share_by_a"] = [sh(Aone, np.isin(pat, [0, 1])), sh(Aone, np.isin(pat, [2, 3]))]
    r["A_share_by_ab"] = [sh(Aone, pat == k) for k in range(4)]
    r["B_share_by_b"] = [sh(Bone, np.isin(pat, [0, 2])), sh(Bone, np.isin(pat, [1, 3]))]
    r["B_share_by_ab"] = [sh(Bone, pat == k) for k in range(4)]
    return r


def prefix_dev(pat, s):          # max over prefixes of max_k |dev_k|
    d = np.zeros(4); m = 0.0
    for k, x in zip(pat, s):
        d[k] += x - FEED[k]; m = max(m, np.abs(d).max())
    return float(m)


res = {"settings": {"feed": FEED, "cos2": COS2}}
COUNTERS = {"K": run_K, "F4": run_F4, "F": run_F}

# ---- fixed patterns and adversary
fixed = {}
for n in NS:
    P = patterns(n); P["adversary"] = adversary(n) if n <= 10000 else None
    for pn, pat in P.items():
        if pat is None: continue
        for cn, fn in COUNTERS.items():
            fixed[f"{pn}|{cn}|{n}"] = measure(pat, fn(pat))
        if pn == "blocks":
            sb = run_Kblock(pat); fixed[f"blocks|Kreset|{n}"] = measure(pat, sb)
            fixed[f"blocks|Kreset|{n}"]["equals_F4_stream"] = bool((sb == run_F4(pat)).all())
res["fixed"] = fixed
# adversary at 100000 (slower: 1e5 steps x4)
pat = adversary(100000)
for cn, fn in COUNTERS.items():
    res["fixed"][f"adversary|{cn}|100000"] = measure(pat, fn(pat))

# ---- random switching, seeds 0..9
rnd = {}
for n in NS:
    for cn, fn in COUNTERS.items():
        Ss, errs, devs, Ashare, Bshare, Bab = [], [], [], [], [], []
        undefined = 0
        for seed in range(10):
            pat = rand_pat(n, seed); m = measure(pat, fn(pat))
            if m["S"] is None: undefined += 1
            else: Ss.append(m["S"]); errs.append(m["maxerr"])
            devs.append(m["dev"]); Ashare.append(m["A_share_by_a"]); Bshare.append(m["B_share_by_b"]); Bab.append(m["B_share_by_ab"])
        rnd[f"{cn}|{n}"] = {"S_mean": float(np.mean(Ss)) if Ss else None, "S_min": float(min(Ss)) if Ss else None,
                            "S_max": float(max(Ss)) if Ss else None, "S_undefined_seeds": undefined,
                            "maxerr_mean": float(np.mean(errs)) if errs else None,
                            "dev_max_abs": float(np.abs(devs).max()), "dev_rms": float(np.sqrt(np.mean(np.square(devs)))),
                            "A_share_by_a_mean": np.nanmean(np.array(Ashare, dtype=float), axis=0).tolist(),
                            "B_share_by_b_mean": np.nanmean(np.array(Bshare, dtype=float), axis=0).tolist(),
                            "B_share_by_ab_mean": np.nanmean(np.array(Bab, dtype=float), axis=0).tolist()}
res["random"] = rnd

# ---- scatter exponent (random switching, 10 seeds, rms of dev_k), K and F4; max over prefixes for K at 10000
exp = {}
for cn in ["K", "F4"]:
    xs = [n for n in NS[1:]]; ys = [rnd[f"{cn}|{n}"]["dev_rms"] for n in xs]
    slope = float(np.polyfit(np.log(xs), np.log(ys), 1)[0])
    exp[cn] = {"N": xs, "dev_rms": ys, "loglog_slope": slope, "sqrt_scale_sqrt(N*f(1-f)/4)": [math.sqrt(n * 0.8536 * 0.1464 / 4) for n in xs]}
pat = rand_pat(10000, 0)
exp["K_prefix_max_dev_N10000_seed0"] = prefix_dev(pat, run_K(pat))
exp["F4_prefix_max_dev_N10000_seed0"] = prefix_dev(pat, run_F4(pat))
res["scatter"] = exp

# ---- order dependence: swap neighbouring pairs of different settings (random pattern N=1000 seed 0)
n = 1000; pat = rand_pat(n, 0); base = {cn: fn(pat) for cn, fn in COUNTERS.items()}
Abase = A_marks(n); od = {}
rs = np.random.RandomState(99); idxs = [i for i in rs.randint(0, n - 1, 200) if pat[i] != pat[i + 1]][:40]
for cn, fn in COUNTERS.items():
    chg, last, Bchg, Achg = [], [], [], []
    for i in idxs:
        p2 = pat.copy(); p2[i], p2[i + 1] = pat[i + 1], pat[i]
        s2 = fn(p2); perm = np.arange(n); perm[i], perm[i + 1] = i + 1, i   # original pair j is at place perm[j]
        sid = s2[perm]                      # marks by pair identity
        d = np.nonzero(sid != base[cn])[0]
        chg.append(len(d)); last.append(int(d.max() - i) if len(d) else 0)
        A2 = A_marks(n)[perm]; B1 = pm(Abase) * pm(base[cn]); B2 = pm(A2) * pm(sid)
        Bchg.append(int((B1 != B2).sum())); Achg.append(int((A2 != Abase).sum()))
    od[cn] = {"swaps": len(idxs), "same_marks_changed_mean": float(np.mean(chg)), "same_marks_changed_max": int(max(chg)),
              "same_marks_changed_min": int(min(chg)), "B_marks_changed_mean": float(np.mean(Bchg)),
              "A_marks_changed_mean": float(np.mean(Achg)), "reach_after_swap_mean": float(np.mean(last))}
res["order"] = od

# ---- functional blindness: A's marks with different b sequences; B's marks with a changed
n = 1000; pat = rand_pat(n, 0)
pat_b_flipped = np.array([k ^ 1 for k in pat])           # flip every b
pat_a_flipped = np.array([k ^ 2 for k in pat])           # flip every a
A = A_marks(n)
res["blind"] = {"A_marks_depend_on_b_or_a": False, "note": "A's stream is the carry stream of a counter fed 1/2: same for every pattern (by construction)",
                "B_marks_changed_when_every_a_flipped_K": int(((pm(A) * pm(run_K(pat))) != (pm(A) * pm(run_K(pat_a_flipped)))).sum()),
                "B_marks_changed_when_every_b_flipped_K": int(((pm(A) * pm(run_K(pat))) != (pm(A) * pm(run_K(pat_b_flipped)))).sum()),
                "of": n}
json.dump(res, open(__file__.replace("run.py", "results.json"), "w"), indent=1, default=float)
print("done")
