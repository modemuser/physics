import json, os, math
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
R = json.load(open(os.path.join(HERE, "results.json")))["wirings"]
out = {}
for name, W in R.items():
    g = 1.5 if W["kind"] == "b1carry" else 2.0
    glim = g ** (1 / (1 + math.log2(g)))
    bt = W["by_T"]; Ts = sorted(int(t) for t in bt)
    sizes = W["layer_sizes"]
    if W["kind"] == "b1carry": G = W["G"]
    else: G = [2 ** (t + 1) - 1 for t in range(len(sizes))]
    a = {"g": g, "bound_factor": glim}
    for obs in ("mid", "rand0", "rand1", "rand2", "first", "last"):
        tot = [bt[str(T)][obs]["total"] for T in Ts]
        a[f"B_{obs}"] = tot
    a["G"] = G[:len(Ts)]
    a["Gfactor"] = [G[T + 1] / G[T] for T in range(len(Ts) - 1)]
    B = a["B_mid"]; a["ratio_mid"] = [f"{B[T]}/{G[T]}" for T in range(len(Ts))]
    a["factor_mid"] = [B[T + 1] / B[T] for T in range(len(Ts) - 1)]
    a["last_T_B_equals_G"] = max([T for T in range(len(Ts)) if B[T] == G[T]])
    # whole layers, newest-layer stretch
    for k in (0, 1, 2):
        ok = [T for T in Ts if T >= k and all(s in bt[str(T)]["mid"]["whole_layers"] for s in range(T - k, T + 1))]
        a[f"last_T_holds_layers_T-{k}..T"] = max(ok) if ok else None
    a["whole_layers_mid"] = {T: (max(bt[str(T)]["mid"]["whole_layers"]) if bt[str(T)]["mid"]["whole_layers"] else None) for T in Ts}
    a["contiguous_whole_up_to"] = {}
    for T in Ts:
        wl = set(bt[str(T)]["mid"]["whole_layers"]); m = -1
        while m + 1 in wl: m += 1
        a["contiguous_whole_up_to"][T] = m
    a["s_star"] = {T: T / (1 + math.log2(g)) for T in Ts}
    # later value
    n = len(a["factor_mid"]); last = a["factor_mid"][-(n // 3):]
    later = float(np.median(last)); a["later_value_median_last_third"] = later; a["later_over_bound"] = later / glim
    a["factor_min_max_last_third"] = [min(last), max(last)]
    # first T from which the factor stays within 5 percent of later value
    f = a["factor_mid"]; Tst = None
    for T in range(len(f)):
        if all(abs(x / later - 1) <= 0.05 for x in f[T:]): Tst = T; break
    a["T_within5pct_for_good"] = Tst
    Tst2 = None
    for T in range(len(f)):
        if all(abs(x / later - 1) <= 0.02 for x in f[T:]): Tst2 = T; break
    a["T_within2pct_for_good"] = Tst2
    # paths
    paths = [bt[str(T)]["mid"].get("paths") for T in Ts]
    a["paths_mid"] = paths
    pp = [(T, p) for T, p in zip(Ts, paths) if p]
    a["log2_paths_over_T"] = {T: math.log2(p) / T for T, p in pp if T > 0}
    a["log2_paths_increments"] = {pp[i][0]: math.log2(pp[i][1] / pp[i - 1][1]) for i in range(1, len(pp))}
    a["paths_min"] = {T: bt[str(T)].get("paths_min") for T in Ts}; a["paths_max"] = {T: bt[str(T)].get("paths_max") for T in Ts}
    a["paths_zero_gates"] = {T: bt[str(T)].get("paths_zero_gates") for T in Ts}
    a["first_nor_in_k_inputs"] = {T: bt[str(T)].get("first_nor_in_k_inputs") for T in Ts if "first_nor_in_k_inputs" in bt[str(T)]}
    # widest layer for mid
    wid = {}
    for T in Ts:
        pl = bt[str(T)]["mid"]["per_layer"]
        if "..." in pl: continue
        m = max(pl); s = pl.index(m); wid[T] = dict(widest_layer=s, width=m, layer_size=sizes[s], share=f"{m}/{sizes[s]}", s_over_T=(s / T if T else None))
    a["widest_mid"] = wid
    a["all_observers"] = W["all_observers"]
    a["overlap"] = W["overlap"]
    out[name] = a
json.dump(out, open(os.path.join(HERE, "analysis.json"), "w"), indent=1, default=str)
