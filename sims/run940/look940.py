import json, sys, numpy as np
S = json.load(open("results/summary.json"))
print("t_half", S["thalf"], "jobs", S["n_roof_jobs"])
for key in ("sign_N3", "sign_N8", "share_N3", "share_N8"):
    G = S["roof"][key]; print("\n==", key, "T*:", {d: (v["Tstar"], v["Tpoint"], v["Tmax_valid"]) for d, v in G["tstar"].items()})
    print("Δ   " + " ".join(f"{T:>14}" for T in S["tgrid"][::3]))
    for d, rows in G["rows"].items():
        cells = []
        for r in rows[::3]:
            if not r["valid"]: cells.append(f"{'–':>14}"); continue
            cells.append(f"{r['delta_mem']:.3f}<{r['delta_mem_up']:.3f}|{np.mean(r['theta']):.2f}".rjust(14))
        print(f"{d:>3} " + " ".join(cells))
    print("red " + " ".join(f"{r['delta_red']:>14.5f}" for r in G["rows"]["1"][::3]))
