"""Run 940 report: derived numbers + verdict into results/summary.json (dashboard), printed for the notes."""
import json
import numpy as np

P = "results/summary.json"
S = json.load(open(P))
th = S["thalf"]
der = {"status": {}, "collapse": [], "ei": {}, "repeat": {}, "clean_cost": {}, "plateau": {}}


def status(r):
    if not r["valid"]:
        return "invalid"
    if r["delta_mem_up"] < r["delta_red"]:
        return "clean"
    if r["delta_mem_lo"] > r["delta_red"]:
        return "excess"
    return "unresolved"


for key, G in S["roof"].items():
    rd, N = key.split("_N")
    der["status"][key] = {d: [status(r) for r in rows] for d, rows in G["rows"].items()}
    for d, rows in G["rows"].items():
        for r in rows:
            if r["T"] in (4, 11, 32):
                der["collapse"].append(dict(key=key, rd=rd, N=int(N), delta=int(d), x=int(d) / th[rd], T=r["T"],
                                            y=r["delta_mem"], up=r["delta_mem_up"], lo=r["delta_mem_lo"],
                                            red=r["delta_red"], theta=float(np.mean(r["theta"]))))
    # cluster-rate law at Δ = 1, T >= 11: pooled chi2 of P_trig - P_EI
    rows1 = [r for r in G["rows"]["1"] if r["valid"] and r["T"] >= 11]
    der["ei"][key] = dict(chi2=float(sum(r["chi2_EI"] for r in rows1)), dof=len(rows1) * (int(N) - 1),
                          chi2_T4=G["rows"]["1"][0]["chi2_EI"])
    der["repeat"][key] = dict(delta1=[round(r["repeat"], 3) for r in G["rows"]["1"]],
                              ML=G["rows"]["1"][0]["repeat_ML"],
                              ref_vs_ML=float(np.median([r["delta_ref_vs_ML"] for r in G["rows"]["1"] if r["valid"]])))
    # plateau of the excess at Δ = 1 over T >= 92 (inverse-variance mean of the debiased point)
    pl = [r for r in G["rows"]["1"] if r["valid"] and r["T"] >= 92]
    der["plateau"][key] = dict(T4=G["rows"]["1"][0]["delta_mem"],
                               median_T_ge_92=float(np.median([r["delta_mem"] for r in pl])),
                               min_up_T_ge_92=float(min(r["delta_mem_up"] for r in pl)),
                               red_T92=G["rows"]["1"][9]["delta_red"], red_T3000=G["rows"]["1"][-1]["delta_red"])
    # cost of the first clean setting at T = 4: smallest Δ whose T = 4 cell is clean
    for d, rows in G["rows"].items():
        r = rows[0]
        if status(r) == "clean":
            der["clean_cost"][key] = dict(delta=int(d), tick_tu=0.5 * int(d), tick_over_thalf=int(d) / th[rd],
                                          race_base_ticks=r["dur_base"], race_thalf=r["dur_base"] / th[rd],
                                          b2b_base_ticks=r["b2b_ticks_per_mark"] * int(d),
                                          clean_T=[rr["T"] for rr in rows if status(rr) == "clean"],
                                          excess_T=[rr["T"] for rr in rows if status(rr) == "excess"])
            break

# interpolated Δ/t½ where δ_mem(T=4) crosses δ_red(4) (log-log between bracketing Δ)
der["crossing"] = {}
for key, G in S["roof"].items():
    rd = key.split("_N")[0]
    xs = [(int(d), rows[0]["delta_mem"], rows[0]["delta_red"]) for d, rows in G["rows"].items()]
    for (d0, y0, red), (d1, y1, _) in zip(xs, xs[1:]):
        if y0 >= red > y1:
            y1c = max(y1, 1e-4)
            f = (np.log(y0) - np.log(red)) / (np.log(y0) - np.log(y1c))
            dc = float(np.exp(np.log(d0) + f * (np.log(d1) - np.log(d0))))
            der["crossing"][key] = dict(delta=dc, tick_over_thalf=dc / th[rd], tick_tu=0.5 * dc)
            break

S["derived"] = der
S.pop("label", None)
json.dump(S, open(P, "w"))
print(json.dumps({k: der[k] for k in ("ei", "plateau", "clean_cost", "crossing")}, indent=1))
for key, st in der["status"].items():
    print(key)
    for d, s in st.items():
        print(f"  Δ={d:>3}", " ".join({"clean": "C", "excess": "X", "unresolved": ".", "invalid": "-"}[x] for x in s))
print("repeat", {k: (v["delta1"][0], v["delta1"][-1], round(v["ML"], 3), round(v["ref_vs_ML"], 4)) for k, v in der["repeat"].items()})
print("collapse T=4:")
for c in sorted([c for c in der["collapse"] if c["T"] == 4], key=lambda c: (c["N"], c["x"])):
    print(f"  N={c['N']} {c['rd']:5} Δ={c['delta']:3d} tick/t½={c['x']:.2f} δ_mem={c['y']:.4f} θ̄={c['theta']:.3f}")
