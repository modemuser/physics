"""Run 1304 analysis: averages over the deepest layers (n >= 30) and the single-tap exact series. Reads results.json."""
import json, os, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); R = json.load(open(os.path.join(HERE, "results.json")))
PHI2 = (3 - 5 ** .5) / 2; K = R["K"]
A = {"hand": R["hand"]}
for nm in ["b_halves", "b_fold", "b_consecutive", "b_halves_anywire"]:
    L = [e for e in R[nm]["layers"] if e["n"] >= 30]
    r = np.mean([e["r"] for e in L]); ls = np.mean([e["layer_share"] for e in L])
    m = np.mean([e["mixed"]["m"] for e in L]); D = np.mean([e["mixed"]["D"] for e in L])
    ip = np.mean([e["mixed"]["indep_pred"] for e in L]); lc = np.mean([e["w_lag_corr"] for e in L])
    fp = (1 - ls) / (2 - ls)
    A[nm] = dict(layers="30..38", r_taps=r, layer_share=ls, m=m, D=D, indep_pred=ip, w_lag_corr=lc,
                 fixed_pt_of_layer_share=fp, step_m=m * (1 - m), step_at_fixed_pt=fp * (1 - fp),
                 sd_noise_estimate=(0.38 * 0.62 / K) ** .5,
                 D_by_layer={e["n"]: e["mixed"]["D"] for e in R[nm]["layers"] if e["n"] in (8, 12, 16, 20, 24, 28, 32, 36)},
                 w_lag_by_layer={e["n"]: e.get("w_lag_corr") for e in R[nm]["layers"] if e["n"] in (8, 12, 16, 20, 24, 28, 32, 36)})
    A[nm]["first_layer_within_0.003_of_layer_fixed_point_for_3_layers_in_a_row"] = next(
        (R[nm]["layers"][i]["n"] for i in range(len(R[nm]["layers"]) - 3)
         if all(abs(R[nm]["layers"][i + j]["mixed"]["m"] - fp) < .003 for j in range(3))), None)
for nm in ["a1", "a2", "a4"]:
    ts = R[nm]["tap_time_shares"]
    A[nm] = dict(layer_shares_first10=[e["layer_share"] for e in R[nm]["layers"][:10]],
                 m_by_layer_first10=[e["mixed"]["m"] for e in R[nm]["layers"][:10]],
                 time_share_of_tap=ts["mean"], taps_alternating=ts["taps_alternating"], K=K,
                 note="every layer is all bits or all ticks; S copies the square wave; time share 1/2, angle step by time share 1/4")
# single exact series
for nm in ["b_halves", "b_fold", "b_consecutive", "a1"]:
    A[nm + "_single"] = dict(w=R[nm]["single_w"], x_off=R[nm]["single_x"]["off"], x_on=R[nm]["single_x"]["on"])
json.dump(A, open(os.path.join(HERE, "analysis.json"), "w"), indent=1)
for nm in ["b_halves", "b_fold", "b_consecutive", "b_halves_anywire"]:
    a = A[nm]; print(nm, {k: (round(v, 5) if isinstance(v, float) else v) for k, v in a.items() if k not in ("D_by_layer", "w_lag_by_layer")})
    print("  D", {k: round(v, 4) for k, v in a["D_by_layer"].items()}); print("  lag", {k: round(v, 3) for k, v in a["w_lag_by_layer"].items()})
for nm in ["b_halves", "b_consecutive", "a1"]:
    for t, s in A[nm + "_single"]["w"].items(): print(nm, "w", t, "".join(map(str, s)), "x_off", "".join(map(str, A[nm + "_single"]["x_off"][t])))
print(R["hand"])
