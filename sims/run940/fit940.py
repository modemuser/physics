"""Post hoc: delta_mem vs x = read spacing / t_half at fixed T; log-linear fit over points well above noise."""
import json, numpy as np
S = json.load(open("results/summary.json"))
out = {}
for N in (3, 8):
    for T in (4, 11, 32):
        pts = [c for c in S["derived"]["collapse"] if c["N"] == N and c["T"] == T]
        red = pts[0]["red"]
        use = [c for c in pts if c["lo"] > 0 and c["y"] > 0 and c["x"] >= 0.3]
        x = np.array([c["x"] for c in use]); y = np.log([c["y"] for c in use])
        b, a = np.polyfit(x, y, 1)
        res = y - (a + b * x)
        xstar = (a - np.log(red)) / -b
        out[f"N{N}_T{T}"] = dict(A=float(np.exp(a)), rate=float(-b), n=len(use), rms_log_res=float(res.std()),
                                 x_star=float(xstar), red=red, xs=x.round(2).tolist(),
                                 cost_thalf=float(T / np.mean([c["theta"] for c in pts if abs(c["x"] - xstar) == min(abs(cc["x"] - xstar) for cc in pts)]) * xstar))
        print(f"N={N} T={T:3d}: δ_mem ≈ {np.exp(a):.3f}·exp(−{-b:.2f}·x) over x={x.min():.2f}–{x.max():.2f} ({len(use)} pts, rms log res {res.std():.2f}); δ_red={red:.4f} → x*={xstar:.2f} t½; mark cost ≈ T/θ̄·x* = {out[f'N{N}_T{T}']['cost_thalf']:.1f} t½")
S["derived"]["fit"] = out
json.dump(S, open("results/summary.json", "w"))
