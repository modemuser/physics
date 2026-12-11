"""Run 928 probe: so(8), one inertia, few lags; times every phase."""
import json, os, sys, time
import numpy as np
import roof928 as r

out = os.path.join(r.HERE, "results", "probe")
os.makedirs(out, exist_ok=True)
alg = sys.argv[1] if len(sys.argv) > 1 else "so8"
T = float(sys.argv[2]) if len(sys.argv) > 2 else 1024
R = int(sys.argv[3]) if len(sys.argv) > 3 else 32
spec = dict(id=f"probe_{alg}", alg=alg, seed=1, rep_seed=1, R=R, dt=0.1, ds=0.5, T=T, burn=100,
            lags=[1, 4, 16, 64, 256, 1024])
t = time.time()
path, secs = r.run_job(spec, out)
z = np.load(path)
res = {"seconds": secs, "integ_seconds": float(z["integ_seconds"]), "D": int(z["D"])}
res["drift_norm"] = float(np.abs(z["N1"] / z["N0"] - 1).max())
res["drift_energy"] = float(np.abs(z["E1"] / z["E0"] - 1).max())
lags = z["lags"] * spec["ds"]
for n in [k[:-3] for k in z.files if k.endswith("_cs")]:
    cs, nu, no = z[n + "_cs"], z[n + "_null"], z[n + "_nori"]
    W = cs.shape[2]
    c = cs.sum(axis=(0, 2)) / (no * cs.shape[0] * W)
    cn = nu.sum(axis=(0, 2)) / (no * cs.shape[0] * W)
    Tn = z[n + "_bits"].shape[0] * 8
    P = z[n + "_hsum"].sum() / (R * W * (z[n + "_gbar"].shape and (int(round(T / 0.5)))))
    et = z[n + "_et"].sum() / (R * int(round(T / 0.5)) * W * (W - 1))
    res[n] = dict(W=W, P=float(P), eq_cov=float(et), lags=lags.tolist(), c=c.tolist(), c_null=cn.tolist(),
                  var_gbar=float(((z[n + "_gbar"] - 0.75) ** 2).mean()))
print(json.dumps(res, indent=1))
json.dump(res, open(os.path.join(out, f"probe_{alg}.json"), "w"), indent=1)
