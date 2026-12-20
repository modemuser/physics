"""ratios t/d, He-3/d, He-4/d by kappa on one region; the kappa where He-4/d = 12.72, and t/d, He-3/d there."""
import json
import numpy as np
r = json.load(open("sims/run2359/results.json"))
for form in ("A", "B"):
    for ns in (13, 19):
        key = lambda n: f"{n}|{ns}|{form}"
        if key("helium-4") not in r: continue
        d, t, h3, h4 = (r[key(n)] for n in ("deuteron", "triton", "helium-3", "helium-4"))
        ks = sorted(int(k) for k in d)
        print(f"form {form}, {ns} sites: kappa: t/d He-3/d He-4/d")
        rat = []
        for k in ks:
            k_ = str(k); x = [t[k_] / d[k_], h3[k_] / d[k_], h4[k_] / d[k_]]; rat.append(x)
            print(f"   {k:3d}: " + "  ".join(f"{v:6.2f}" for v in x) + f"   (B: d {d[k_]:.2f}, t {t[k_]:.2f}, He-3 {h3[k_]:.2f}, He-4 {h4[k_]:.2f})")
        rat = np.array(rat); h = rat[:, 2]
        hit = [i for i in range(len(ks) - 1) if (h[i] - 12.72) * (h[i + 1] - 12.72) <= 0]
        if hit:
            i = hit[0]; f = (12.72 - h[i]) / (h[i + 1] - h[i])
            print(f"   He-4/d = 12.72 at kappa ~ {ks[i] + f * (ks[i+1]-ks[i]):.1f}: t/d {rat[i,0] + f*(rat[i+1,0]-rat[i,0]):.2f}, He-3/d {rat[i,1] + f*(rat[i+1,1]-rat[i,1]):.2f}  (measured 3.81, 3.47)")
        else:
            print(f"   He-4/d never reaches 12.72 (max {h.max():.2f})")
