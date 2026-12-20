import json
r = json.load(open("sims/run2362/results.json"))
for arm in ("S", "F"):
    for fv in ("A-W", "A-N", "B-W", "B-N"):
        k = lambda n: f"motion|{arm}|{fv}|{n}"
        if k("helium-4") not in r: continue
        d, t, h3, h4 = (r[k(n)] for n in ("deuteron", "triton", "helium-3", "helium-4"))
        print(f"{arm} {fv}: kappa  t/d  He-3/d  He-4/d   (B: d, t, He-3, He-4)")
        prev = None
        for kp in d:
            if d[kp] <= 0: print(f"   {kp:>5}: deuteron unbound ({d[kp]})"); continue
            x = (t[kp] / d[kp], h3[kp] / d[kp], h4[kp] / d[kp])
            print(f"   {kp:>5}: {x[0]:5.2f} {x[1]:6.2f} {x[2]:7.2f}   ({d[kp]:.2f}, {t[kp]:.2f}, {h3[kp]:.2f}, {h4[kp]:.2f})")
            if prev and (prev[1][2] - 12.72) * (x[2] - 12.72) <= 0:
                f = (12.72 - prev[1][2]) / (x[2] - prev[1][2])
                print(f"      He-4/d = 12.72 between kappa {prev[0]} and {kp}: t/d {prev[1][0] + f*(x[0]-prev[1][0]):.2f}, He-3/d {prev[1][1] + f*(x[1]-prev[1][1]):.2f}  (measured 3.81, 3.47)")
            prev = (kp, x)
