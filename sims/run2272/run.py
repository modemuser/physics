"""Run 2272: many holons on the screen with the lattice's own window; rings of five and ten; the electron's loops."""
import json
from collections import defaultdict
from physics import holonnet as hn

W = hn.window()
print("window corners:", len(W), " area %.6f" % hn.area(W), " circumradius %.6f" % max((x*x+y*y)**.5 for x, y in W),
      " inradius-ish %.6f" % min((x*x+y*y)**.5 for x, y in W))
rs = hn.ring_shares()
print("rings (ends of the five chi shown, of their opposites shown) -> share of shown holons:")
for k, v in sorted(rs.items(), key=lambda kv: -kv[1]):
    print(f"   {k}: {v:.4f}")
out = {"window_corners": len(W), "window_area": hn.area(W), "rings": {str(k): v for k, v in rs.items()}}
for reading in ("tick", "old"):
    ls = hn.loops(reading)
    best = defaultdict(lambda: (0.0, 0.0, 0.0))
    for lp in ls:
        s = hn.shown_share(lp["offsets"], W)
        lp["shown"] = s
        g = lp["gen"]
        if s * float(lp["weight"]) > best[g][2]:
            best[g] = (s, float(lp["weight"]), s * float(lp["weight"]))
    print(f"\nreading {reading}: {len(ls)} loops")
    for L in sorted({lp['L'] for lp in ls}):
        ss = sorted(lp["shown"] for lp in ls if lp["L"] == L)
        print(f"   L={L}: {len(ss)} loops, shown share min {ss[0]:.4f} median {ss[len(ss)//2]:.4f} max {ss[-1]:.4f}")
    if reading == "old":
        for g, (s, w, sw) in sorted(best.items()):
            print(f"   {g}: best loop shown {s:.4f} x weight {w:.4f} = {sw:.5f}")
    out[reading] = [{"gen": str(lp["gen"]), "L": lp["L"], "shown": lp["shown"], "weight": str(lp["weight"])} for lp in ls]
json.dump(out, open("sims/run2272/results.json", "w"), indent=1)
