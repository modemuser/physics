"""Run 1322, addendum written after the period-4 scan: the cubic and quartic of the two other one-band
period-4 order patterns (the scan found them; this only reads their massless law)."""
import importlib.util, json, sys
spec = importlib.util.spec_from_file_location("r", __file__.replace("extra_period4.py", "run.py"))
# run.py runs everything on import; copy only the series code instead
src = open(__file__.replace("extra_period4.py", "run.py")).read().split("# ---------------------------------------------------------------- numerics")[0]
ns = {}; exec(src, ns)
out = {}
for pat in (["xyz", "xyz", "zyx", "zyx"], ["xyz", "zyx", "xyz", "zyx"], ["xyz", "zyx", "zyx", "xyz"]):
    for hand in (1, 2):
        s = ns["E2_series"](pat, hand)
        out[",".join(pat) + f" hand{hand}"] = {n: str(s[n]) for n in (2, 3, 4, 5)}
        print(pat, hand, {n: str(s[n]) for n in (2, 3, 4, 5)}, flush=True)
json.dump(out, open(__file__.replace(".py", ".json"), "w"), indent=1)
