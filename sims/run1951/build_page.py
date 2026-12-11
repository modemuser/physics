"""Run 1951: build the local page cloud_without_the_line.html from page_template.html and page_data.json (self-contained, no external requests)."""
import sys
sys.dont_write_bytecode = True
import os, json
HERE = os.path.dirname(os.path.abspath(__file__))
d = json.load(open(os.path.join(HERE, "page_data.json")))
res = json.load(open(os.path.join(HERE, "results.json")))
planes = []
for p in res["E12"]["planes"]:
    ang = "1/3 of a turn" if abs(float(p["angle"]) - 1 / 3) < 1e-9 else f"{float(p['angle']):.6f} of a turn"
    planes.append([ang, f"{p['e8']:.3f}", f"{p['half_axes'][0]:.3f} x {p['half_axes'][1]:.3f}"])
page = dict(ang=d["ang"], a=d["a"], cz=d["cz"], cp=d["cp"], cm=d["cm"], rho=d["rho"], planes=planes)
html = open(os.path.join(HERE, "page_template.html")).read().replace("/*DATA*/", json.dumps(page, separators=(",", ":")))
low = html.lower()
assert not any(w in low for w in ("machine", "simulation", "computation")), "banned word"
assert "http://" not in low and "https://" not in low, "external request"
out = os.path.join(HERE, "cloud_without_the_line.html")
open(out, "w").write(html)
print("written", out, len(html), "bytes")
