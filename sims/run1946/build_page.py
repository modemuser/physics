"""Run 1946: writes cold_start.html (one self-contained local page) from page_data.json and play_d.json."""
import sys
sys.dont_write_bytecode = True
import os, json
HERE = os.path.dirname(os.path.abspath(__file__))
D = json.load(open(os.path.join(HERE, "page_data.json")))
PD = json.load(open(os.path.join(HERE, "play_d.json")))
D.pop("cloud", None); D.pop("logsize", None)
D["clouds"] = json.load(open(os.path.join(HERE, "page_clouds.json")))
D["dtable"] = [r for r in PD["table"] if -8 <= r[0] <= 4]
tpl = open(os.path.join(HERE, "page_template.html")).read()
html = tpl.replace("/*DATA*/", json.dumps(D, separators=(",", ":")))
for w in ("machine", "simulation", "computation"):
    assert w not in html.lower(), w
open(os.path.join(HERE, "cold_start.html"), "w").write(html)
print("cold_start.html", len(html), "bytes")
