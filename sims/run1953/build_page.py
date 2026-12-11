"""Run 1953: events.html from page_template.html and page_data.json (self-contained; no outside requests)."""
import sys
sys.dont_write_bytecode = True
import os
HERE = os.path.dirname(os.path.abspath(__file__))
tpl = open(os.path.join(HERE, "page_template.html")).read()
data = open(os.path.join(HERE, "page_data.json")).read()
html = tpl.replace("/*DATA*/", data)
low = html.lower()
for wrd in ("machine", "simulation", "computation", "http://", "https://"):
    assert wrd not in low, wrd
open(os.path.join(HERE, "events.html"), "w").write(html)
print("events.html", len(html), "bytes")
