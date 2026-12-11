"""writes dashboard.html from progress.json (pattern of sims/run2127/dashboard.html)."""
import json, time
def write():
    P = json.load(open("progress.json"))
    el = (P.get("now", time.time()) - P["started"]) / 60
    rows = "".join(f"<tr><td>{k}</td><td><progress value='{v}' max='1'></progress> {100*v:.0f}%</td></tr>" for k, v in P["stages"].items())
    done = all(v >= 1 for v in P["stages"].values())
    open("dashboard.html", "w").write(f"<!doctype html><meta http-equiv=refresh content=20><title>run2134</title>"
        f"<style>body{{font:14px system-ui;margin:2em}}td{{padding:2px 10px}}</style><h2>run2134: a body from the light machine</h2>"
        f"<p>elapsed {el:.1f} min{' — done' if done else ''}</p><table>{rows}</table>")
if __name__ == "__main__": write()
