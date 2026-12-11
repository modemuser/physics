"""Run 928 report: table + verdict into summary.json, live.json refresh, self-contained dashboard_final.html."""
import json
import os
import subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")


def e(x, d=2):
    return "–" if x is None or x != x else f"{x:+.{d}e}"


def slopes(R):
    """Fitted tail power and the range of local log-slopes over the fit window."""
    if R["alpha"] is None:
        return "–"
    loc = [x[1] for x in R["local_slopes"]]
    rng = f" (local {min(loc):.1f}–{max(loc):.1f})" if loc else ""
    return f"{R['alpha']:.2f}{rng}"


def main():
    S = json.load(open(os.path.join(RES, "summary.json")))
    rows = []
    for alg in ("so8", "so16", "e8"):
        for rd, R in S["roof"].get(alg, {}).items():
            rows.append([f"roof {alg}", rd, f"{R['P']:.4f}", e(R.get("eq")), f"{R['t_half']:.2f}",
                         slopes(R),
                         f"{e(R['floor'])} ± {R['floor_err']:.1e}", e(R.get("floor_pred")),
                         f"{R['floor_from']:g}"])
    for L, R in S["box"].items():
        E, O = R["even"], R["odd"]
        rows.append([f"box L={L}", "NAND H tiling", f"{R['P']:.4f}", e(R["eq"]), f"{E['t_half']:.1f}",
                     slopes(E),
                     f"even {e(E['floor'])} / odd {e(O['floor'])}",
                     f"{e(E.get('floor_pred'))} / {e(O.get('floor_pred'))}", f"{E['floor_from']:g}"])
    S["table"] = {"cols": ["system", "readout", "P(heat)", "equal-time pair cov", "t½", "tail power α (local slopes)",
                           "floor measured", "floor predicted", "flat from"],
                  "rows": rows,
                  "note": "Roof lags in time units (|M| = 1), box lags in Margolus steps. Floor predicted: roof = "
                          "law of total covariance with g fitted on conserved values of the stationary law "
                          "(energy + Casimirs for so(n); energy for E8); box = run 924's exact Var g(N). "
                          "Tail power: least-squares slope of log(c − floor) over [2 t½, flat start); local slopes between neighbouring lags in brackets (steepening = faster than a power law)."}
    vp = os.path.join(RES, "verdict.json")
    if os.path.exists(vp):
        S["verdict"] = json.load(open(vp))
    json.dump(S, open(os.path.join(RES, "summary.json"), "w"), indent=1)
    live = json.load(open(os.path.join(RES, "live.json")))
    live["summary"] = S
    live["phase"] = "done"
    json.dump(live, open(os.path.join(RES, "live.json"), "w"))
    html = open(os.path.join(HERE, "dashboard.html")).read()
    html = html.replace('const d=await (await fetch("results/live.json?"+Date.now())).json();',
                        "const d=" + json.dumps(live) + ";")
    html = html.replace("load(); setInterval(load,4000);", "load();")
    out = os.path.join(RES, "dashboard_final.html")
    open(out, "w").write(html)
    chrome = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
    if os.path.exists(chrome):
        subprocess.run([chrome, "--headless=new", "--disable-gpu", "--hide-scrollbars", "--window-size=1260,3000",
                        f"--screenshot={os.path.join(RES, 'dash_final.png')}", "file://" + out],
                       capture_output=True, timeout=120)
    print("wrote", out)


if __name__ == "__main__":
    main()
