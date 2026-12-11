"""Run 935 report: summary numbers + self-contained dashboard_final.html (+ PNG via headless Chrome)."""
import os, json, subprocess
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")


def verdict(v, se, pred):
    if not np.isfinite(v):
        return "n/a"
    z = abs(v - pred) / se
    if z <= 2 and se < 0.1 * abs(pred):
        return "match"
    if z > 3:
        return "fails"
    return "inconclusive"


def main():
    D = json.load(open(os.path.join(RES, "live.json")))
    from run935 import fit_fall, fit_drift, C
    for part in ("fall", "variants"):          # refit from the stored curves (fit code is the current one)
        for r in D.get(part, []):
            r["fit"] = fit_fall(r, tmax=r["a"] / (2 * C))
            r["drift"] = fit_drift(r)
    from run935 import fit_shapiro
    for r in D["light"]:                      # add the b-range spread (bmin 8/16/32) as a systematic
        ks = [fit_shapiro(r, bmin=b)["with_1/b"]["kappa"] for b in (8, 16, 32)]
        k = r["fit"]["with_1/b"]
        k["kappa_stat"] = k["kappa_se"]
        k["kappa_se"] = float(np.hypot(k["kappa_se"], max(ks) - min(ks)))
    lines = []
    # light
    for r in D["light"]:
        k = r["fit"]["with_1/b"]; k0 = r["fit"]["leading_only"]
        pred = 4 if r["mode"] == "A" else 2
        dm = max(x["defl_max"] for x in r["rows"])
        loc = [t["kappa_local"] for t in r["fit"]["tilt"] if t["b"] >= 16]
        lines.append(f"LIGHT Q={r['Q']} mode={r['mode']}: walker deflection max {dm:.1e} rad, dir changes "
                     f"{r['dir_changes']} -> walker bending coefficient 0 vs pred 4 (fails); front kappa (stat+b-range) = "
                     f"{k['kappa']:.4f} +- {k['kappa_se']:.4f} (leading-only {k0['kappa']:.4f}) vs {pred}: "
                     f"{verdict(k['kappa'], k['kappa_se'], pred)}; local tilt kappa (b>=16) mean "
                     f"{np.mean(loc):.3f} sd {np.std(loc):.3f}")
        dev = [abs(x["delay"] - x["pred_sum"]) for x in r["rows"]]
        lines.append(f"   delay vs discrete-sum prediction: max |diff| {max(dev):.4f} steps (delays up to "
                     f"{max(x['delay'] for x in r['rows']):.2f})")
    # fall
    F = D["fall"]
    lines.append("FALL (inward-positive g_eff/g_N; GR +1, prior -2/3 at m->0):")
    for Q in (0.6, 1.2):
        for ax in ("axis", "diag"):
            for a in sorted({r["a"] for r in F if r["axis"] == ax}):
                rr = [r for r in F if r["Q"] == Q and r["axis"] == ax and r["a"] == a]
                s = "  ".join(f"m={r['m']}: {r['fit']['ratio']:+.3f}+-{r['fit']['ratio_se']:.3f}" for r in rr)
                lines.append(f"  Q={Q} {ax} a={a:.1f}: {s}")
    # equivalence: chi2 of ratios across m vs their mean, per (Q, axis, a)
    lines.append("EQUIVALENCE (ratio_m - ratio_0 in sigma; 0 = equal fall):")
    for Q in (0.6, 1.2):
        for ax in ("axis", "diag"):
            for a in sorted({r["a"] for r in F if r["axis"] == ax}):
                rr = {r["m"]: r["fit"] for r in F if r["Q"] == Q and r["axis"] == ax and r["a"] == a}
                if 0.0 not in rr:
                    continue
                z = [(m, (rr[m]["ratio"] - rr[0.0]["ratio"]) / np.hypot(rr[m]["ratio_se"], rr[0.0]["ratio_se"]))
                     for m in sorted(rr) if m > 0]
                lines.append(f"  Q={Q} {ax} a={a:.1f}: " + "  ".join(f"m={m}: {zz:+.1f}s" for m, zz in z))
    # m = 0 prior check: pooled
    m0 = [r["fit"] for r in F if r["m"] == 0.0 and np.isfinite(r["fit"]["ratio"])]
    w = np.array([1 / f["ratio_se"] ** 2 for f in m0]); v = np.array([f["ratio"] for f in m0])
    lines.append(f"m=0 pooled ratio {np.sum(w * v) / w.sum():+.4f} +- {1 / np.sqrt(w.sum()):.4f} (prior -0.667; "
                 f"per-a values above)")
    lines.append("LATE DRIFT (outward +, per step) and drift*m:")
    for r in F:
        if r["Q"] == 1.2 and r["axis"] == "axis" and r["m"] > 0:
            lines.append(f"  a={r['a']:.0f} m={r['m']}: v={r['drift']['v']:+.2e}+-{r['drift']['v_se']:.1e}  "
                         f"v*m={r['drift']['v'] * r['m']:+.2e}  (|grad U| = {r['gN'] / 3:.2e})")
    # orbits
    lines.append("ORBITS (tangential launch, Q=1.2):")
    for r in D["orbit"]:
        dr = np.array(r["dr"]); t = np.array(r["t"])
        # periodicity: does r_field - r_ctrl oscillate? count sign changes of its derivative (smoothed)
        lines.append(f"  a={r['a']:.1f} m={r['m']}: bound field {r['bound_field']:.3f} ctrl {r['bound_ctrl']:.3f}; "
                     f"<dr> at t=100: {dr[t == 100][0]:+.3f}, end {dr[-1]:+.3f}+-{r['dr_se'][-1]:.3f}; "
                     f"min r field {r['min_r_field']:.1f}")
    for r in D["variants"]:
        lines.append(f"VARIANT {r['mode']}/{r['flip']} m={r['m']}: ratio {r['fit']['ratio']:+.3f}+-"
                     f"{r['fit']['ratio_se']:.3f}, drift {r['drift']['v']:+.2e}")
    txt = "\n".join(lines)
    open(os.path.join(RES, "summary.txt"), "w").write(txt)
    print(txt)

    D["status"] = dict(msg="Final. " + D.get("final_msg", ""))
    html = open(os.path.join(HERE, "dashboard.html")).read()
    html = html.replace("const INLINE = null; /*INLINE_DATA*/", "const INLINE = " + json.dumps(D) + ";")
    out = os.path.join(RES, "dashboard_final.html")
    open(out, "w").write(html)
    chrome = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"
    if os.path.exists(chrome):
        subprocess.run([chrome, "--headless=new", "--disable-gpu", "--hide-scrollbars", "--window-size=1400,2000",
                        f"--screenshot={os.path.join(RES, 'dash_final.png')}", "file://" + out],
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=60)


if __name__ == "__main__":
    main()
