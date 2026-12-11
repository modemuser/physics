"""Run 949 report: results/summary.txt and a self-contained results/dashboard_final.html (live.json embedded)."""
import os, json
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")


def load(name):
    try:
        return json.load(open(os.path.join(RES, name + ".json")))
    except Exception:
        return None


def main():
    L = []
    pf, pl, p3 = load("probe2_fall"), load("probe2_light"), load("probe2_3d")
    if pf:
        L.append("PROBE v2 — fall from rest (2D plane), lambda_ray = measured / walk's own rays (1 = falls as predicted)")
        for r in pf:
            f = r["full"]
            L.append(f"  a={r['a']:3d} {'diag' if r['diag'] else 'axis'} m={r['m']} w={r['w']}: {f['lam']:.4f} ± {f['lam_se']:.4f} "
                     f"[{f['verdict']}]  g/gN={f['g_over_gN']:.3f} (rays {f['ray_g_over_gN']:.3f}); vs GR rays {f['lam_gr']:.3f}; "
                     f"clock {r['clock']['lam']:.4f}; edge {r['edge']:.1e}")
    if pl:
        L.append("PROBE v2 — light (Weyl), kappa_eff = 4*lambda_L (clock only 2*lambda)")
        for r in pl:
            f, c = r["full"], r["clock"]
            L.append(f"  b={r['b']} k0={r['k0']} w={r['w']}: kappa_eff {f['kappa_eff']:.3f} ± {f['kappa_eff_se']:.3f} [{f['verdict']}]; "
                     f"clock {c['kappa_eff']:.3f} ± {c['kappa_eff_se']:.3f} [{c['verdict']}]; rays full/clock "
                     f"{r['ray_ratio_full_clock']:.3f}; edge {r['edge']:.1e}")
    if p3:
        L.append("PROBE v2 — 3D check")
        for k, r in p3.items():
            f = r["full"]
            L.append(f"  {k}: lambda {f['lam']:.4f} ± {f['lam_se']:.4f} [{f['verdict']}]; edge {r['edge']:.1e}")
    c3 = load("check3d_fall")
    if c3:
        L.append("3D vs 2D fall (adaptive box)")
        for k, r in c3.items():
            f = r["full"]
            L.append(f"  {k}: lambda_ray {f['lam']:.4f} ± {f['lam_se']:.4f} [{f['verdict']}]; g/gN {f['g_over_gN']:.3f} (rays {f['ray_g_over_gN']:.3f}); edge {r['edge']:.1e}")
    for nm in ("A", "B"):
        o = load("orbit" + nm)
        if not o:
            continue
        L.append(f"ORBIT {nm}: M={o['params']['M']} a={o['params']['a']} m={o['params']['m']} w={o['params']['w']}")
        for md in ("full", "clock"):
            if md not in o:
                continue
            q = o[md]; st = q["stats"]; se = q["se"]; R = q["rays"]
            g = lambda d, k: d.get(k, float("nan"))
            L.append(f"  {md}: precession {g(st,'prec'):.4f} ± {g(se,'prec'):.4f} rad/orbit (rays {g(R['lat'],'prec'):.4f}, GR rays "
                     f"{g(R['gr'],'prec'):.4f}, point GR {g(R['point_gr'],'prec'):.4f}, 6piM/a(1-e^2) {g(st,'prec_gr'):.4f}) "
                     f"[{q.get('verdict_prec','')}]; period {g(st,'period'):.1f} ± {g(se,'period'):.1f} (rays {g(R['lat'],'period'):.1f}) "
                     f"[{q.get('verdict_period','')}]; Kepler {g(st,'kepler'):.4f} (rays {g(R['lat'],'kepler'):.4f}, point GR "
                     f"{g(R['point_gr'],'kepler'):.4f}); e {g(st,'e'):.3f}; edge {q['edge']:.1e}")
    for part in ("equiv", "ticks"):
        E = load(part)
        if not E:
            continue
        L.append(part.upper())
        for r in E:
            f = r["full"]
            tag = (f"ticked/{r.get('tick_phase', 'random')}" if r.get("ticked") else "smooth")
            L.append(f"  m={r['m']} w={r['w']} eps={r['eps']} {tag}: lambda_ray {f['lam']:.4f} ± {f['lam_se']:.4f} [{f['verdict']}]; "
                     f"g/gN {f['g_over_gN']:.3f} (rays {f['ray_g_over_gN']:.3f}); vs GR rays {f['lam_gr']:.3f}; edge {r['edge']:.1e}")
    Lk = load("leak")
    if Lk:
        L.append("LEAK")
        for r in Lk:
            L.append(f"  gamma={r['gamma']} m={r['m']}: lambda_ray {r['lam']:.4f} ± {r['lam_se']:.4f}; g/gN {r['g_over_gN']:.3f} ± "
                     f"{r['g_over_gN_se']:.3f}; end spread {r['spread_end']:.1f}")
    txt = "\n".join(L)
    open(os.path.join(RES, "summary.txt"), "w").write(txt + "\n")
    print(txt)
    live = open(os.path.join(RES, "live.json")).read()
    html = open(os.path.join(HERE, "dashboard.html")).read()
    html = html.replace("let d; try { d = await (await fetch('results/live.json?' + Date.now())).json(); } catch (e) { document.getElementById('status').textContent = 'no results yet'; return; }",
                        "const d = window.LIVE;")
    html = html.replace("load(); setInterval(load, 5000);", "load();")
    html = html.replace("<script>", "<script>window.LIVE = " + live + ";\n", 1)
    open(os.path.join(RES, "dashboard_final.html"), "w").write(html)
    print("wrote results/summary.txt, results/dashboard_final.html")


if __name__ == "__main__":
    main()
