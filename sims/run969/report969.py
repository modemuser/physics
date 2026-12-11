"""Run 969 report: fits over all finished configs -> results/live.json (dashboard) + results/summary.txt."""
import os, json, glob, time
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
KS = [0.5, 0.9, 0.99]


def mu_axis(k):
    c = k / (1 - k)
    return float(np.arccosh(1 + 2 * c))


def linfit(x, y):
    x, y = np.asarray(x, float), np.asarray(y, float)
    if len(x) < 2:
        return None
    A = np.stack([x, np.ones_like(x)], 1)
    c, res, *_ = np.linalg.lstsq(A, y, rcond=None)
    if len(x) > 2:
        s2 = ((A @ c - y) ** 2).sum() / (len(x) - 2)
        cov = s2 * np.linalg.inv(A.T @ A)
        se = np.sqrt(np.diag(cov))
    else:
        se = [np.nan, np.nan]
    return dict(slope=float(c[0]), icpt=float(c[1]), se=float(se[0]))


def main():
    runs = [json.load(open(f)) for f in sorted(glob.glob(os.path.join(RES, "runs", "*.json")))]
    balls = sorted([r for r in runs if r["kind"] == "ball"], key=lambda r: (r["k"], r["geom"]["R"]))
    boxes = sorted([r for r in runs if r["kind"] == "box"], key=lambda r: (r["k"], r["geom"]["dims"]))
    out = dict(updated=time.strftime("%Y-%m-%d %H:%M:%S"), n_runs=len(runs), balls=[], boxes=[], fits={}, prof={}, dev={})
    for r in balls:
        R = r["geom"]["R"]
        out["balls"].append(dict(R=R, k=r["k"], n=r["n"], M=r["M"], MR=r["M"] / (R + 0.5), gap=r["gap"],
                                 gap_at=r["gap_at"], ident=r["ident_err"], skin_share=r["skin_share"],
                                 face_share=r["face_skin_share"], n_skin=r["n_skin"], n_face=r["n_face_skin"],
                                 hps=r["heat_per_skin_cell"], kM=r["kappaM"]["avg"], kM_mono=r["kappaM"]["mono_formula"],
                                 delta=r["kappaM"]["delta"], kM_link=r["kappa_link"]["area_avg_kM"],
                                 A_over_M=r["fit"]["A_over_M"], Mf_over_M=r["fit"]["Mf_over_M"],
                                 fit_resid=r["fit"]["max_rel_resid"], cg=r["cg_iters"], cg_res=r["cg_res"],
                                 t=r["t_total"], rss=r["maxrss_GB"], layer_Q=r["layer_Q"][:12], layer_n=r["layer_n"][:12],
                                 layer_logw=r["layer_logw_min"][:40]))
    for k in KS:
        B = [b for b in out["balls"] if b["k"] == k]
        if not B:
            continue
        f = {}
        R = np.array([b["R"] for b in B]); M = np.array([b["M"] for b in B])
        g = np.array([b["gap"] for b in B])
        ok = (R >= 16) & (g > 1e-300)
        # ln gap = a - mu R + p ln R
        if ok.sum() >= 3:
            X = np.stack([R[ok], np.log(R[ok]), np.ones(ok.sum())], 1)
            c, *_ = np.linalg.lstsq(X, np.log(g[ok]), rcond=None)
            f["gap_rate"] = float(-c[0]); f["gap_power"] = float(c[1])
            f["gap_rate_last"] = float(-(np.log(g[ok][-1]) - np.log(g[ok][-2])) / (R[ok][-1] - R[ok][-2]))
        f["mu_axis"] = mu_axis(k)
        c_ = k / (1 - k)
        f["mu_diag"] = float(np.sqrt(3) * np.arccosh(2 * (1 + c_) ** (1 / 3) - 1))
        # 2 - M/(R+1/2) ~ a R^-b
        big = R >= 16
        if big.sum() >= 2:
            lf = linfit(np.log(R[big]), np.log(2 - M[big] / (R[big] + 0.5)))
            f["MR_def_exp"] = -lf["slope"]; f["MR_def_coef"] = float(np.exp(lf["icpt"])); f["MR_def_se"] = lf["se"]
            ns = np.array([b["n_skin"] for b in B]); nf = np.array([b["n_face"] for b in B])
            hps = np.array([b["hps"] for b in B])
            lf = linfit(np.log(M[big]), np.log(ns[big])); f["skin_exp"] = lf["slope"]; f["skin_se"] = lf["se"]
            f["skin_coef_last"] = float(ns[big][-1] / M[big][-1] ** 2)
            lf = linfit(np.log(M[big]), np.log(nf[big])); f["face_exp"] = lf["slope"]
            lf = linfit(np.log(M[big]), np.log(hps[big])); f["hps_exp"] = lf["slope"]; f["hps_se"] = lf["se"]
            f["hps_coef_last"] = float(hps[big][-1] * M[big][-1])
            d = np.array([0.25 - b["kM"] for b in B])
            pos = big & (d > 0)
            if pos.sum() >= 2:
                lf = linfit(np.log(R[pos]), np.log(d[pos])); f["kdef_exp"] = -lf["slope"]; f["kdef_se"] = lf["se"]
                f["kdef_coef"] = float(np.exp(lf["icpt"]))
            dm = np.array([0.25 - b["kM_mono"] for b in B])
            pos = big & (dm > 0)
            lf = linfit(np.log(R[pos]), np.log(dm[pos])); f["kdef_mono_exp"] = -lf["slope"]; f["kdef_mono_se"] = lf["se"]
            dl = np.array([0.25 - b["kM_link"] for b in B])
            pos = big & (dl > 0)
            if pos.sum() >= 2:
                lf = linfit(np.log(R[pos]), np.log(dl[pos])); f["klink_def_exp"] = -lf["slope"]
            f["kdef_over_delta2_8_last"] = float((0.25 - B[-1]["kM"]) / (B[-1]["delta"] ** 2 / 8))
        out["fits"][str(k)] = f
        # profile + exterior deviation of the largest ball
        big_r = [r for r in balls if r["k"] == k]
        if big_r:
            rb = big_r[-1]
            out["prof"][str(k)] = dict(R=rb["geom"]["R"], r=rb.get("rad_r"), Q=rb.get("rad_Q"), logw=rb.get("rad_logw"))
            bins = [0, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 2048]
            rows = []
            for lo, hi in zip(bins[:-1], bins[1:]):
                a = [abs(v) for d in rb["dev"] for dr, v in zip(d["dr"], d["rel"]) if lo <= dr < hi]
                b = [abs(v) for d in rb["dev"] for dr, v in zip(d["dr"], d["rel_cub"]) if lo <= dr < hi]
                if a:
                    rows.append(dict(lo=lo, hi=hi, n=len(a), max_rel=max(a), max_rel_cub=max(b)))
            out["dev"][str(k)] = dict(R=rb["geom"]["R"], rows=rows,
                                      rays=[dict(d=d["d"], dr=d["dr"], rel=d["rel"]) for d in rb["dev"]])
    # boxes
    for r in boxes:
        a, b_, c_ = r["geom"]["dims"]
        kl = r["kappa_link"]
        out["boxes"].append(dict(dims=[a, b_, c_], k=r["k"], n=r["n"], M=r["M"], gap=r["gap"], skin_share=r["skin_share"],
                                 kM_link=kl["area_avg_kM"], kM_cond=kl["gauss_conductor_kM"], face=kl.get("face_centre_kM"),
                                 end=kl.get("end_face_centre_kM"), edge=kl.get("mid_edge_kM"), corner=kl.get("corner_kM"),
                                 kmin=kl.get("min_kM"), kmax=kl.get("max_kM"), M_over_L=r["M"] / a, cg=r["cg_iters"], t=r["t_total"]))
    # shape families: extrapolate M/a and kappa-bar M (conductor) to a -> inf (fit in 1/a, last 3 sizes)
    out["shape_limits"] = []
    fams = {}
    for b in out["boxes"]:
        a_, b_, c_ = b["dims"]
        fam = "cube" if a_ == b_ == c_ else f"1x1x{c_ // a_}"
        fams.setdefault((fam, b["k"]), []).append(b)
    for (fam, k), L in sorted(fams.items()):
        L = sorted(L, key=lambda b: b["dims"][0])
        a = np.array([b["dims"][0] for b in L], float)
        MoL = np.array([b["M_over_L"] for b in L])
        kl = np.array([b["kM_link"] for b in L])
        row = dict(fam=fam, k=k, sizes=list(a), MoL=list(MoL), kM_link=list(kl))
        if len(a) >= 3:
            X = np.stack([1 / a[-3:], np.ones(3)], 1)
            c1, *_ = np.linalg.lstsq(X, MoL[-3:], rcond=None)
            c2, *_ = np.linalg.lstsq(X, kl[-3:], rcond=None)
            A_over_a2 = 2 * (1 + 2 * (L[0]["dims"][2] / a_ if False else L[0]["dims"][2] / L[0]["dims"][0]))  # area / a^2
            row.update(MoL_inf=float(c1[1]), kM_cond_inf=float(np.pi * c1[1] ** 2 / (4 * A_over_a2)), kM_link_inf=float(c2[1]),
                       A_over_a2=A_over_a2)
            if fam == "cube":
                row["MoL_textbook"] = 2 * 0.66068
                row["kM_textbook"] = float(np.pi * (2 * 0.66068) ** 2 / 24)
        out["shape_limits"].append(row)
    json.dump(out, open(os.path.join(RES, "live.json"), "w"))
    # summary text
    L = [f"Run 969 summary, {out['updated']}, {len(runs)} configs"]
    for b in out["balls"]:
        L.append(f"ball R={b['R']:3d} k={b['k']:<4} M={b['M']:9.3f} M/(R+.5)={b['MR']:.5f} gap={b['gap']:.3e} skin={b['skin_share']:.4f} "
                 f"nskin={b['n_skin']} hps={b['hps']:.4e} kM={b['kM']:.6f} (mono {b['kM_mono']:.6f}) link={b['kM_link']:.5f} A/M={b['A_over_M']:.4f} cg={b['cg']} t={b['t']:.0f}s")
    for k, f in out["fits"].items():
        L.append(f"k={k}: " + ", ".join(f"{a}={v:.4g}" for a, v in f.items()))
    for b in out["boxes"]:
        L.append(f"box {b['dims']} k={b['k']} M={b['M']:.3f} M/L={b['M_over_L']:.4f} kM_link={b['kM_link']:.5f} cond={b['kM_cond']:.5f} "
                 f"face={b['face']:.4f} end={b['end']:.4f} edge={b['edge']:.4f} corner={b['corner']:.4f} gap={b['gap']:.2e}")
    for r in out["shape_limits"]:
        L.append("shape " + ", ".join(f"{a}={v}" for a, v in r.items()))
    open(os.path.join(RES, "summary.txt"), "w").write("\n".join(L) + "\n")


if __name__ == "__main__":
    main()
