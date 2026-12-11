"""Run 928 analysis: one estimator for roof and box.

c(t) = pooled mean of (h_s - 3/4)(h_{s+t} - 3/4) (known mean); bootstrap over independent units (roof: replicas,
stratified by inertia; box: words of 64 replicas) after summing every row of the unit (run 916's lesson).
Floor: weighted mean of c over the flat tail (smallest start lag whose tail has chi2/dof < 2 about its mean);
error from the same bootstrap. t_half: first lag where c - floor falls below half its peak (log-interpolated).
Tail power: least-squares slope of log(c - floor) vs log t over lags in [2 t_half, t_floor) with c - floor > 4 err.
"""
import glob
import json
import os

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
B = 1000
THETA = 0.75


def boot_ratio(U, den, strata, rng, B=B):
    """U: (units, nk) numerators; den: (units, nk) denominators. Returns estimate (nk,) and boot (B, nk)."""
    est = U.sum(0) / den.sum(0)
    bs = np.empty((B, U.shape[1]))
    groups = [np.nonzero(strata == s)[0] for s in np.unique(strata)]
    for b in range(B):
        idx = np.concatenate([g[rng.integers(0, len(g), len(g))] for g in groups])
        bs[b] = U[idx].sum(0) / den[idx].sum(0)
    return est, bs


def flat_floor(c, err, bs, min_pts=3):
    n = len(c)
    best = None
    for i0 in range(n - min_pts, -1, -1):
        w = 1 / err[i0:] ** 2
        m = (w * c[i0:]).sum() / w.sum()
        z = np.abs(c[i0:] - m) / err[i0:]
        chi = (z ** 2).sum() / (n - i0 - 1)
        if chi < 2 and z.max() < 3:
            best = i0
        else:
            break
    if best is None:
        best = n - min_pts
    w = 1 / err[best:] ** 2
    m = (w * c[best:]).sum() / w.sum()
    mb = (bs[:, best:] * w).sum(1) / w.sum()
    return float(m), float(mb.std()), best


def half_time(t, d):
    """First t after the peak of d where d <= peak/2, log-interpolated."""
    ip = int(np.argmax(d))
    half = d[ip] / 2
    for i in range(ip + 1, len(d)):
        if d[i] <= half:
            if d[i - 1] <= 0 or d[i] <= 0:
                return float(t[i])
            f = (np.log(d[i - 1]) - np.log(half)) / (np.log(d[i - 1]) - np.log(d[i]))
            return float(np.exp(np.log(t[i - 1]) + f * (np.log(t[i]) - np.log(t[i - 1]))))
    return float("nan")


def tail_power(t, d, err, th, i_floor):
    sel = (t >= 2 * th) & (np.arange(len(t)) < i_floor) & (d > 4 * err)
    if sel.sum() < 2:
        return None, None, []
    x, y = np.log(t[sel]), np.log(d[sel])
    A = np.stack([np.ones_like(x), x], 1)
    coef, *_ = np.linalg.lstsq(A, y, rcond=None)
    # slope error from the relative errors
    wy = err[sel] / d[sel]
    cov = np.linalg.inv(A.T @ (A / wy[:, None] ** 2))
    loc = [[float(np.sqrt(t[i] * t[j])), float(-(np.log(d[j]) - np.log(d[i])) / (np.log(t[j]) - np.log(t[i])))]
           for i, j in zip(np.nonzero(sel)[0][:-1], np.nonzero(sel)[0][1:])]
    return float(-coef[1]), float(np.sqrt(cov[1, 1])), loc


def describe(t, c, bs, null, null_bs, extra=None):
    err = bs.std(0)
    fl, fe, i0 = flat_floor(c, err, bs)
    d = c - fl
    th = half_time(t, d)
    a, ae, loc = tail_power(t, d, err, th, i0)
    out = dict(lags=t.tolist(), c=c.tolist(), err=err.tolist(), null=null.tolist(), null_err=null_bs.std(0).tolist(),
               floor=fl, floor_err=fe, floor_from=float(t[i0]), t_half=th, alpha=a, alpha_err=ae, local_slopes=loc,
               null_rms_z=float(np.sqrt(np.mean((null / null_bs.std(0)) ** 2))))
    if extra:
        out.update(extra)
    return out


# ----------------------------------------------------------------------------- roof
def roof(rng):
    files = sorted(glob.glob(os.path.join(RES, "jobs", "roof_*.npz")))
    by = {}
    for f in files:
        alg = os.path.basename(f).split("_")[1]
        by.setdefault(alg, []).append(f)
    out = {}
    for alg, fl in by.items():
        Z = [np.load(f) for f in fl]
        seeds = [json.loads(str(z["spec"]))["seed"] for z in Z]
        ds = float(Z[0]["ds"])
        names = [k[:-3] for k in Z[0].files if k.endswith("_cs")]
        out[alg] = {}
        for n in names:
            subsets = {"all": None}
            if n == "sign_sameroot":
                subsets = {"all": None, "XY": slice(0, 120), "ZZ": slice(120, 124)}
            for sname, sl in subsets.items():
                U, Un, Den, strata, P, Pn, ET, ETn, GB = [], [], [], [], [], [], [], [], []
                for z, s in zip(Z, seeds):
                    cs, nu, no = z[n + "_cs"], z[n + "_null"], z[n + "_nori"]
                    if sl is not None:
                        cs, nu = cs[:, :, sl], nu[:, :, sl]
                    R, nk, W = cs.shape
                    U.append(cs.sum(2)); Un.append(nu.sum(2))
                    Den.append(np.tile(no * W, (R, 1)).astype(float))
                    strata += [s] * R
                    T = z[n + "_gbar"].shape  # (R, Wall)
                    gb = z[n + "_gbar"] if sl is None else z[n + "_gbar"][:, sl]
                    GB.append(gb)
                    Tn = int(round(json.loads(str(z["spec"]))["T"] / ds))
                    P.append(gb.sum(1) * Tn); Pn.append(np.full(R, Tn * gb.shape[1]))
                    if sl is None:
                        Wa = z[n + "_gbar"].shape[1]
                        ET.append(z[n + "_et"]); ETn.append(np.full(R, Tn * Wa * (Wa - 1)))
                U, Un, Den = np.vstack(U), np.vstack(Un), np.vstack(Den)
                strata = np.array(strata)
                c, bs = boot_ratio(U, Den, strata, rng)
                cn, bsn = boot_ratio(Un, Den, strata, rng)
                P, Pn = np.concatenate(P), np.concatenate(Pn)
                p, pb = boot_ratio(P[:, None], Pn[:, None], strata, rng)
                extra = {"P": float(p[0]), "P_err": float(pb.std()), "replicas": int(len(strata)),
                         "walls": int(GB[0].shape[1])}
                if ET:
                    ET, ETn = np.concatenate(ET), np.concatenate(ETn)
                    e, eb = boot_ratio(ET[:, None], ETn[:, None], strata, rng)
                    extra.update(eq=float(e[0]), eq_err=float(eb.std()))
                # per inertia floors
                t = np.array(Z[0]["lags"]) * ds
                per = {}
                for s in np.unique(strata):
                    m = strata == s
                    ci, bi = boot_ratio(U[m], Den[m], strata[m], rng, B=300)
                    fl, fe, i0 = flat_floor(ci, bi.std(0), bi)
                    per[int(s)] = [fl, fe]
                extra["floor_per_inertia"] = per
                # drift
                extra["drift_norm"] = float(max(np.abs(z["N1"] / z["N0"] - 1).max() for z in Z))
                extra["drift_energy"] = float(max(np.abs(z["E1"] / z["E0"] - 1).max() for z in Z))
                key = n.replace("sign_", "sign ") + ("" if sname == "all" else f" [{sname}]")
                out[alg][key] = describe(t, c, bs, cn, bsn, extra)
    return out


# ----------------------------------------------------------------------------- box
def box(rng):
    files = sorted(glob.glob(os.path.join(RES, "jobs", "box_*.npz")))
    by = {}
    for f in files:
        L = int(os.path.basename(f).split("_")[1][1:])
        by.setdefault(L, []).append(f)
    out = {}
    for L in sorted(by):
        Z = [np.load(f) for f in by[L]]
        lags = np.array(Z[0]["lags"])
        st = np.concatenate([z["st"] for z in Z], axis=3).astype(float)     # (2, nk, 4, W)
        nu = np.concatenate([z["null"] for z in Z], axis=3).astype(float)
        cen = lambda a: a[:, :, 0] - THETA * (a[:, :, 1] + a[:, :, 2]) + THETA ** 2 * a[:, :, 3]
        U = cen(st).sum(0).T                     # (W, nk): both origins of a word summed
        Un = cen(nu).sum(0).T
        Den = st[:, :, 3].sum(0).T
        strata = np.zeros(len(U), int)
        c, bs = boot_ratio(U, Den, strata, rng)
        cn, bsn = boot_ratio(Un, Den, strata, rng)
        p = float(st[0, 0, 1].sum() / st[0, 0, 3].sum())
        nw = int(Z[0]["nwalls"])
        eq = np.concatenate([np.concatenate([z["eq0"], z["eq1"]]) for z in Z]) / (nw * (nw - 1))
        res = {"P": p, "eq": float(eq.mean()), "eq_err": float(eq.std() / np.sqrt(len(eq))),
               "replicas": int(st.shape[3] * 64), "walls": nw, "cells": L * L}
        ev, od = lags % 2 == 0, lags % 2 == 1
        e_ = describe(lags[ev].astype(float), c[ev], bs[:, ev], cn[ev], bsn[:, ev])
        o_ = describe(lags[od].astype(float), c[od], bs[:, od], cn[od], bsn[:, od])
        res.update(lags=lags.tolist(), c=c.tolist(), err=bs.std(0).tolist(), null=cn.tolist(),
                   null_rms_z=float(np.sqrt(np.mean((cn / bsn.std(0)) ** 2))), even=e_, odd=o_,
                   floor=e_["floor"], floor_err=e_["floor_err"], t_half=e_["t_half"], alpha=e_["alpha"],
                   alpha_err=e_["alpha_err"])
        out[str(L)] = res
    return out


def shape(roof_, box_):
    out = []
    pick = [("e8", "sign generic"), ("e8", "share"), ("so16", "share"), ("so8", "share"), ("so8", "sign generic")]
    for alg, rd in pick:
        R = roof_.get(alg, {}).get(rd)
        if not R:
            continue
        t, c = np.array(R["lags"]), np.array(R["c"])
        d = c - R["floor"]
        pk = d.max()
        sel = (d > 2 * np.array(R["err"])) & (t >= t[np.argmax(d)]) & (t < R["floor_from"])
        out.append({"kind": "roof", "name": f"{alg} {rd}", "x": (t[sel] / R["t_half"]).tolist(),
                    "y": (d[sel] / pk).tolist()})
    for L in ("32", "64", "128"):
        R = box_.get(L)
        if not R:
            continue
        E = R["even"]
        t, c = np.array(E["lags"]), np.array(E["c"])
        d = c - E["floor"]
        pk = d.max()
        sel = (d > 2 * np.array(E["err"])) & (t >= t[np.argmax(d)]) & (t < E["floor_from"])
        out.append({"kind": "box", "name": f"box L={L} (even k)", "x": (t[sel] / E["t_half"]).tolist(),
                    "y": (d[sel] / pk).tolist()})
    return out


def main():
    rng = np.random.default_rng(928)
    r, b = roof(rng), box(rng)
    S = {"roof": r, "box": b, "shape": shape(r, b)}
    fp = os.path.join(RES, "floorpred.json")
    if os.path.exists(fp):
        F = json.load(open(fp))
        for alg, o in r.items():
            if alg not in F:
                continue
            for rd, R in o.items():
                base = rd.replace("sign ", "sign_").split(" [")[0]
                if "[" in rd:
                    continue
                best = "energy+casimirs" if alg.startswith("so") else "energy"
                vals = [F[alg][s].get(f"{base}|{best}") for s in F[alg] if f"{base}|{best}" in F[alg][s]]
                if vals:
                    R["floor_pred"] = float(np.mean([v[0] for v in vals]))
                    R["floor_pred_err"] = float(np.sqrt(np.sum([v[1] ** 2 for v in vals])) / len(vals))
                    R["floor_pred_set"] = best
                    R["floor_pred_per_inertia"] = {s: F[alg][s][f"{base}|{best}"] for s in F[alg]}
        for L, R in b.items():
            if "box" in F and L in F["box"]:
                R["floor_pred"] = F["box"][L]["exact_even"]
                R["even"]["floor_pred"] = F["box"][L]["exact_even"]
                R["odd"]["floor_pred"] = F["box"][L]["exact_odd"]
                R["pipeline"] = F["box"][L]
    json.dump(S, open(os.path.join(RES, "summary.json"), "w"), indent=1)
    return S


if __name__ == "__main__":
    S = main()
    for alg, o in S["roof"].items():
        for rd, R in o.items():
            print(f"{alg:5s} {rd:22s} P={R['P']:.4f} eq={R.get('eq', float('nan')):+.2e} floor={R['floor']:+.2e}±{R['floor_err']:.1e}"
                  f" from t={R['floor_from']:g} pred={R.get('floor_pred', float('nan')):+.2e} t½={R['t_half']:.2f}"
                  f" α={R['alpha']} nullz={R['null_rms_z']:.2f}")
    for L, R in S["box"].items():
        print(f"box L={L:4s} P={R['P']:.4f} eq={R['eq']:+.2e} even floor={R['even']['floor']:+.2e}±{R['even']['floor_err']:.1e}"
              f" odd floor={R['odd']['floor']:+.2e} pred={R.get('floor_pred', float('nan')):+.2e} t½={R['t_half']:.2f} α={R['alpha']}")
