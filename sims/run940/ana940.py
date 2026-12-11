"""Run 940 analysis: python ana940.py [jobs_dir]  -> results/summary.json

Per readout (sign, share), N (3, 8), T, tick spacing Δ:
  P_trig (triggered races), P_ref (single-tick law = back-to-back marks), P_EI (cluster-rate prediction),
  delta_mem = chi distance(P_trig, P_ref) debiased, with a bootstrap 95% upper bound;
  delta_red = chi distance(r/sum r with ideal p, w) (exact).  T* by the pre-registered rule.
Bootstrap: replicas resampled within inertia seeds (roof) / within jobs (controls), B = 400.
"""
import glob
import json
import os
import sys

import numpy as np

import race940 as rc

HERE = os.path.dirname(os.path.abspath(__file__))
B = 400
KEYS = ("gapsum", "b2b", "rep", "nmk", "durs", "starts", "fires", "entries", "ties", "n")
FLOOR = {"sign": 0.0, "share": 1.18e-4}       # run 928 floors of c(t)


def half_time(t, d):
    """run 928: first t after the peak of d where d <= peak/2, log-interpolated."""
    ip = int(np.argmax(d))
    half = d[ip] / 2
    for i in range(ip + 1, len(d)):
        if d[i] <= half:
            if d[i - 1] <= 0 or d[i] <= 0:
                return float(t[i])
            f = (np.log(d[i - 1]) - np.log(half)) / (np.log(d[i - 1]) - np.log(d[i]))
            return float(np.exp(np.log(t[i - 1]) + f * (np.log(t[i]) - np.log(t[i - 1]))))
    return float("nan")


def chi(P, Q):
    return float(np.sqrt(np.sum((P - Q) ** 2 / Q)))


def load(files, prefixes):
    """Concatenate per-replica arrays over jobs. Returns data[(pre, N)][key] (nT, nD, Rtot, ...) and groups."""
    data, groups = {}, []
    for gi, f in enumerate(files):
        z = np.load(f)
        spec = json.loads(str(z["spec"]))
        g = spec.get("seed", gi) if spec["kind"] == "roof" else gi
        groups += [g] * spec["R"]
        for pre in prefixes:
            for N in (3, 8):
                d = data.setdefault((pre, N), {k: [] for k in KEYS})
                for k in KEYS:
                    d[k].append(z[f"{pre}_N{N}_{k}"])
    for d in data.values():
        for k in KEYS:
            d[k] = np.concatenate(d[k], axis=2)
    return data, np.array(groups)


def boot_index(groups, rng):
    idx = []
    for g in np.unique(groups):
        m = np.flatnonzero(groups == g)
        idx.append(rng.choice(m, len(m)))
    return np.concatenate(idx)


def laws(d, iT, iD, sel=None):
    s = (lambda a: a[iT, iD] if sel is None else a[iT, iD][sel])
    g, b, en = s(d["gapsum"]).sum(0), s(d["b2b"]).sum(0), s(d["entries"]).sum(0)
    Pt = g / g.sum() if g.sum() > 0 else np.full(len(g), np.nan)
    Pr = b / b.sum() if b.sum() > 0 else np.full(len(b), np.nan)
    Pe = en / en.sum() if en.sum() > 0 else np.full(len(en), np.nan)
    return Pt, Pr, Pe


def cell(d, groups, iT, iD, N, T, delta, rng):
    """All numbers for one (source, N, T, Δ)."""
    w = rc.WEIGHTS[N]
    tb, got, tgt = rc.tables(N, T)
    Pt, Pr, Pe = laws(d, iT, iD)
    s = lambda k: d[k][iT, iD].sum(0)
    starts, durs, n = s("starts"), s("durs"), s("n")
    fires, entries, ties = s("fires"), s("entries"), s("ties")
    rep, nmk, b2b = s("rep"), s("nmk"), s("b2b")
    dur = durs / starts if starts > 0 else np.nan             # mean triggered race length, in Δ-ticks
    Lper = d["n"][iT, iD].mean()                                # Δ-ticks per replica (summed over offsets)
    n_races = starts / dur if dur > 0 else 0                    # ~ independent races
    bs_t, bs_r, bs_d2 = [], [], []
    for _ in range(B):
        ix = boot_index(groups, rng)
        a, b_, _e = laws(d, iT, iD, ix)
        bs_t.append(a); bs_r.append(b_)
    bs_t, bs_r = np.array(bs_t), np.array(bs_r)
    diff_var = np.nanvar(bs_t - bs_r, axis=0)
    d2 = np.sum((Pt - Pr) ** 2 / Pr)
    noise = np.sum(diff_var / Pr)
    d2b = np.nansum((bs_t - bs_r) ** 2 / bs_r, axis=1) - noise
    d2_deb = d2 - noise
    sd = float(np.nanstd(d2b))
    up = np.sqrt(max(d2_deb + 1.645 * sd, 0.0))
    lo = np.sqrt(max(d2_deb - 1.645 * sd, 0.0))
    ml_ideal = rc.ml_law(tgt)
    ml_got = rc.ml_law(got)
    # Born deviation of triggered races vs w, debiased
    var_t = np.nanvar(bs_t, axis=0)
    dB2 = np.sum((Pt - w) ** 2 / w) - np.sum(var_t / w)
    # cluster-rate prediction check
    chi2_ei = float(np.sum((Pt - Pe) ** 2 / np.maximum(np.nanvar(bs_t, axis=0), 1e-30)))
    valid = bool(np.isfinite(dur) and dur * 10 < Lper and n_races >= 200 and np.all(b2b > 0))
    return dict(T=T, delta=delta, valid=valid,
                Ptrig=Pt.tolist(), Ptrig_err=np.sqrt(var_t).tolist(), Pref=Pr.tolist(),
                Pref_err=np.sqrt(np.nanvar(bs_r, axis=0)).tolist(), PEI=Pe.tolist(),
                ML_ideal=ml_ideal.tolist(), ML_got=ml_got.tolist(), p_tuned=got.tolist(),
                p_meas=(fires / n).tolist(), theta=(entries / np.maximum(fires, 1)).tolist(),
                delta_mem=float(np.sqrt(max(d2_deb, 0))), delta_mem_raw=float(np.sqrt(d2)),
                delta_mem_up=float(up), delta_mem_lo=float(lo), delta_mem_noise=float(np.sqrt(noise)),
                delta_red=chi(ml_ideal, w), delta_tune=chi(ml_got, ml_ideal),
                delta_born=float(np.sqrt(max(dB2, 0))), delta_ref_vs_ML=chi(Pr, ml_got),
                chi2_EI=chi2_ei, dur=float(dur), dur_base=float(dur * delta), races=float(n_races),
                b2b_ticks_per_mark=float(n / b2b.sum()) if b2b.sum() else np.nan,
                repeat=float(rep.sum() / nmk.sum()) if nmk.sum() else np.nan,
                repeat_ML=float(np.sum(Pr ** 2)), tie_frac=float(ties / n))


def tstar(rows):
    """Smallest T with delta_mem_up < delta_red; and point crossing."""
    ok = [r for r in rows if r["valid"]]
    clean = [r["T"] for r in ok if r["delta_mem_up"] < r["delta_red"]]
    point = [r["T"] for r in ok if r["delta_mem"] < r["delta_red"]]
    return dict(Tstar=min(clean) if clean else None, Tpoint=min(point) if point else None,
                Tmax_valid=max([r["T"] for r in ok]) if ok else None)


def clean(o):
    """JSON-safe: numpy scalars to Python, NaN/inf to None, dict keys to str."""
    if isinstance(o, dict):
        return {str(k): clean(v) for k, v in o.items()}
    if isinstance(o, (list, tuple)):
        return [clean(v) for v in o]
    if hasattr(o, "item"):
        o = o.item()
    if isinstance(o, float) and not np.isfinite(o):
        return None
    return o


def main():
    jd = sys.argv[1] if len(sys.argv) > 1 else os.path.join(HERE, "results", "jobs")
    rng = np.random.default_rng(940)
    out = {"tgrid": rc.TGRID, "weights": {N: w.tolist() for N, w in rc.WEIGHTS.items()}, "tick_tu": 0.5}
    roof_files = sorted(f for f in glob.glob(os.path.join(jd, "roof_*.npz")) if not f.endswith("_words.npz"))
    out["n_roof_jobs"] = len(roof_files)
    # ---------------------------------------------------------------- t_half and run checks
    lagt = np.array(rc.LAGS, float)
    out["thalf"], out["c"], drift = {}, {}, []
    for rd in rc.READS:
        cs = sum(np.load(f)[f"{rd}_lagcs"].sum(0) for f in roof_files)
        no = sum(np.load(f)[f"{rd}_lagno"] * json.loads(str(np.load(f)["spec"]))["R"] for f in roof_files)
        c = cs / np.maximum(no, 1)
        out["c"][rd] = c.tolist()
        out["thalf"][rd] = half_time(lagt, 2 * np.abs(c) - 2 * FLOOR[rd])
        out.setdefault("hmean", {})[rd] = float(np.mean([np.load(f)[f"{rd}_hmean"].mean() for f in roof_files]))
    for f in roof_files:
        z = np.load(f)
        drift.append((float(z["drift"]), float(z["norm_drift"]), float(z["integ_seconds"])))
    out["drift_max"] = max(max(a, b) for a, b, _ in drift)
    out["integ_seconds"] = [c for _, _, c in drift]
    out["lags"] = rc.LAGS
    # ---------------------------------------------------------------- roof
    data, groups = load(roof_files, rc.READS)
    deltas = list(np.load(roof_files[0])["deltas"])
    out["deltas"] = [int(x) for x in deltas]
    out["roof"] = {}
    for rd in rc.READS:
        for N in (3, 8):
            d = data[(rd, N)]
            rows = {}
            for iD, dl in enumerate(deltas):
                rows[int(dl)] = [cell(d, groups, iT, iD, N, T, int(dl), rng) for iT, T in enumerate(rc.TGRID)]
            out["roof"][f"{rd}_N{N}"] = dict(rows=rows, tstar={dl: tstar(r) for dl, r in rows.items()})
            print(rd, N, {dl: tstar(r) for dl, r in rows.items()}, flush=True)
    # ---------------------------------------------------------------- controls
    out["ctrl"] = {}
    for mode in ("iidbits", "ideal"):
        files = sorted(glob.glob(os.path.join(jd, f"ctrl_{mode}_*.npz")))
        if not files:
            continue
        cdat, cgr = load(files, [mode])
        for N in (3, 8):
            rows = [cell(cdat[(mode, N)], cgr, iT, 0, N, T, 1, rng) for iT, T in enumerate(rc.TGRID)]
            # z-scores of P_trig against the exact memoryless law for the achieved (iidbits) or ideal p
            for r in rows:
                ref = np.array(r["ML_got"] if mode == "iidbits" else r["ML_ideal"])
                zsc = (np.array(r["Ptrig"]) - ref) / np.maximum(np.array(r["Ptrig_err"]), 1e-30)
                r["z_vs_ML"] = zsc.tolist()
            out["ctrl"][f"{mode}_N{N}"] = rows
            zz = np.concatenate([r["z_vs_ML"] for r in rows if r["valid"]] or [[np.nan]])
            print("control", mode, N, "rms z vs exact ML", float(np.sqrt(np.mean(zz ** 2))), flush=True)
    json.dump(clean(out), open(os.path.join(HERE, "results", "summary.json"), "w"))
    print("wrote summary.json")


if __name__ == "__main__":
    main()
