"""Run 935 driver.  python run935.py probe | light | fall | orbit | variants | all
Writes results/<part>.json and refreshes results/live.json (dashboard)."""
import os, sys, json, time
import numpy as np
from green935 import Field, CBCC
from walk935 import Walkers, HOPS, bcc_round

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
C = np.sqrt(3.0)          # Euclidean distance per global step of a free walker
QS = [0.6, 1.2]
MS = [0.0, 0.01, 0.03, 0.1, 0.3]


def save(part, obj):
    with open(os.path.join(RES, part + ".json"), "w") as fh:
        json.dump(obj, fh)
    live_path = os.path.join(RES, "live.json")
    try:
        live = json.load(open(live_path))
    except Exception:
        live = {}
    live[part] = obj
    live["updated"] = time.strftime("%Y-%m-%d %H:%M:%S")
    tmp = live_path + ".tmp"
    with open(tmp, "w") as fh:
        json.dump(live, fh)
    os.replace(tmp, live_path)


def status(msg, **kw):
    save("status", dict(msg=msg, **kw))
    print(time.strftime("%H:%M:%S"), msg, flush=True)


# ------------------------------------------------------------------ light (m = 0)
def light(Q, n0=1000, jmax=32, nph=8, mode="A", Gtab=None):
    """Straight light walkers along d = (1,1,1), offsets o = j*(1,-1,0) ('face') and j*(1,1,-2) ('other'),
    j even. Start o - n0*(1,1,1), stop after 2*n0 hops. Returns per-offset Shapiro delay, deflection."""
    f = Field(Q, Gtab)
    d = np.array([1, 1, 1])
    offs = []
    for name, u in (("face", np.array([1, -1, 0])), ("other", np.array([1, 1, -2]))):
        for j in range(2, jmax + 1, 2):
            offs.append((name, j, u * j))
    ph = (np.arange(nph) + 0.5) / nph
    S0, P0 = np.meshgrid(ph, ph, indexing="ij")
    S0 = S0.ravel(); P0 = P0.ravel(); K1 = len(S0)
    X0 = np.concatenate([np.tile(o - n0 * d, (K1, 1)) for _, _, o in offs])
    s0 = np.tile(S0, len(offs)); p0 = np.tile(P0, len(offs))
    D0 = np.tile(d, (len(X0), 1))
    out = {}
    for md in (mode, "C"):
        w = Walkers(f, X0, D0, s0, p0, np.arange(len(X0)), 0.0, mode=md)
        tarr = np.full(len(X0), np.nan)
        while np.isnan(tarr).any():
            mv = w.step()
            done = mv[(w.hops[mv] == 2 * n0)]
            if len(done):
                Nn = w.last_N[done]
                tarr[done] = w.t - w.s[done] / Nn - w.p[done] / w.last_rate[done]
            if w.t > 20 * n0:
                raise RuntimeError("light walkers stuck")
        disp = w.x - X0
        cosang = (disp @ d) / (np.linalg.norm(disp, axis=1) * np.linalg.norm(d))
        out[md] = dict(t=tarr, ang=np.arccos(np.clip(cosang, -1, 1)), dchg=np.abs(w.d - D0).max())
    delay = (out[mode]["t"] - out["C"]["t"]).reshape(len(offs), K1)
    # discrete-sum prediction along the path cells
    rows = []
    for i, (name, j, o) in enumerate(offs):
        cells = o[None, :] + np.arange(-n0, n0)[:, None] * d[None, :]
        U = f.U(cells)
        if mode == "A":
            pred = (f.L(U) / f.N(U) - 1).sum()
        else:
            pred = (1 / f.N(U) - 1).sum()
        b = float(np.linalg.norm(o))
        rows.append(dict(off=name, j=int(j), b=b, delay=float(delay[i].mean()),
                         delay_se=float(delay[i].std(ddof=1) / np.sqrt(K1)), pred_sum=float(pred),
                         defl_max=float(out[mode]["ang"][i * K1:(i + 1) * K1].max())))
    return dict(Q=Q, M=f.M, mode=mode, n0=n0, Xp=float(C * n0), rows=rows,
                dir_changes=int(out[mode]["dchg"]))


def fit_shapiro(res, bmin=6.0):
    """Delay(b) = C0 + kappa*(M/c)*asinh(X'/b) + beta/b; kappa = 4 (clock+ruler) or 2 (clock only)."""
    rows = [r for r in res["rows"] if r["b"] >= bmin]
    b = np.array([r["b"] for r in rows]); y = np.array([r["delay"] for r in rows])
    se = np.array([max(r["delay_se"], 1e-9) for r in rows])
    out = {}
    for tag, X in (("with_1/b", np.c_[np.ones_like(b), res["M"] / C * np.arcsinh(res["Xp"] / b), 1 / b]),
                   ("leading_only", np.c_[np.ones_like(b), res["M"] / C * np.arcsinh(res["Xp"] / b)])):
        W = 1 / se
        coef, *_ = np.linalg.lstsq(X * W[:, None], y * W, rcond=None)
        resid = y - X @ coef
        dof = max(len(y) - X.shape[1], 1)
        s2 = (resid ** 2).sum() / dof            # empirical scatter (deterministic walkers: discreteness)
        cov = s2 * np.linalg.inv(X.T @ X)
        out[tag] = dict(kappa=float(coef[1]), kappa_se=float(np.sqrt(cov[1, 1])), C0=float(coef[0]),
                        rms_resid=float(np.sqrt(s2)))
    # front tilt alpha(b) = c*|dT/db| by finite differences of neighbouring offsets (same family)
    tilt = []
    for fam in ("face", "other"):
        rr = sorted([r for r in res["rows"] if r["off"] == fam], key=lambda r: r["b"])
        for r1, r2 in zip(rr[:-1], rr[1:]):
            bm = 0.5 * (r1["b"] + r2["b"])
            a = -C * (r2["delay"] - r1["delay"]) / (r2["b"] - r1["b"])
            fin = res["Xp"] / np.sqrt(bm ** 2 + res["Xp"] ** 2)
            tilt.append(dict(off=fam, b=bm, alpha=float(a), kappa_local=float(a * bm / (res["M"] * fin))))
    out["tilt"] = tilt
    return out


# ------------------------------------------------------------------ massive: release at rest
def fall(Q, a, m, axis="axis", K=4000, T=None, mode="A", flip="F1", Gtab=None, seed=935, every=1):
    """K walkers (antithetic pairs: d and -d, same coins) released at x0 with d uniform over the 8 hops.
    Returns radial displacement vs control Delta(t) (mean, se over pairs)."""
    f = Field(Q, Gtab)
    if axis == "axis":
        x0 = bcc_round([a, 0, 0])
    elif axis == "diag":
        x0 = bcc_round(np.array([1, 1, 1]) * a / np.sqrt(3))
    else:
        x0 = bcc_round(np.array([1, 1, 0]) * a / np.sqrt(2))
    rhat = x0 / np.linalg.norm(x0)
    if T is None:
        T = int(np.ceil(a / C))
    rng = np.random.default_rng(seed + int(1000 * a) + int(1e6 * m))
    npair = K // 2
    if m == 0:
        dd = HOPS[np.arange(npair) % 4]  # 4 + their antipodes = all 8 hops, exactly balanced
    else:
        dd = HOPS[rng.integers(0, 8, npair)]
    D0 = np.empty((2 * npair, 3), dtype=np.int64); D0[0::2] = dd; D0[1::2] = -dd
    s0 = np.repeat(rng.random(npair), 2); p0 = np.repeat(rng.random(npair), 2)
    cid = np.repeat(np.arange(npair), 2)
    X0 = np.tile(x0, (2 * npair, 1))
    ts = np.arange(0, T + 1, every)
    rad = {}
    for md in (mode, "C"):
        w = Walkers(f, X0, D0, s0, p0, cid, m, mode=md, flip=flip, seed=seed)
        R = np.empty((len(ts), 2 * npair))
        Rr = np.empty((len(ts), 2 * npair))
        R[0] = (w.pos() - x0) @ rhat
        Rr[0] = np.linalg.norm(w.pos(), axis=1)
        ti = 1
        for t in range(1, T + 1):
            w.step()
            if ti < len(ts) and t == ts[ti]:
                P = w.pos()
                R[ti] = (P - x0) @ rhat
                Rr[ti] = np.linalg.norm(P, axis=1)
                ti += 1
        rad[md] = (R, Rr)
    dR = rad[mode][0] - rad["C"][0]
    pair = dR[:, 0::2] + dR[:, 1::2]           # pair sums (unit of independence)
    mean = pair.mean(1) / 2
    se = pair.std(1, ddof=1) / np.sqrt(npair) / 2
    dr = rad[mode][1] - rad["C"][1]
    pr = dr[:, 0::2] + dr[:, 1::2]
    return dict(Q=Q, M=f.M, a=float(np.linalg.norm(x0)), x0=x0.tolist(), m=m, axis=axis, mode=mode, flip=flip,
                K=2 * npair, t=ts.tolist(), d=mean.tolist(), se=se.tolist(),
                dr=(pr.mean(1) / 2).tolist(), dr_se=(pr.std(1, ddof=1) / np.sqrt(npair) / 2).tolist(),
                gN=float(C ** 2 * f.M / np.linalg.norm(x0) ** 2))


def fit_fall(r, tmax=None, tmin=1.0):
    """Curvature of Delta(t) on [tmin, tmax]: Delta = alpha + beta*t + 1/2*g*t^2 (alpha, beta absorb the
    ~1-step lag from reading U at the current cell). Reported inward-positive: ratio = -g/g_Newton.
    GR/Newton: +1. Prior (lab_notes): -2/3 at t << 1/m."""
    t = np.array(r["t"], float); y = np.array(r["d"]); se = np.array(r["se"])
    if tmax is None:
        tmax = r["a"] / (2 * C)
    sel = (t >= tmin) & (t <= tmax) & (se > 1e-9)   # se ~ 0 (incl. 1e-17 roundoff): nobody has moved yet, no information
    t, y, se = t[sel], y[sel], se[sel]
    if len(t) < 4:
        return dict(ratio=float("nan"), ratio_se=float("nan"), tmax=float(tmax), npts=int(len(t)), chi2=float("nan"))
    X = np.c_[np.ones_like(t), t, 0.5 * t ** 2]
    W = 1 / se
    coef, *_ = np.linalg.lstsq(X * W[:, None], y * W, rcond=None)
    cov = np.linalg.pinv((X * W[:, None]).T @ (X * W[:, None]))
    resid = (y - X @ coef) / se
    chi2 = float((resid ** 2).sum() / max(len(y) - X.shape[1], 1))
    infl = max(1.0, chi2)   # note: successive Delta(t) share walkers, so se is optimistic; inflate by chi2
    g = coef[2]; gse = np.sqrt(cov[2, 2] * infl)
    return dict(ratio=float(-g / r["gN"]), ratio_se=float(gse / r["gN"]), tmax=float(tmax), npts=int(len(t)),
                chi2=chi2)


def fit_drift(r):
    """Late-time linear slope of Delta(t) over the second half of the run (outward positive), per step."""
    t = np.array(r["t"], float); y = np.array(r["d"])
    sel = t >= t[-1] / 2
    if sel.sum() < 3:
        return dict(v=float("nan"), v_se=float("nan"))
    A = np.c_[np.ones(sel.sum()), t[sel]]
    coef, *_ = np.linalg.lstsq(A, y[sel], rcond=None)
    # error: endpoint se over the span
    se_end = r["se"][-1]
    return dict(v=float(coef[1]), v_se=float(np.sqrt(2) * se_end / (t[-1] / 2)), tlo=float(t[sel][0]), thi=float(t[-1]))


# ------------------------------------------------------------------ massive: tangential launch
def orbit(Q, a, m, K=2000, T=3000, mode="A", Gtab=None, seed=935, every=10):
    """Walkers at x0 ~ a*(1,1,0)/sqrt2, all launched tangentially d = (1,-1,+-1) (z-mirror pairs share coins).
    Field vs control: radial distance r(t); bound fraction r(T) < 2a."""
    f = Field(Q, Gtab)
    x0 = bcc_round(np.array([1, 1, 0]) * a / np.sqrt(2))
    if x0[0] % 2:
        x0 = bcc_round(np.array([1, 1, 0]) * (a + 1) / np.sqrt(2))
    npair = K // 2
    D0 = np.empty((2 * npair, 3), dtype=np.int64); D0[0::2] = [1, -1, 1]; D0[1::2] = [1, -1, -1]
    rng = np.random.default_rng(seed + int(a) + int(1e6 * m))
    s0 = np.repeat(rng.random(npair), 2); p0 = np.repeat(rng.random(npair), 2)
    cid = np.repeat(np.arange(npair), 2)
    X0 = np.tile(x0, (2 * npair, 1))
    ts = np.arange(0, T + 1, every)
    res = {}
    for md in (mode, "C"):
        w = Walkers(f, X0, D0, s0, p0, cid, m, mode=md, seed=seed)
        Rr = np.empty((len(ts), 2 * npair)); Rr[0] = np.linalg.norm(w.pos(), axis=1)
        L = np.empty((len(ts), 2 * npair)); L[0] = np.cross(w.pos(), w.d * C / np.sqrt(3))[:, 2]
        ti = 1
        for t in range(1, T + 1):
            w.step()
            if ti < len(ts) and t == ts[ti]:
                P = w.pos(); Rr[ti] = np.linalg.norm(P, axis=1)
                L[ti] = np.cross(P, w.d.astype(float))[:, 2]
                ti += 1
        res[md] = (Rr, L)
    a0 = float(np.linalg.norm(x0))
    dr = res[mode][0] - res["C"][0]
    pr = dr[:, 0::2] + dr[:, 1::2]
    bound = lambda Rr: float((Rr[-1] < 2 * a0).mean())
    # periodicity check: autocorrelation of mean r(t) - trend
    return dict(Q=Q, M=f.M, a=a0, m=m, mode=mode, K=2 * npair, t=ts.tolist(),
                r_field=res[mode][0].mean(1).tolist(), r_ctrl=res["C"][0].mean(1).tolist(),
                dr=(pr.mean(1) / 2).tolist(), dr_se=(pr.std(1, ddof=1) / np.sqrt(npair) / 2).tolist(),
                bound_field=bound(res[mode][0]), bound_ctrl=bound(res["C"][0]),
                Lz_field=res[mode][1].mean(1).tolist(), Lz_ctrl=res["C"][1].mean(1).tolist(),
                min_r_field=float(res[mode][0].min()), min_r_ctrl=float(res["C"][0].min()))


# ------------------------------------------------------------------ parts
def part_probe():
    from green935 import load
    G = load()
    status("probe: timing light")
    t0 = time.time(); r = light(1.2, n0=200, jmax=8, nph=4, Gtab=G); tl = time.time() - t0
    nw = len(r["rows"]) * 16 * 2; ns = 2 * 200 * 2
    status("probe: timing fall")
    t0 = time.time(); fr = fall(1.2, 16, 0.1, K=4000, T=60, Gtab=G); tf = time.time() - t0
    per = tf / (2 * 4000 * 60)
    out = dict(light_s=tl, light_walker_steps=nw * ns, fall_s=tf, sec_per_walker_step=per,
               light=r, light_fit=fit_shapiro(r), fall=fr, fall_fit=fit_fall(fr))
    save("probe", out)
    print(json.dumps(dict(light_s=tl, fall_s=tf, per_ws=per, kappa=out["light_fit"]["with_1/b"],
                          defl=max(x["defl_max"] for x in r["rows"]), fall_fit=out["fall_fit"]), indent=1))


def part_light(G):
    allres = []
    for Q in QS:
        for mode in ("A", "Ap"):
            status(f"light Q={Q} mode={mode}")
            r = light(Q, n0=1000, jmax=48, nph=8, mode=mode, Gtab=G)
            r["fit"] = fit_shapiro(r, bmin=8.0)
            allres.append(r)
            save("light", allres)


def part_fall(G, K=40000):
    allres = []
    for Q in QS:
        for axis in ("axis", "diag"):
            for a in (16, 24, 32, 48, 64):
                for m in MS:
                    status(f"fall Q={Q} {axis} a={a} m={m}")
                    T = int(np.ceil(1.0 * a / C)) if m == 0 else int(np.ceil(max(a / C, min(20 / m, 4 * a / C))))
                    r = fall(Q, a, m, axis=axis, K=K, T=T, Gtab=G)
                    r["fit"] = fit_fall(r, tmax=a / (2 * C))
                    r["drift"] = fit_drift(r)
                    allres.append(r)
                    save("fall", allres)


def part_orbit(G):
    allres = []
    for a in (16, 32):
        for m in MS:
            status(f"orbit Q=1.2 a={a} m={m}")
            r = orbit(1.2, a, m, K=20000, T=3000, Gtab=G)
            allres.append(r)
            save("orbit", allres)


def part_variants(G):
    allres = []
    for mode, flip in (("Ap", "F1"), ("A", "F2")):
        for m in (0.0, 0.03, 0.1):
            status(f"variant {mode}/{flip} m={m}")
            T = 19 if m == 0 else 60
            r = fall(1.2, 32, m, axis="axis", K=40000, T=T, mode=mode, flip=flip, Gtab=G)
            r["fit"] = fit_fall(r, tmax=32 / (2 * C))
            r["drift"] = fit_drift(r)
            allres.append(r)
            save("variants", allres)


if __name__ == "__main__":
    os.makedirs(RES, exist_ok=True)
    what = sys.argv[1]
    if what == "probe":
        part_probe()
    else:
        from green935 import load
        G = load()
        t0 = time.time()
        parts = ["light", "fall", "orbit", "variants"] if what == "all" else [what]
        for p in parts:
            tp = time.time()
            globals()["part_" + p](G)
            status(f"done {p} in {time.time() - tp:.0f}s")
        status(f"done {what} in {time.time() - t0:.0f}s")
