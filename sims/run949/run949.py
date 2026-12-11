"""Run 949 driver.  python run949.py probe | light3d | fall3d | ...
Only marks leave an experiment: every number below is computed from Born samples (cells) drawn at the end of
each experiment; the wave is never read out.  Writes results/<part>.json and refreshes results/live.json."""
import os, sys, json, time
import numpy as np
from walk949 import Walk
from green949 import U_grid, load_plane, load_cube, Nclock, Lruler

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
os.makedirs(RES, exist_ok=True)
NB = 20            # mark batches for standard errors (handles the CRN coupling of field and control)


def save(part, obj):
    """Write results/<part>.json and merge into results/live.json under a file lock (several processes)."""
    import fcntl
    with open(os.path.join(RES, part + ".json.tmp%d" % os.getpid()), "w") as fh:
        json.dump(obj, fh)
    os.replace(os.path.join(RES, part + ".json.tmp%d" % os.getpid()), os.path.join(RES, part + ".json"))
    lp = os.path.join(RES, "live.json")
    with open(os.path.join(RES, ".live.lock"), "w") as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)
        try:
            live = json.load(open(lp))
        except Exception:
            live = {}
        live[part] = obj
        live["updated"] = time.strftime("%Y-%m-%d %H:%M:%S")
        tmp = lp + ".tmp%d" % os.getpid()
        with open(tmp, "w") as fh:
            json.dump(live, fh)
        os.replace(tmp, lp)
        fcntl.flock(lk, fcntl.LOCK_UN)


def status(msg, **kw):
    save("status", dict(msg=msg, **kw))
    print(time.strftime("%H:%M:%S"), msg, flush=True)


def batch_mean(v):
    """mean and batch standard error of a per-mark quantity (or of a difference of per-mark quantities)."""
    b = v[: len(v) // NB * NB].reshape(NB, -1).mean(1)
    return float(v.mean()), float(b.std(ddof=1) / np.sqrt(NB))


# ---------------------------------------------------------------------------------------------- light
def phi_beam(Q, b, w, k0, x0, x1, x2, table, dim=2, nray=2000, seed=1):
    """Pure geometry for the light prediction (lab notes): mean over rays of the beam of
    (1/(2(x2-x1))) * int_{x1}^{x2} dx int_{x0}^{x} |dU/dy|(x', y_ray(x')) dx'.  Then alpha = kappa*Phi/v^2.
    Rays: y0 ~ b + w*N(0,1) (z0 ~ w*N(0,1) in 3D), angles ~ N(0, 1/(2 w k0)) in y (and z); straight lines.
    dU/dy from central differences of the lattice U, linearly interpolated between rows."""
    rng = np.random.default_rng(seed)
    sth = 1 / (2 * w * k0)
    xs = np.arange(int(np.floor(x0)), int(np.ceil(x2)) + 1)
    ys = np.arange(int(b - 6 * w - 60), int(b + 6 * w + 60))
    if dim == 2:
        Ug = U_grid(Q, [xs, ys], table)
        dUy = np.zeros_like(Ug); dUy[:, 1:-1] = 0.5 * (Ug[:, 2:] - Ug[:, :-2])
    else:
        zs = np.arange(-40, 41)
        Ug = U_grid(Q, [xs, ys, zs], table)
        dUy = np.zeros_like(Ug); dUy[:, 1:-1, :] = 0.5 * (Ug[:, 2:, :] - Ug[:, :-2, :])
    y0 = b + w * rng.standard_normal(nray); th = sth * rng.standard_normal(nray)
    Y = y0[:, None] + th[:, None] * (xs[None, :] - x0)
    iy = np.clip(np.floor(Y).astype(int) - ys[0], 0, len(ys) - 2); fy = Y - np.floor(Y)
    ix = np.broadcast_to(np.arange(len(xs))[None, :], Y.shape)
    if dim == 2:
        g = -((1 - fy) * dUy[ix, iy] + fy * dUy[ix, iy + 1])
    else:
        z0 = w * rng.standard_normal(nray); tz = sth * rng.standard_normal(nray)
        Z = np.clip(np.round(z0[:, None] + tz[:, None] * (xs[None, :] - x0)).astype(int), -40, 40) + 40
        g = -((1 - fy) * dUy[ix, iy, Z] + fy * dUy[ix, iy + 1, Z])
    inner = np.concatenate([np.zeros((nray, 1)), np.cumsum(0.5 * (g[:, 1:] + g[:, :-1]), axis=1)], axis=1)
    xf = np.linspace(x1, x2, 200)
    Ii = np.array([np.interp(xf, xs, inner[r]) for r in range(nray)])
    vals = np.trapezoid(Ii, xf, axis=1) / (2 * (x2 - x1))
    return float(vals.mean()), float(vals.std() / np.sqrt(nray))


def light(Q=1.2, b=32, k0=0.8, w=8, X=80, eps=0.1, K=2_000_000, dim=2, modes=("full", "clock", "free"),
          ticked=False, xr=(-130, 210), yhalf=64, zhalf=24, xs_read=(40, 100), seed=949):
    """Weyl packet from (-X, b) along +x. Marks at two end times (packet centre near x = xs_read[0], [1])."""
    table = load_plane() if dim == 2 else load_cube()
    if dim == 2:
        lo = (xr[0], b - yhalf); shape = (xr[1] - xr[0], 2 * yhalf)
        c0 = (-X, b); kk = (k0, 0)
    else:
        lo = (xr[0], b - yhalf, -zhalf); shape = (xr[1] - xr[0], 2 * yhalf, 2 * zhalf)
        c0 = (-X, b, 0); kk = (k0, 0, 0)
    rng = np.random.default_rng(seed)
    u = rng.random(K)
    res = {}
    # control first: its speed fixes the read times
    order = ["free"] + [m for m in modes if m != "free"]
    tread = None
    t_start = time.time()
    for md in order:
        wk = Walk(lo, shape, Q, mode=md, m=0.0, eps=eps, ticked=ticked, table=table)
        wk.packet(c0, w, kk)
        if tread is None:
            v_est = np.cos(k0) * np.exp(-1 / (8 * w * w))
            tread = [int(round((xr_ + X) / v_est / eps)) for xr_ in xs_read]
        marks = []
        for nst in tread:
            wk.step(nst - wk.nstep)
            marks.append(wk.marks(K, u).astype(np.float64))
        res[md] = marks
    el = time.time() - t_start
    T = [n * eps for n in tread]
    out = dict(Q=Q, M=Q / np.pi, b=b, k0=k0, w=w, X=X, eps=eps, K=K, dim=dim, ticked=ticked, T=T,
               seconds=el)
    f0 = res["free"]
    xbar_c = [batch_mean(m[:, 0])[0] for m in f0]
    v = (xbar_c[1] - xbar_c[0]) / (T[1] - T[0])
    out["v"] = v
    yc = [batch_mean(m[:, 1]) for m in f0]
    out["control_y"] = [y[0] for y in yc]
    for md in modes:
        if md == "free":
            continue
        mk = res[md]
        xb = [batch_mean(m[:, 0])[0] for m in mk]
        # transverse offset field - control at each read (per-mark CRN difference -> batch se)
        dy = [batch_mean(mk[i][:, 1] - f0[i][:, 1]) for i in range(2)]
        ddy = mk[1][:, 1] - f0[1][:, 1] - (mk[0][:, 1] - f0[0][:, 1])
        ch, ch_se = batch_mean(ddy)
        dx = xb[1] - xb[0]
        alpha, alpha_se = -ch / dx, ch_se / dx                        # toward the source = positive
        Phi, Phi_se = phi_beam(Q, b, w, k0, -X, xb[0], xb[1], table, dim=dim)
        kap = alpha * v * v / Phi
        kap_se = abs(kap) * np.hypot(alpha_se / alpha, Phi_se / Phi) if alpha != 0 else float("nan")
        shap = [batch_mean(mk[i][:, 0] - f0[i][:, 0]) for i in range(2)]
        out[md] = dict(dy=[d[0] for d in dy], dy_se=[d[1] for d in dy], xbar=xb, alpha=alpha, alpha_se=alpha_se,
                       Phi=Phi, kappa_v2=kap, kappa_v2_se=kap_se, kappa_raw=alpha * b / (Q / np.pi),
                       shapiro_dx=[s[0] for s in shap], shapiro_dx_se=[s[1] for s in shap])
    return out


# ---------------------------------------------------------------------------------------------- fall
def fall(Q=1.2, a=48, m=2.0, w=4, eps=0.05, K=1_000_000, J=24, dim=2, diag=False, modes=("full", "free"),
         ticked=False, half=48, Tfrac=0.05, seed=949, zhalf=None):
    """Massive packet released at rest at distance a (axis or diagonal). Marks at J+1 times in [0, T],
    T = sqrt(Tfrac * 2 a / g_N) (displacement ~ Tfrac*a).  Signed position along the release direction n.
    Prediction D_GR(t): double time integral of the geodesic acceleration at rest -N grad N / L^2 (lattice field,
    'clock' mode: -N grad N), averaged over the control's marks at each read time."""
    table = load_plane() if dim == 2 else load_cube()
    n = np.zeros(dim); n[0] = 1
    if diag:
        n[:2] = 1 / np.sqrt(2)
    c = a * n
    ci = np.round(c).astype(int)
    if dim == 2:
        lo = tuple(ci - half); shape = (2 * half,) * 2
    else:
        lo = tuple(np.r_[ci[:2] - half, -(zhalf or half)]); shape = (2 * half, 2 * half, 2 * (zhalf or half))
    def U_at(p):
        p = np.asarray(p, float)
        base = np.floor(p).astype(int); f = p - base
        tot = 0.0
        for corner in np.ndindex(*(2,) * dim):
            wgt = np.prod([f[i] if corner[i] else 1 - f[i] for i in range(dim)])
            tot += wgt * U_grid(Q, [np.array([base[i] + corner[i]]) for i in range(dim)], table).ravel()[0]
        return tot
    grad = np.array([(U_at(c + np.eye(dim)[i]) - U_at(c - np.eye(dim)[i])) / 2 for i in range(dim)])
    gN = float(np.linalg.norm(grad))
    Uc = float(U_at(c))
    Nc, Lc = Nclock(Uc), Lruler(Uc)
    dN = (Nclock(Uc + 1e-6) - Nclock(Uc - 1e-6)) / 2e-6
    gGR = float(Nc * abs(dN) * gN / Lc ** 2)          # geodesic coordinate acceleration at rest (isotropic coords)
    T = np.sqrt(Tfrac * 2 * a / gN)
    nsteps = np.unique(np.round(np.linspace(0, T, J + 1) / eps).astype(int))
    t = nsteps * eps
    rng = np.random.default_rng(seed)
    u = rng.random(K)
    # geodesic acceleration field on the box (outward component along n), for the mark-averaged prediction
    coords = [np.arange(lo[i], lo[i] + shape[i]) for i in range(dim)]
    Ub = U_grid(Q, coords, table)
    Nb, Lb = Nclock(Ub), Lruler(Ub)
    acc = {}
    for md in modes:
        if md == "free":
            continue
        gr = np.gradient(Nb)
        gr = gr if dim > 1 else [gr]
        aout = sum(-(Nb * gr[i] / (Lb ** 2 if md == "full" else 1.0)) * n[i] for i in range(dim))
        acc[md] = aout
    proj, pred = {}, {md: [] for md in acc}
    t0 = time.time()
    for md in ["free"] + [x for x in modes if x != "free"]:
        wk = Walk(lo, shape, Q, mode=md, m=m, eps=eps, ticked=ticked, table=table)
        wk.packet(tuple(c), w, (0,) * dim)
        rows = []
        for ns in nsteps:
            wk.step(ns - wk.nstep)
            mk = wk.marks(K, u)
            rows.append(mk.astype(np.float64) @ n)
            if md == "free":
                idx = tuple(mk[:, i] - lo[i] for i in range(dim))
                for k2 in acc:
                    pred[k2].append(float(acc[k2][idx].mean()))
        proj[md] = rows
    el = time.time() - t0
    out = dict(Q=Q, M=Q / np.pi, a=a, m=m, w=w, eps=eps, K=K, dim=dim, diag=diag, ticked=ticked, gN=gN, gGR=gGR,
               U=Uc, T=float(T), t=t.tolist(), seconds=el,
               ctrl_spread=[float(np.std(r)) for r in proj["free"]])
    for md in modes:
        if md == "free":
            continue
        D, Dse = [], []
        for i in range(len(t)):
            mu, se = batch_mean(proj[md][i] - proj["free"][i])
            D.append(mu); Dse.append(se)
        D, Dse = np.array(D), np.array(Dse)
        g, gse, chi2 = fit_quad(t, D, Dse)
        ga = np.array(pred[md])
        vel = np.concatenate([[0], np.cumsum(0.5 * (ga[1:] + ga[:-1]) * np.diff(t))])
        Dp = np.concatenate([[0], np.cumsum(0.5 * (vel[1:] + vel[:-1]) * np.diff(t))])
        lam, lse, lchi2 = fit_lin(t, D, Dse, Dp)
        cw = float(np.exp(-1 / (2 * w * w)))       # lattice inverse-mass factor <cos 2k> (addendum 2)
        out[md] = dict(cw=cw, lam_lat=lam / cw, lam_lat_se=lse / cw, D=D.tolist(), Dse=Dse.tolist(), Dpred=Dp.tolist(), gpack=ga.tolist(),
                       g=g, g_se=gse, chi2=chi2, g_over_gN=-g / gN, g_over_gN_se=gse / gN, g_over_gGR=-g / gGR,
                       lam=lam, lam_se=lse, lam_chi2=lchi2)
    return out


def fit_lin(t, D, se, P):
    """D = alpha + beta t + lam * P(t), weighted, se inflated by sqrt(chi2_red) when > 1."""
    ok = se > 1e-9
    A = np.stack([np.ones_like(t), t, P], 1)[ok]
    W = 1 / se[ok]
    coef, *_ = np.linalg.lstsq(A * W[:, None], D[ok] * W, rcond=None)
    r = (D[ok] - A @ coef) * W
    chi2 = float((r ** 2).sum() / max(1, ok.sum() - 3))
    cov = np.linalg.pinv((A * W[:, None]).T @ (A * W[:, None]))
    return float(coef[2]), float(np.sqrt(cov[2, 2] * max(1.0, chi2))), chi2


def fit_quad(t, D, se):
    """D = alpha + beta t + g t^2/2, weighted; se floored (t = 0 points have se ~ 0); se inflated by sqrt(chi2_red)."""
    s = np.maximum(se, 1e-9)
    ok = se > 1e-9
    A = np.stack([np.ones_like(t), t, 0.5 * t * t], 1)[ok]
    W = 1 / s[ok]
    coef, *_ = np.linalg.lstsq(A * W[:, None], D[ok] * W, rcond=None)
    r = (D[ok] - A @ coef) * W
    dof = max(1, ok.sum() - 3)
    chi2 = float((r ** 2).sum() / dof)
    cov = np.linalg.pinv((A * W[:, None]).T @ (A * W[:, None]))
    gse = float(np.sqrt(cov[2, 2] * max(1.0, chi2)))
    return float(coef[2]), gse, chi2


def verdict(v, se, pred):
    if not np.isfinite(v) or not np.isfinite(se):
        return "—"
    z = abs(v - pred) / se if se > 0 else np.inf
    if z <= 2 and se < 0.1 * abs(pred):
        return "match"
    if z > 3:
        return "fails"
    return "inconclusive"


# ---------------------------------------------------------------------------------------------- parts
def probe_light():
    status("probe: light (2D plane)")
    L = []
    for k0, w in ((0.8, 8), (0.5, 12)):
        for b in (24, 32, 48):
            r = light(b=b, k0=k0, w=w)
            for md in ("full", "clock"):
                r[md]["verdict"] = verdict(r[md]["kappa_v2"], r[md]["kappa_v2_se"], 4.0 if md == "full" else 2.0)
            L.append(r)
            print(f"  light b={b} k0={k0} w={w}: v={r['v']:.4f} kappa*v^2 = {r['full']['kappa_v2']:.3f} "
                  f"± {r['full']['kappa_v2_se']:.3f} [{r['full']['verdict']}], clock-only "
                  f"{r['clock']['kappa_v2']:.3f} ± {r['clock']['kappa_v2_se']:.3f} [{r['clock']['verdict']}]; "
                  f"{r['seconds']:.1f}s", flush=True)
            save("probe_light", L)


def fall_line(r, tag=""):
    f = r["full"]
    print(f"  fall{tag} a={r['a']} {'diag' if r['diag'] else 'axis'} m={r['m']} w={r['w']} eps={r['eps']}: "
          f"lambda_lat = {f['lam_lat']:.4f} ± {f['lam_lat_se']:.4f} [{f.get('verdict', '')}] (lambda {f['lam']:.4f}, "
          f"cw {f['cw']:.4f}, chi2 {f['lam_chi2']:.2f}); "
          f"g/gN = {f['g_over_gN']:.4f} ± {f['g_over_gN_se']:.4f}, g/gGR = {f['g_over_gGR']:.4f}, 1-4U = "
          f"{1 - 4 * r['U']:.4f}" + (f"; clock-only lambda_lat {r['clock']['lam_lat']:.4f} ± {r['clock']['lam_lat_se']:.4f}"
                                    if 'clock' in r else "") + f"; {r['seconds']:.1f}s", flush=True)


def probe_fall():
    status("probe: fall from rest (2D plane)")
    F = []
    for a in (24, 32, 48, 64):
        for diag in (False, True):
            r = fall(a=a, m=2.0, diag=diag, modes=("full", "clock", "free"))
            for md in ("full", "clock"):
                r[md]["verdict"] = verdict(r[md]["lam_lat"], r[md]["lam_lat_se"], 1.0)
            F.append(r); fall_line(r)
            save("probe_fall", F)
    for kw in (dict(a=48, w=3), dict(a=48, w=6), dict(a=48, w=8), dict(a=32, m=1.0)):
        r = fall(**{**dict(m=2.0, modes=("full", "clock", "free")), **kw})
        for md in ("full", "clock"):
            r[md]["verdict"] = verdict(r[md]["lam_lat"], r[md]["lam_lat_se"], 1.0)
        F.append(r); fall_line(r)
        save("probe_fall", F)


def probe():
    t00 = time.time()
    probe_fall()
    probe_light()
    status(f"probe 2D done in {time.time() - t00:.0f}s")


def check3d():
    status("3D check: fall a=20 and light b=24")
    out = {}
    for dim in (3, 2):
        t0 = time.time()
        r = fall(a=20, m=2.0, dim=dim, half=24, zhalf=16, K=500_000)
        r["full"]["verdict"] = verdict(r["full"]["lam_lat"], r["full"]["lam_lat_se"], 1.0)
        out[f"fall{dim}d"] = r; fall_line(r, f"{dim}d")
        save("probe_3d", out)
    for dim in (2, 3):
        t0 = time.time()
        r = light(b=24, k0=0.8, w=6, X=50, dim=dim, eps=0.25, xr=(-70, 110), yhalf=28, zhalf=16, xs_read=(40, 70),
                  modes=("full", "free"), K=500_000)
        r["full"]["verdict"] = verdict(r["full"]["kappa_v2"], r["full"]["kappa_v2_se"], 4.0)
        out[f"light{dim}d"] = r
        print(f"  light{dim}d b=24: kappa*v^2 = {r['full']['kappa_v2']:.3f} ± {r['full']['kappa_v2_se']:.3f} "
              f"[{r['full']['verdict']}]; {time.time() - t0:.0f}s", flush=True)
        save("probe_3d", out)


if __name__ == "__main__":
    part = sys.argv[1] if len(sys.argv) > 1 else "probe"
    {"probe": probe, "fall": probe_fall, "light": probe_light, "check3d": check3d}[part]()
