"""Run 949 probe v2 (addendum 3).  python probe949.py fall | light | check3d | all
Marks only leave each experiment; predictions are ray ensembles of the walk's classical Hamiltonian (rays949)."""
import sys, time, zlib, json
import numpy as np
from walk949 import Walk
from rays949 import D_ray
from green949 import U_grid, load_plane, load_cube, Nclock, Lruler
from run949 import save, status, verdict, fit_quad

NB = 20
EDGE = 8
SYS = 0.01      # addendum 3b: systematic floor of the semiclassical (ray) prediction, 1 %


def vtot(lam, se):
    return verdict(lam, float(np.hypot(se, SYS)), 1.0)


def rng_for(tag):
    return np.random.default_rng(zlib.crc32(tag.encode()))


def edge_frac(mk, lo, shape):
    near = np.zeros(len(mk), bool)
    for i in range(mk.shape[1]):
        near |= (mk[:, i] - lo[i] < EDGE) | (lo[i] + shape[i] - 1 - mk[:, i] < EDGE)
    return float(near.mean())


def slope_batches(Dm_b, P):
    """Dm_b: (NB, nt) per-batch measured series; P: prediction series. lambda = sum(D P)/sum(P^2) (unweighted
    LS through the origin), error from the scatter of per-batch slopes (keeps the CRN/time correlations)."""
    lam_b = (Dm_b * P).sum(1) / (P * P).sum()
    lam = float(lam_b.mean())
    return lam, float(lam_b.std(ddof=1) / np.sqrt(len(lam_b)))


def batches(v):
    return v[: len(v) // NB * NB].reshape(NB, -1).mean(1)


def fall2(Q=1.2, a=48, m=2.0, w=4, eps=0.05, K=1_000_000, J=24, dim=2, diag=False, modes=("full", "clock", "free"),
          half=48, zhalf=None, Tfrac=0.05, nray=8000):
    table = load_plane() if dim == 2 else load_cube()
    if half is None:            # adaptive box: 6 sigma of the free spread at the last read (+8), at least 48
        T_ = np.sqrt(Tfrac * 2 * a / (Q / np.pi / a ** 2))
        half = int(max(48, 6 * np.sqrt(w * w + (T_ / (2 * m * w)) ** 2) + 8))
    tag = f"fall-{Q}-{a}-{m}-{w}-{eps}-{dim}-{diag}-{half}"
    n = np.zeros(dim); n[0] = 1
    if diag:
        n[:2] = 1 / np.sqrt(2)
    c = a * n
    ci = np.round(c).astype(int)
    if dim == 2:
        lo = tuple(int(v) for v in ci - half); shape = (2 * half,) * 2
    else:
        lo = tuple(int(v) for v in np.r_[ci[:2] - half, -(zhalf or half)])
        shape = (2 * half, 2 * half, 2 * (zhalf or half))
    gN = Q / np.pi / a ** 2
    T = np.sqrt(Tfrac * 2 * a / gN)
    nsteps = np.unique(np.round(np.linspace(0, T, J + 1) / eps).astype(int))
    t = nsteps * eps
    u = rng_for(tag).random(K)
    proj, edge = {}, 0.0
    t0 = time.time()
    for md in modes:
        wk = Walk(lo, shape, Q, mode=md, m=m, eps=eps, table=table)
        wk.packet(tuple(c), w, (0,) * dim)
        rows = []
        for ns in nsteps:
            wk.step(ns - wk.nstep)
            mk = wk.marks(K, u)
            edge = max(edge, edge_frac(mk, lo, shape))
            rows.append(mk.astype(np.float64) @ n)
        proj[md] = rows
    el = time.time() - t0
    Uc = float(U_grid(Q, [np.array([v]) for v in ci], table).ravel()[0])
    out = dict(Q=Q, M=Q / np.pi, a=a, m=m, w=w, eps=eps, K=K, dim=dim, diag=diag, gN=gN, U=Uc, T=float(T),
               t=t.tolist(), seconds=el, edge=edge, valid=edge < 1e-3)
    t1 = time.time()
    for md in modes:
        if md == "free":
            continue
        Db = np.array([batches(proj[md][i] - proj["free"][i]) for i in range(len(t))]).T     # (NB, nt)
        D = Db.mean(0); Dse = Db.std(0, ddof=1) / np.sqrt(NB)
        Pl = D_ray(Q, lo, shape, table, md, m, c, w, np.zeros(dim), t, n, "lat", nray)
        Pg = D_ray(Q, lo, shape, table, md, m, c, w, np.zeros(dim), t, n, "gr", nray)
        lam, lse = slope_batches(Db, Pl)
        lg, lgse = slope_batches(Db, Pg)
        g, gse, chi2 = fit_quad(t, D, Dse)
        out[md] = dict(D=D.tolist(), Dse=Dse.tolist(), Dray=Pl.tolist(), Dgr=Pg.tolist(), lam=lam, lam_se=lse,
                       lam_gr=lg, lam_gr_se=lgse, g_over_gN=-g / gN, g_over_gN_se=gse / gN,
                       ray_g_over_gN=float(-2 * Pl[-1] / t[-1] ** 2 / gN),
                       verdict=vtot(lam, lse) if edge < 1e-3 else "invalid (wall)", verdict_stat=verdict(lam, lse, 1.0))
    out["ray_seconds"] = time.time() - t1
    return out


def light2(Q=1.2, b=32, k0=0.8, w=8, X=80, eps=0.1, K=2_000_000, dim=2, modes=("full", "clock", "free"),
           xr=(-130, 210), yhalf=128, zhalf=48, xs_read=(20, 45, 70, 100), nray=8000):
    table = load_plane() if dim == 2 else load_cube()
    tag = f"light-{Q}-{b}-{k0}-{w}-{X}-{eps}-{dim}"
    if dim == 2:
        lo = (xr[0], b - yhalf); shape = (xr[1] - xr[0], 2 * yhalf); c0 = np.array([-X, b], float)
        kk = np.array([k0, 0.0]); ny = np.array([0.0, 1.0])
    else:
        lo = (xr[0], b - yhalf, -zhalf); shape = (xr[1] - xr[0], 2 * yhalf, 2 * zhalf)
        c0 = np.array([-X, b, 0], float); kk = np.array([k0, 0, 0.0]); ny = np.array([0.0, 1.0, 0.0])
    v_est = np.cos(k0) * np.exp(-1 / (8 * w * w))
    nsteps = [int(round((x + X) / v_est / eps)) for x in xs_read]
    t = np.array(nsteps) * eps
    u = rng_for(tag).random(K)
    ys, xs, edge = {}, {}, 0.0
    t0 = time.time()
    for md in modes:
        wk = Walk(lo, shape, Q, mode=md, m=0.0, eps=eps, table=table)
        wk.packet(tuple(c0), w, tuple(kk))
        yr, xr_ = [], []
        for ns in nsteps:
            wk.step(ns - wk.nstep)
            mk = wk.marks(K, u)
            edge = max(edge, edge_frac(mk, lo, shape))
            yr.append(mk[:, 1].astype(np.float64)); xr_.append(mk[:, 0].astype(np.float64))
        ys[md], xs[md] = yr, xr_
    el = time.time() - t0
    out = dict(Q=Q, M=Q / np.pi, b=b, k0=k0, w=w, X=X, eps=eps, K=K, dim=dim, t=t.tolist(), seconds=el, edge=edge,
               valid=edge < 1e-3, xbar=[float(x.mean()) for x in xs["free"]])
    for md in modes:
        if md == "free":
            continue
        Db = np.array([batches(ys[md][i] - ys["free"][i]) for i in range(len(t))]).T
        D = Db.mean(0); Dse = Db.std(0, ddof=1) / np.sqrt(NB)
        Pl = D_ray(Q, lo, shape, table, md, 0.0, c0, w, kk, t, ny, "lat", nray)
        Pg = D_ray(Q, lo, shape, table, md, 0.0, c0, w, kk, t, ny, "gr", nray)
        lam, lse = slope_batches(Db, Pl)
        kap = 4.0 if md == "full" else 2.0
        out[md] = dict(dy=D.tolist(), dy_se=Dse.tolist(), dy_ray=Pl.tolist(), dy_gr=Pg.tolist(), lam=lam, lam_se=lse,
                       kappa_eff=kap * lam, kappa_eff_se=kap * lse,
                       verdict=vtot(lam, lse) if edge < 1e-3 else "invalid (wall)", verdict_stat=verdict(lam, lse, 1.0))
    # first-order kappa from the last chord and the GR rays' own angle (comparison only)
    if "full" in out and "clock" in out:
        out["ray_ratio_full_clock"] = float(out["full"]["dy_ray"][-1] / out["clock"]["dy_ray"][-1])
    return out


def fl(r, tag=""):
    f = r["full"]
    s = (f"  fall{tag} a={r['a']} {'diag' if r['diag'] else 'axis'} m={r['m']} w={r['w']}: lambda_ray = {f['lam']:.4f}"
         f" ± {f['lam_se']:.4f} [{f['verdict']}]; vs GR rays {f['lam_gr']:.4f}; g/gN {f['g_over_gN']:.3f} "
         f"(rays {f['ray_g_over_gN']:.3f})")
    if "clock" in r:
        s += f"; clock-only lambda_ray {r['clock']['lam']:.4f} ± {r['clock']['lam_se']:.4f} [{r['clock']['verdict']}]"
    print(s + f"; edge {r['edge']:.1e}; {r['seconds']:.0f}+{r['ray_seconds']:.0f}s", flush=True)


def ll(r, tag=""):
    f = r["full"]
    s = (f"  light{tag} b={r['b']} k0={r['k0']} w={r['w']}: lambda_L = {f['lam']:.4f} ± {f['lam_se']:.4f} "
         f"[{f['verdict']}] -> kappa_eff {f['kappa_eff']:.3f} ± {f['kappa_eff_se']:.3f}; dy last {f['dy'][-1]:.3f} "
         f"(rays {f['dy_ray'][-1]:.3f}, GR rays {f['dy_gr'][-1]:.3f})")
    if "clock" in r:
        c = r["clock"]
        s += (f"; clock-only lambda {c['lam']:.4f} ± {c['lam_se']:.4f} [{c['verdict']}] -> {c['kappa_eff']:.3f}; "
              f"ray full/clock {r['ray_ratio_full_clock']:.3f}")
    print(s + f"; edge {r['edge']:.1e}; {r['seconds']:.0f}s", flush=True)


def part_fall():
    status("probe v2: fall (2D)")
    F = []
    grid = [dict(a=a, diag=d) for a in (24, 32, 48, 64) for d in (False, True)]
    grid += [dict(a=48, w=3), dict(a=48, w=6), dict(a=48, w=8), dict(a=32, m=1.0)]
    grid += [dict(a=40, diag=True, m=1.5, w=5), dict(a=56, m=3.0, w=3.5, eps=0.025)]       # fresh confirmation
    for kw in grid:
        r = fall2(**kw)
        F.append(r); fl(r); save("probe2_fall", F)


def part_light():
    status("probe v2: light (2D)")
    L = []
    grid = [dict(b=b, k0=0.8, w=8) for b in (24, 32, 48)] + [dict(b=b, k0=0.5, w=12) for b in (24, 32, 48)]
    grid += [dict(b=40, k0=0.6, w=10)]                                                     # fresh confirmation
    for kw in grid:
        r = light2(**kw)
        L.append(r); ll(r); save("probe2_light", L)


def part_3d():
    status("probe v2: 3D checks")
    out = {}
    for dim in (3, 2):
        r = fall2(a=20, m=2.0, dim=dim, half=24, zhalf=16, K=500_000, modes=("full", "free"), nray=4000)
        out[f"fall{dim}d"] = r; fl(r, f"{dim}d"); save("probe2_3d", out)
    for dim in (2, 3):
        r = light2(b=40, k0=0.8, w=8, X=30, eps=0.25, dim=dim, xr=(-60, 80), yhalf=50, zhalf=50,
                   xs_read=(10, 25, 40, 50), K=500_000, modes=("full", "free"), nray=4000)
        out[f"light{dim}d"] = r; ll(r, f"{dim}d"); save("probe2_3d", out)


if __name__ == "__main__":
    p = sys.argv[1] if len(sys.argv) > 1 else "all"
    t0 = time.time()
    if p in ("fall", "all"):
        part_fall()
    if p in ("light", "all"):
        part_light()
    if p in ("check3d",):
        part_3d()
    status(f"probe v2 {p} done in {time.time() - t0:.0f}s")
