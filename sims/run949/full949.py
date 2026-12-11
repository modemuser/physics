"""Run 949 full run.  python full949.py orbitA | orbitB | equiv | ticks | leak
Marks only leave each experiment. Predictions: ray ensembles of the walk's classical Hamiltonian (rays949)."""
import sys, time, json
import numpy as np
from walk949 import Walk
from rays949 import ensemble
from extfield949 import U_ext
from probe949 import fall2, rng_for, edge_frac, batches, slope_batches, vtot, NB, fl
from run949 import save, status

# ---------------------------------------------------------------------------------------------- orbits
ORBITS = {
    "A": dict(M=2.0, Rs=6, a=60, f=0.85, m=1.6, w=16, eps=0.0625),
    "B": dict(M=2.0, Rs=6, a=90, f=0.85, m=2.0, w=18, eps=0.05),
}


def apsides(t, x, y, kind="min"):
    """Times, angles, radii of the local minima (periapses) or maxima of r(t), refined by a parabola."""
    r = np.hypot(x, y)
    out = []
    for i in range(1, len(r) - 1):
        ok = (r[i] < r[i - 1] and r[i] <= r[i + 1]) if kind == "min" else (r[i] > r[i - 1] and r[i] >= r[i + 1])
        if not ok:
            continue
        y0, y1, y2 = r[i - 1], r[i], r[i + 1]
        den = y0 - 2 * y1 + y2
        d = 0.5 * (y0 - y2) / den if den != 0 else 0.0
        h = t[i + 1] - t[i]
        tt = t[i] + d * h
        xx = np.interp(tt, t, x); yy = np.interp(tt, t, y)
        out.append((tt, float(np.unwrap(np.arctan2(y, x))[i] + d * (np.unwrap(np.arctan2(y, x))[i + 1] -
                                                                   np.unwrap(np.arctan2(y, x))[i])), float(np.hypot(xx, yy))))
    return out


def orbit_stats(t, x, y, M):
    pe, ap = apsides(t, x, y, "min"), apsides(t, x, y, "max")
    res = dict(peri=pe, apo=ap)
    if len(pe) >= 2:
        P = pe[1][0] - pe[0][0]
        dphi = pe[1][1] - pe[0][1] - 2 * np.pi
        res.update(period=P, prec=dphi)
    if len(pe) >= 1 and len(ap) >= 1:
        rp, ra = np.mean([p[2] for p in pe]), np.mean([p[2] for p in ap])
        asm = 0.5 * (rp + ra); e = (ra - rp) / (ra + rp)
        res.update(rp=rp, ra=ra, asm=asm, e=e, prec_gr=6 * np.pi * M / (asm * (1 - e * e)))
        if "period" in res:
            res["kepler"] = res["period"] ** 2 * M / (4 * np.pi ** 2 * asm ** 3)
    return res


def orbit(name, modes=("full", "clock"), K=200_000, nper=1.7, reads_per=100, nray=4000):
    p = ORBITS[name]
    M, a, f, m, w, eps = p["M"], p["a"], p["f"], p["m"], p["w"], p["eps"]
    half = int(a + 6 * w)
    lo = (-half, -half); shape = (2 * half, 2 * half)
    coords = [np.arange(lo[i], lo[i] + shape[i]) for i in range(2)]
    U, ns = U_ext(M, p["Rs"], coords)
    v = f * np.sqrt(M / a)
    k0 = np.array([0.0, m * v]); c = np.array([float(a), 0.0])
    asm0 = a / (2 - f * f)
    P0 = 2 * np.pi * np.sqrt(asm0 ** 3 / M)
    T = nper * P0
    nsteps = np.unique(np.round(np.linspace(0, T, int(nper * reads_per) + 1) / eps).astype(int))
    t = nsteps * eps
    out = dict(params=p, U0=float(U.max()), nsrc=ns, k0=k0.tolist(), v=v, T=float(T), t=t.tolist(), K=K)
    status(f"orbit {name}: {len(nsteps)} reads, {nsteps[-1]} steps per mode, box {shape}")
    for md in modes:
        u = rng_for(f"orbit-{name}-{md}").random(K)
        t0 = time.time()
        wk = Walk(lo, shape, 0.0, mode=md, m=m, eps=eps, Ufield=U)
        wk.packet(tuple(c), w, tuple(k0))
        xb, yb, edge = [], [], 0.0
        for j, ns_ in enumerate(nsteps):
            wk.step(ns_ - wk.nstep)
            mk = wk.marks(K, u)
            edge = max(edge, edge_frac(mk, lo, shape))
            xb.append(batches(mk[:, 0].astype(float))); yb.append(batches(mk[:, 1].astype(float)))
            if j % 20 == 0:
                status(f"orbit {name} {md}: read {j}/{len(nsteps)}, t={t[j]:.0f}, {time.time() - t0:.0f}s")
        xb, yb = np.array(xb).T, np.array(yb).T          # (NB, nt)
        X, Y = xb.mean(0), yb.mean(0)
        st = orbit_stats(t, X, Y, M)
        per_b = [orbit_stats(t, xb[i], yb[i], M) for i in range(NB)]
        se = {}
        for key in ("period", "prec", "kepler", "asm", "e"):
            vals = [q[key] for q in per_b if key in q]
            if len(vals) > 2:
                se[key] = float(np.std(vals, ddof=1) / np.sqrt(len(vals)))
        rays = {}
        for disp in ("lat", "gr"):
            xy = ensemble(0.0, lo, shape, None, md, m, c, w, k0, t, None, disp, nray, Ufield=U, full_xy=True)
            rays[disp] = orbit_stats(t, xy[:, 0], xy[:, 1], M)
            rays[disp]["x"] = xy[:, 0].tolist(); rays[disp]["y"] = xy[:, 1].tolist()
        pt = ensemble(0.0, lo, shape, None, md, m, c, 1e6, k0, t, None, "gr", 1, Ufield=U, full_xy=True)  # point, GR
        rays["point_gr"] = orbit_stats(t, pt[:, 0], pt[:, 1], M)
        out[md] = dict(x=X.tolist(), y=Y.tolist(), stats=st, se=se, rays=rays, edge=edge, seconds=time.time() - t0)
        for key in ("prec", "period"):
            if key in st and key in rays["lat"]:
                lam = st[key] / rays["lat"][key]
                lse = se.get(key, np.nan) / abs(rays["lat"][key])
                out[md][f"lam_{key}"] = lam; out[md][f"lam_{key}_se"] = lse
                out[md][f"verdict_{key}"] = vtot(lam, lse)
        save(f"orbit{name}", out)
        print(f"  orbit {name} {md}: prec {st.get('prec', np.nan):.4f} ± {se.get('prec', np.nan):.4f} rad/orbit "
              f"(rays {rays['lat'].get('prec', np.nan):.4f}, GR rays {rays['gr'].get('prec', np.nan):.4f}, point GR "
              f"{rays['point_gr'].get('prec', np.nan):.4f}, 6piM/a(1-e^2) {st.get('prec_gr', np.nan):.4f}); period "
              f"{st.get('period', np.nan):.1f} ± {se.get('period', np.nan):.1f} (rays {rays['lat'].get('period', np.nan):.1f}); "
              f"Kepler {st.get('kepler', np.nan):.4f} (rays {rays['lat'].get('kepler', np.nan):.4f}, point GR "
              f"{rays['point_gr'].get('kepler', np.nan):.4f}); e {st.get('e', np.nan):.3f}; edge {edge:.1e}; "
              f"{time.time() - t0:.0f}s", flush=True)
    return out


# ---------------------------------------------------------------------------------------------- equivalence
def equiv():
    status("equivalence: m x w grid")
    E = []
    for m in (0.5, 1.0, 2.0, 4.0):
        for w in (3, 4, 6, 8):
            eps = min(0.1, 0.1 / m)
            r = fall2(a=48, m=m, w=w, eps=eps, modes=("full", "free"), nray=6000, half=None)
            E.append(r); fl(r); save("equiv", E)


def ticks():
    status("tick granularity: eps scan and ticked gates")
    R = []
    for eps in (0.025, 0.05, 0.1, 0.15, 0.2, 0.3):
        for m in (1.0, 2.0):
            r = fall2(a=48, m=m, w=4, eps=eps, modes=("full", "free"), nray=6000, half=None)
            r["ticked"] = False
            R.append(r); fl(r, f" eps={eps}"); save("ticks", R)
    for phase in ("random", "zero"):          # 'zero' (clocks start in step) is exploratory, added after the smoke test
        for eps in (0.05, 0.1):
            r = fall_ticked(eps, phase=phase)
            R.append(r); fl(r, f" TICKED({phase}) eps={eps}"); save("ticks", R)


def fall_ticked(eps, a=48, m=2.0, w=4, phase="random"):
    """Same as fall2 but every gate fires only on its own ticks (deterministic accumulators)."""
    import probe949
    orig = probe949.Walk
    class TW(orig):
        def __init__(self, *aa, **kw):
            kw["ticked"] = True
            kw["tick_phase"] = phase
            super().__init__(*aa, **kw)
    probe949.Walk = TW
    try:
        r = probe949.fall2(a=a, m=m, w=w, eps=eps, modes=("full", "free"), nray=6000, half=None)
    finally:
        probe949.Walk = orig
    r["ticked"] = True; r["tick_phase"] = phase
    return r


# ---------------------------------------------------------------------------------------------- leak
def leak_fall(a=48, m=2.0, w=4, eps=0.05, gamma=0.0, ntraj=16, K=1_000_000, J=24, half=64, Tfrac=0.05):
    from green949 import load_plane, U_grid
    from rays949 import D_ray
    table = load_plane()
    n = np.array([1.0, 0.0]); c = a * n
    lo = (a - half, -half); shape = (2 * half, 2 * half)
    gN = 1.2 / np.pi / a ** 2
    T = np.sqrt(Tfrac * 2 * a / gN)
    nsteps = np.unique(np.round(np.linspace(0, T, J + 1) / eps).astype(int))
    t = nsteps * eps
    Kt = K // ntraj
    proj = {"full": [[] for _ in nsteps], "free": [[] for _ in nsteps]}
    nleak = 0
    t0 = time.time()
    for j in range(ntraj):
        for md in ("full", "free"):
            u = rng_for(f"leak-{a}-{m}-{w}-{eps}-{gamma}-{j}-{md}").random(Kt)
            wk = Walk(lo, shape, 1.2, mode=md, m=m, eps=eps, table=table, leak=gamma, leak_seed=1000 + j)
            wk.packet(tuple(c), w, (0, 0))
            for i, ns_ in enumerate(nsteps):
                wk.step(ns_ - wk.nstep)
                proj[md][i].append(wk.marks(Kt, u).astype(float) @ n)
            if md == "full":
                nleak += wk.nleak
    # one batch = one trajectory (field and control share the leak seed), so errors include kick-to-kick scatter
    Db = np.array([[np.mean(proj["full"][i][j] - proj["free"][i][j]) for i in range(len(t))] for j in range(ntraj)])
    D = Db.mean(0)
    P = D_ray(1.2, lo, shape, table, "full", m, c, w, np.zeros(2), t, n, "lat", 6000)
    lam, lse = slope_batches(Db, P)
    from run949 import fit_quad
    g, gse, chi2 = fit_quad(t, D, Db.std(0, ddof=1) / np.sqrt(ntraj))
    spread = float(np.std(np.concatenate(proj["full"][-1])))
    return dict(a=a, m=m, w=w, eps=eps, gamma=gamma, ntraj=ntraj, t=t.tolist(), D=D.tolist(), Dray=P.tolist(),
                lam=lam, lam_se=lse, g_over_gN=-g / gN, g_over_gN_se=gse / gN, events=nleak / ntraj,
                spread_end=spread, seconds=time.time() - t0)


def leak():
    status("leak: heat events erase the direction bit")
    Lk = []
    for gamma in (0.0, 0.003, 0.03, 0.3):
        for m in (1.0, 2.0):
            r = leak_fall(m=m, gamma=gamma, eps=0.05)
            Lk.append(r)
            print(f"  leak gamma={gamma} m={m}: lambda_ray = {r['lam']:.4f} ± {r['lam_se']:.4f}; g/gN {r['g_over_gN']:.4f} ± "
                  f"{r['g_over_gN_se']:.4f}; events/traj {r['events']:.0f}; end spread {r['spread_end']:.1f}; "
                  f"{r['seconds']:.0f}s", flush=True)
            save("leak", Lk)


if __name__ == "__main__":
    part = sys.argv[1]
    t0 = time.time()
    if part.startswith("orbit"):
        orbit(part[-1], modes=("full", "clock") if part[-1] == "A" else ("full",))
    else:
        {"equiv": equiv, "ticks": ticks, "leak": leak}[part]()
    status(f"full {part} done in {time.time() - t0:.0f}s")
