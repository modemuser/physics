"""Run 969 sweep runner.  python run969.py ball R k | box a b c k | sweep NAME
Writes results/runs/<tag>.json (+ <tag>_Q.npz) and refreshes results/live.json via report969."""
import os, sys, json, time, resource
import numpy as np
from solver969 import Body, lazy_avg
from green969 import load, kernel_value

HERE = os.path.dirname(os.path.abspath(__file__))
RUNS = os.path.join(HERE, "results", "runs")
MARGIN = 4
DIRS = [(1, 0, 0), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 2, 1), (3, 2, 1)]


def log(s):
    print(s, flush=True)


def mask_ball(R):
    H = R + MARGIN
    a = np.arange(-H, H + 1)
    x, y, z = np.meshgrid(a, a, a, indexing="ij")
    return (x * x + y * y + z * z) <= R * R, np.array([H, H, H], float)


def mask_box(a, b, c):
    dims = (a, b, c)
    m = np.zeros(tuple(d + 2 * MARGIN for d in dims), bool)
    m[MARGIN:MARGIN + a, MARGIN:MARGIN + b, MARGIN:MARGIN + c] = True
    ctr = np.array([MARGIN + (d - 1) / 2 for d in dims])  # geometric centre (cell coords)
    return m, ctr


def U_points(pts, cells, Qc, G, c5, chunk_elems=2.5e7):
    """Direct sum U(p) = sum_t Q_t Gz(p - t) for integer points pts (n,3)."""
    out = np.empty(len(pts))
    per = max(1, int(chunk_elems // len(cells)))
    for i in range(0, len(pts), per):
        P = pts[i:i + per]
        d = P[:, None, :] - cells[None, :, :]
        K = kernel_value(d[..., 0], d[..., 1], d[..., 2], G, c5)
        out[i:i + per] = K @ Qc
    return out


def kappa_of(U, dU):
    """kappa = alpha'/psi^2 with alpha = (2-U)/(2+U), psi = 1 + U/2; dU = dU/dr (outward)."""
    return -16 * dU / (2 + U) ** 4


def measure(tag, kind, mask, ctr, k, geom):
    t0 = time.time()
    b = Body(mask, k, log=log)
    b.solve()
    b.refine_core()
    M = b.Q.sum() / np.pi
    out = dict(tag=tag, kind=kind, k=k, geom=geom, n=int(b.n), M=M, P=list(b.P), cg_iters=b.iters,
               cg_res=b.true_res, ident_err=b.ident_err, t_kernel=b.t_kernel, t_cg=b.t_cg, t_core=b.t_core,
               core_iters=b.core_iters, core_vs_cg=b.core_vs_cg)
    w = b.w
    S = mask
    # gap: min of w over matter = 2 - U_max (U_max is on matter)
    wS = np.where(S, w, np.inf)
    imin = np.unravel_index(np.argmin(wS), S.shape)
    out["gap"] = float(wS[imin])
    out["gap_at"] = list(np.array(imin) - ctr)
    Ug = b.Ugrid
    out["U_max_vac"] = float(Ug[~S].max())
    # depth layers (0 = boundary layer)
    depth = np.full(S.shape, -1, np.int32)
    cur = S.copy()
    d = 0
    while cur.any():
        inner = (lazy_avg(cur.astype(np.float64)) > 1 - 1e-12) & cur
        depth[cur & ~inner] = d
        cur = inner
        d += 1
    Qg = np.zeros(S.shape)
    Qg[b.idx] = b.Q
    nl = min(d, 60)
    out["layer_n"] = [int((depth == L).sum()) for L in range(nl)]
    out["layer_Q"] = [float(Qg[depth == L].sum()) for L in range(nl)]
    # log10 w by layer (min, max) -> core profile
    out["layer_logw_min"] = [float(np.log10(max(w[depth == L].min(), 1e-320))) for L in range(nl)]
    out["layer_logw_max"] = [float(np.log10(max(w[depth == L].max(), 1e-320))) for L in range(nl)]
    out["n_skin"] = out["layer_n"][0]
    out["skin_share"] = out["layer_Q"][0] / b.Q.sum()
    out["heat_per_skin_cell"] = out["layer_Q"][0] / out["n_skin"]
    # face skin: cells with a face neighbour outside S
    face = np.zeros(S.shape, bool)
    for ax in range(3):
        for s in (1, -1):
            face |= S & ~np.roll(S, s, axis=ax)
    out["n_face_skin"] = int(face.sum())
    out["face_skin_share"] = float(Qg[face].sum() / b.Q.sum())
    # radial profile (balls): mean Q and log10 w per integer radius
    X = np.stack(np.nonzero(S), 1) - ctr
    rr = np.sqrt((X ** 2).sum(1))
    if kind == "ball":
        rb = np.floor(rr + 0.5).astype(int)
        cnt = np.bincount(rb)
        out["rad_r"] = list(range(len(cnt)))
        out["rad_Q"] = list(np.bincount(rb, b.Q) / np.maximum(cnt, 1))
        lw = np.log10(np.maximum(w[b.idx], 1e-320))
        out["rad_logw"] = list(np.bincount(rb, lw) / np.maximum(cnt, 1))
    # ---- exterior along rays (direct sum over cells carrying the heat) ----
    G, c5 = load()
    keep = b.Q > 1e-15 * b.Q.max()
    cells = np.stack([i[keep] for i in b.idx], 1).astype(np.int64)
    Qc = b.Q[keep]
    cint = np.round(ctr).astype(int) if kind == "ball" else None
    rays = []
    if kind == "ball":
        R = geom["R"]
        rs = R + 0.5
        for dvec in DIRS:
            dv = np.array(dvec)
            L = np.linalg.norm(dv)
            nmin = int(np.floor(R / L)) + 1
            ns = np.unique(np.concatenate([np.arange(nmin, nmin + 8),
                                           np.round(np.geomspace(nmin, 12 * rs / L, 40)).astype(int)]))
            pts = cint[None, :] + ns[:, None] * dv[None, :]
            Up = U_points(pts, cells, Qc, G, c5)
            rays.append(dict(d=dvec, r=list(ns * L), U=list(Up)))
        out["rays"] = rays
        # fit U = Mf/r + A(3-5s4)/r^3 + (B0 + B1 s4)/r^5 on r >= 2 rs (surface multipoles decayed), then
        # extrapolate in to the skin r_s = R + 1/2
        rows, ys = [], []
        for ray in rays:
            dv = np.array(ray["d"], float)
            s4 = (dv ** 4).sum() / (dv ** 2).sum() ** 2
            for r, U in zip(ray["r"], ray["U"]):
                if r < 2 * rs:
                    continue
                rows.append([1 / r, (3 - 5 * s4) / r ** 3, 1 / r ** 5, s4 / r ** 5])
                ys.append(U)
        rows, ys = np.array(rows), np.array(ys)
        cf, *_ = np.linalg.lstsq(rows / ys[:, None], np.ones(len(ys)), rcond=None)
        resid = rows @ cf / ys - 1
        cf = [float(v) for v in cf]
        out["fit"] = dict(c=cf, names=["Mf", "A", "B0", "B1"], npts=len(ys), max_rel_resid=float(np.abs(resid).max()),
                          A_over_M=cf[1] / M, Mf_over_M=cf[0] / M)

        def Uf(r, s4, deriv=False):
            if not deriv:
                return cf[0] / r + cf[1] * (3 - 5 * s4) / r ** 3 + (cf[2] + cf[3] * s4) / r ** 5
            return -cf[0] / r ** 2 - 3 * cf[1] * (3 - 5 * s4) / r ** 4 - 5 * (cf[2] + cf[3] * s4) / r ** 6
        kap = {}
        for name, s4 in [("axis", 1.0), ("face", 0.5), ("body", 1 / 3), ("avg", 0.6)]:
            kap[name] = float(kappa_of(Uf(rs, s4), Uf(rs, s4, True)) * M)
            kap["U_" + name] = float(Uf(rs, s4))
        # monopole only (M/r)
        x = M / (2 * rs)
        kap["mono_formula"] = 4 * x * x / (1 + x) ** 4
        kap["delta"] = 1 - x
        out["kappaM"] = kap
        # exterior deviation from M/r and from M/r + lattice cubic M(3-5s4)/(16 r^3)
        dev = []
        for ray in rays:
            dv = np.array(ray["d"], float)
            s4 = (dv ** 4).sum() / (dv ** 2).sum() ** 2
            r = np.array(ray["r"]); U = np.array(ray["U"])
            dev.append(dict(d=ray["d"], dr=list(r - rs), rel=list(U / (M / r) - 1),
                            rel_cub=list(U / (M / r + M * (3 - 5 * s4) / (16 * r ** 3)) - 1)))
        out["dev"] = dev
    # ---- surface kappa from face links: quadratic extrapolation of exterior U to the surface ----
    kl, kM_loc, pos = [], [], []
    tot = 0.0
    for ax in range(3):
        for s in (1, -1):
            sh = lambda j: np.roll(S, -s * j, axis=ax)
            surf = S & ~sh(1)  # s in S, y = s + s*e outside
            ii = np.array(np.nonzero(surf))
            def U_at(j):
                jj = ii.copy(); jj[ax] += s * j
                return Ug[tuple(jj)]
            u1, u2, u3 = U_at(1), U_at(2), U_at(3)  # at 0.5, 1.5, 2.5 from surface
            # quadratic through (0.5,u1),(1.5,u2),(2.5,u3): value and slope at 0
            # quadratic p(t) through (0.5,u1),(1.5,u2),(2.5,u3), t = distance from the surface
            a2 = (u1 - 2 * u2 + u3) / 2
            dU0 = (u2 - u1) + a2 * ((0 - 0.5) + (0 - 1.5))
            U0 = u1 + (u2 - u1) * (-0.5) + a2 * (-0.5) * (-1.5)
            kk = kappa_of(U0, dU0)
            kl.append(kk)
            pos.append((ii.T.astype(float) - ctr) + 0.5 * s * np.eye(3)[ax])
            tot += kk.sum()
    kl = np.concatenate(kl); pos = np.concatenate(pos)
    if kind == "ball":
        A_true = 4 * np.pi * (geom["R"] + 0.5) ** 2
    else:
        a_, b_, c_ = geom["dims"]
        A_true = 2 * (a_ * b_ + b_ * c_ + a_ * c_)
    out["kappa_link"] = dict(area_avg_kM=float(tot / A_true * M), A_true=A_true, n_links=int(len(kl)),
                             gauss_conductor_kM=float(np.pi * M * M / (4 * A_true)))
    if kind == "box":
        a_, b_, c_ = geom["dims"]
        h = np.array([a_, b_, c_]) / 2
        # face centre of the largest face pair (+z face if c is long axis -> use x face), mid-edge, corner
        def nearest(p):
            j = np.argmin(((pos - p) ** 2).sum(1)); return float(kl[j] * M)
        out["kappa_link"]["face_centre_kM"] = nearest(np.array([h[0], 0, 0]))
        out["kappa_link"]["end_face_centre_kM"] = nearest(np.array([0, 0, h[2]]))
        out["kappa_link"]["mid_edge_kM"] = nearest(np.array([h[0], h[1] - 0.5, 0]))
        out["kappa_link"]["corner_kM"] = nearest(h - 0.5 * np.array([0, 1, 1]))
        out["kappa_link"]["min_kM"] = float(kl.min() * M); out["kappa_link"]["max_kM"] = float(kl.max() * M)
    if kind == "ball":
        out["kappa_link"]["spread_kM"] = [float(np.percentile(kl * M, q)) for q in (1, 50, 99)]
    out["t_total"] = time.time() - t0
    out["maxrss_GB"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e9
    os.makedirs(RUNS, exist_ok=True)
    json.dump(out, open(os.path.join(RUNS, tag + ".json"), "w"))
    np.savez_compressed(os.path.join(RUNS, tag + "_Q.npz"), Q=b.Q.astype(np.float64), idx=np.array(b.idx, np.int16),
                        logw=np.log10(np.maximum(w[b.idx], 1e-320)).astype(np.float32))
    log(f"[{tag}] n={b.n} M={M:.4f} gap={out['gap']:.3e} skin={out['skin_share']:.4f} "
        + (f"M/(R+.5)={M / (geom['R'] + .5):.5f} kM(avg)={out['kappaM']['avg']:.6f} " if kind == 'ball' else "")
        + f"link kM={out['kappa_link']['area_avg_kM']:.5f} t={out['t_total']:.1f}s rss={out['maxrss_GB']:.1f}GB")
    return out


def run_one(spec):
    kind = spec[0]
    if kind == "ball":
        R, k = int(spec[1]), float(spec[2])
        m, c = mask_ball(R)
        return measure(f"ball_R{R}_k{k}", "ball", m, c, k, dict(R=R))
    a, b_, c_, k = int(spec[1]), int(spec[2]), int(spec[3]), float(spec[4])
    m, c = mask_box(a, b_, c_)
    return measure(f"box_{a}x{b_}x{c_}_k{k}", "box", m, c, k, dict(dims=[a, b_, c_]))


if __name__ == "__main__":
    import subprocess
    if sys.argv[1] == "sweep":
        specs = [l.split() for l in open(sys.argv[2]) if l.strip() and not l.startswith("#")]
        for sp in specs:
            tag = (f"ball_R{sp[1]}_k{float(sp[2])}" if sp[0] == "ball" else f"box_{sp[1]}x{sp[2]}x{sp[3]}_k{float(sp[4])}")
            if os.path.exists(os.path.join(RUNS, tag + ".json")):
                continue
            # one process per config (frees memory)
            subprocess.run([sys.executable, __file__] + sp, check=False)
            subprocess.run([sys.executable, os.path.join(HERE, "report969.py")], check=False)
    else:
        run_one(sys.argv[1:])
