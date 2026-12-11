"""Run 1006: clumps with matter on every site of the always-move lattice (see lab_notes.md).

python balls1006.py check | ball R k | box L k | sweep FILE
Even site i sits at 2 i, odd site j at 2 j + 1 (index arrays share one shape). Lengths are in sites.
"""
import os, sys, json, time, resource
import numpy as np
import scipy.fft as sfft

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "run969"))
from green969 import kernel_value  # noqa: E402

RUNS = os.path.join(HERE, "results")
WORKERS = 8
MARGIN = 4
DIRS = [(1, 0, 0), (1, 1, 0), (1, 1, 1), (2, 1, 0), (2, 2, 1), (3, 2, 1)]
CORNERS = [(a, b, c) for a in (0, 1) for b in (0, 1) for c in (0, 1)]
G0 = 1.3932039296856


def log(s):
    print(s, flush=True)


def load_table(T0=128):
    """Run 969's exact table of Gz. It is not in the repository (raw arrays are left out); regenerate it with
    `python ../run969/green969.py 128 800000` if it is missing."""
    for d in (os.path.join(HERE, "..", "run969", "results"), os.path.expanduser("a private sandbox)):
        p = os.path.join(d, f"Gz969_T{T0}.npy")
        if os.path.exists(p):
            return np.load(p), np.load(os.path.join(d, f"c5_969_T{T0}.npy"))
    raise SystemExit("Gz table not found; see load_table")


def down(f):
    """mean of f(y + c), c in {0,1}^3: from even sites to the odd site at index y."""
    for ax in range(3):
        f = 0.5 * (f + np.roll(f, -1, axis=ax))
    return f


def up(g):
    """mean of g(x - c), c in {0,1}^3: from odd sites to the even site at index x."""
    for ax in range(3):
        g = 0.5 * (g + np.roll(g, 1, axis=ax))
    return g


class Body2:
    def __init__(self, maskE, maskO, k):
        assert maskE.shape == maskO.shape
        self.mE, self.mO, self.k = maskE, maskO, k
        self.eps = (1 - k) / k
        self.shape = maskE.shape
        self.iE, self.iO = np.nonzero(maskE), np.nonzero(maskO)
        self.nE, self.nO = len(self.iE[0]), len(self.iO[0])
        self.n = self.nE + self.nO
        G, c5 = load_table()
        self.G, self.c5 = G, c5
        t0 = time.time()
        N = self.shape
        self.P = tuple(sfft.next_fast_len(2 * Ni - 1, real=True) for Ni in N)
        K = np.zeros(self.P)
        dy, dz = np.meshgrid(np.arange(N[1]), np.arange(N[2]), indexing="ij")
        Koct = np.empty(N)
        for i in range(N[0]):
            Koct[i] = kernel_value(np.full_like(dy, i), dy, dz, G, c5)
        for sx in (1, -1):
            for sy in (1, -1):
                for sz in (1, -1):
                    K[np.ix_((sx * np.arange(N[0])) % self.P[0], (sy * np.arange(N[1])) % self.P[1],
                             (sz * np.arange(N[2])) % self.P[2])] = Koct
        del Koct
        self.Kf = sfft.rfftn(K, workers=WORKERS)
        del K
        self.t_kernel = time.time() - t0
        log(f"  kernel P={self.P} in {self.t_kernel:.1f}s; {self.nE} even + {self.nO} odd matter sites")

    def conv(self, grid):
        f = sfft.rfftn(grid, s=self.P, workers=WORKERS)
        f *= self.Kf
        out = sfft.irfftn(f, s=self.P, workers=WORKERS)
        return out[: self.shape[0], : self.shape[1], : self.shape[2]]

    def grids(self, x):
        gE = np.zeros(self.shape); gO = np.zeros(self.shape)
        gE[self.iE] = x[: self.nE]; gO[self.iO] = x[self.nE:]
        return gE, gO

    def U_grids(self, x):
        gE, gO = self.grids(x)
        VE, VO = self.conv(gE), self.conv(gO)
        return VE + up(VO), down(VE) + VO

    def pick(self, aE, aO):
        return np.concatenate([aE[self.iE], aO[self.iO]])

    def A(self, x):
        UE, UO = self.U_grids(x)
        return self.eps * x + self.pick(UE, UO)

    def B(self, x):
        gE, gO = self.grids(x)
        return x - self.pick(up(gO), down(gE))

    def precond(self, r, deg=4):
        y = self.B(r)
        if self.eps < 0.05:
            return y
        a, b = 1.0, 1.0 + 2 * self.eps          # B has its spectrum in [0, 2]
        theta, delta = (a + b) / 2, (b - a) / 2
        sigma = theta / delta
        rho = 1 / sigma
        z = y / theta
        res = y - (z + self.eps * self.B(z))
        d = res / theta
        for _ in range(deg):
            rho_new = 1 / (2 * sigma - rho)
            d = rho_new * rho * d + 2 * rho_new / delta * res
            z = z + d
            res = y - (z + self.eps * self.B(z))
            rho = rho_new
        return z

    def solve(self, tol=1e-13, maxit=3000):
        b = np.full(self.n, 2.0)
        x = np.zeros(self.n)
        r = b.copy()
        z = self.precond(r)
        p = z.copy()
        rz = r @ z
        bn = np.linalg.norm(b)
        t0 = time.time()
        for it in range(1, maxit + 1):
            Ap = self.A(p)
            alpha = rz / (p @ Ap)
            x += alpha * p
            r -= alpha * Ap
            rn = np.linalg.norm(r) / bn
            if it == 3:
                log(f"  CG: 3 its in {time.time() - t0:.1f}s, res {rn:.1e}")
            if rn < tol:
                break
            z = self.precond(r)
            rz_new = r @ z
            p = z + (rz_new / rz) * p
            rz = rz_new
        self.t_cg, self.iters, self.Q = time.time() - t0, it, x
        self.UE, self.UO = self.U_grids(x)
        Um = self.pick(self.UE, self.UO)
        self.true_res = float(np.linalg.norm(b - (self.eps * x + Um)) / bn)
        self.ident_err = float(np.abs(Um - (2 - self.eps * x)).max())
        log(f"  CG: {it} its, {self.t_cg:.1f}s, true res {self.true_res:.1e}, max|U - (2 - eps Q)| = {self.ident_err:.1e}")
        return x

    def interior(self):
        return (self.mE & (up(self.mO.astype(float)) > 1 - 1e-12), self.mO & (down(self.mE.astype(float)) > 1 - 1e-12))

    def refine_core(self, rtol=1e-13, maxit=40000):
        """w = 2 - U on matter with relative accuracy: boundary layer from CG, interior by Jacobi from below."""
        inE, inO = self.interior()
        c = 1 / self.eps
        fullE = np.zeros(self.shape); fullO = np.zeros(self.shape)
        fullE[self.iE] = self.eps * self.Q[: self.nE]; fullO[self.iO] = self.eps * self.Q[self.nE:]
        wE = np.where(self.mE & ~inE, fullE, 0.0); wO = np.where(self.mO & ~inO, fullO, 0.0)
        t0 = time.time()
        for it in range(1, maxit + 1):
            nE = np.where(inE, up(wO) / (1 + c), wE)
            nO = np.where(inO, down(nE) / (1 + c), wO)
            with np.errstate(invalid="ignore", divide="ignore"):
                ch = max(np.abs(np.where(inE & (nE > 1e-290), (nE - wE) / nE, 0.0)).max(),
                         np.abs(np.where(inO & (nO > 1e-290), (nO - wO) / nO, 0.0)).max())
            wE, wO = nE, nO
            if it > 5 and ch < rtol:
                break
        self.t_core, self.core_iters, self.wE, self.wO = time.time() - t0, it, wE, wO
        ok = inE & (fullE > 1e-6)
        self.core_vs_cg = float(np.abs(wE[ok] / fullE[ok] - 1).max()) if ok.any() else float("nan")
        log(f"  core: {it} sweeps, {self.t_core:.1f}s, against CG where w > 1e-6: {self.core_vs_cg:.1e}")

    def positions(self, ctr):
        """site coordinates of the matter sites, even then odd, relative to the centre index ctr."""
        pe = 2 * (np.stack(self.iE, 1) - ctr)
        po = 2 * (np.stack(self.iO, 1) - ctr) + 1
        return np.concatenate([pe, po])


def U_points(pts, b, ctr, keep_rel=1e-13, chunk=2.0e7):
    """U at even points pts (site coordinates relative to the centre), by direct sum."""
    Q = b.Q
    keep = Q > keep_rel * Q.max()
    kE, kO = keep[: b.nE], keep[b.nE:]
    cE = (np.stack(b.iE, 1) - ctr)[kE]; qE = Q[: b.nE][kE]
    cO = (np.stack(b.iO, 1) - ctr)[kO]; qO = Q[b.nE:][kO]
    h = pts // 2
    assert (2 * h == pts).all()
    out = np.zeros(len(pts))
    for cells, q, corners in ((cE, qE, [(0, 0, 0)]), (cO, qO, CORNERS)):
        if len(cells) == 0:
            continue
        per = max(1, int(chunk // len(cells)))
        for i in range(0, len(pts), per):
            d = h[i:i + per, None, :] - cells[None, :, :]
            acc = np.zeros(d.shape[:2])
            for c in corners:
                acc += kernel_value(d[..., 0] - c[0], d[..., 1] - c[1], d[..., 2] - c[2], b.G, b.c5)
            out[i:i + per] += (acc / len(corners)) @ q
    return out


def kappa_of(U, dU):
    return -16 * dU / (2 + U) ** 4


def masks_ball(R):
    H = R // 2 + MARGIN
    a = np.arange(-H, H + 1)
    x, y, z = np.meshgrid(a, a, a, indexing="ij")
    mE = (4 * (x * x + y * y + z * z)) <= R * R
    mO = ((2 * x + 1) ** 2 + (2 * y + 1) ** 2 + (2 * z + 1) ** 2) <= R * R
    return mE, mO, np.array([H, H, H])


def masks_box(L):
    """sites with all three coordinates in [0, L]."""
    n = L // 2 + 1 + 2 * MARGIN
    a = np.arange(n) - MARGIN
    x, y, z = np.meshgrid(a, a, a, indexing="ij")
    inE = lambda v: (2 * v >= 0) & (2 * v <= L)
    inO = lambda v: (2 * v + 1 >= 0) & (2 * v + 1 <= L)
    return inE(x) & inE(y) & inE(z), inO(x) & inO(y) & inO(z), np.array([MARGIN, MARGIN, MARGIN])


def measure(tag, kind, mE, mO, ctr, k, geom):
    t0 = time.time()
    b = Body2(mE, mO, k)
    b.solve()
    b.refine_core()
    M = 2 * b.Q.sum() / np.pi
    out = dict(tag=tag, kind=kind, k=k, geom=geom, n=int(b.n), M=float(M), cg_iters=b.iters, cg_res=b.true_res,
               ident_err=b.ident_err, core_vs_cg=b.core_vs_cg)
    wS = np.minimum(np.where(mE, b.wE, np.inf), np.where(mO, b.wO, np.inf))
    out["gap"] = float(wS.min())
    out["gap_centre"] = float(b.wE[tuple(ctr)]) if kind == "ball" else None
    out["U_max_vac"] = float(max(b.UE[~mE].max(), b.UO[~mO].max()))
    # layers: peel sites that have a neighbour outside
    curE, curO = mE.copy(), mO.copy()
    QgE = np.zeros(mE.shape); QgO = np.zeros(mO.shape)
    QgE[b.iE] = b.Q[: b.nE]; QgO[b.iO] = b.Q[b.nE:]
    layer_n, layer_Q = [], []
    while (curE.any() or curO.any()) and len(layer_n) < 60:
        inE = curE & (up(curO.astype(float)) > 1 - 1e-12)
        inO = curO & (down(curE.astype(float)) > 1 - 1e-12)
        sE, sO = curE & ~inE, curO & ~inO
        layer_n.append(int(sE.sum() + sO.sum()))
        layer_Q.append(float(QgE[sE].sum() + QgO[sO].sum()))
        curE, curO = inE, inO
    out["layer_n"], out["layer_Q"] = layer_n, layer_Q
    out["n_skin"] = layer_n[0]
    out["skin_share"] = layer_Q[0] / float(b.Q.sum())
    if kind == "ball":
        R = geom["R"]
        rs = R + 0.5
        rays = []
        for dvec in DIRS:
            dv = np.array(dvec)
            L = 2 * np.linalg.norm(dv)                 # points at 2 n dvec
            nmin = int(np.floor(R / L)) + 1
            ns = np.unique(np.concatenate([np.arange(nmin, nmin + 6),
                                           np.round(np.geomspace(nmin, 12 * rs / L, 18)).astype(int)]))
            pts = 2 * ns[:, None] * dv[None, :]
            rays.append(dict(d=dvec, r=list((ns * L).astype(float)), U=list(U_points(pts, b, ctr))))
        out["rays"] = rays
        rows, ys = [], []
        for ray in rays:
            dv = np.array(ray["d"], float)
            s4 = (dv ** 4).sum() / (dv ** 2).sum() ** 2
            for r, U in zip(ray["r"], ray["U"]):
                if r >= 2 * rs:
                    rows.append([1 / r, (3 - 5 * s4) / r ** 3, 1 / r ** 5, s4 / r ** 5]); ys.append(U)
        rows, ys = np.array(rows), np.array(ys)
        cf, *_ = np.linalg.lstsq(rows / ys[:, None], np.ones(len(ys)), rcond=None)
        out["fit"] = dict(c=[float(v) for v in cf], Mf_over_M=float(cf[0] / M), A_over_M=float(cf[1] / M),
                          max_rel_resid=float(np.abs(rows @ cf / ys - 1).max()))
        Uf = lambda r, s4: cf[0] / r + cf[1] * (3 - 5 * s4) / r ** 3 + (cf[2] + cf[3] * s4) / r ** 5
        dUf = lambda r, s4: -cf[0] / r ** 2 - 3 * cf[1] * (3 - 5 * s4) / r ** 4 - 5 * (cf[2] + cf[3] * s4) / r ** 6
        out["kappaM"] = {name: float(kappa_of(Uf(rs, s4), dUf(rs, s4)) * M)
                         for name, s4 in (("axis", 1.0), ("face", 0.5), ("body", 1 / 3), ("avg", 0.6))}
        out["dev"] = [dict(d=ray["d"], r_over_rs=list(np.array(ray["r"]) / rs),
                           rel=list(np.array(ray["U"]) / (M / np.array(ray["r"])) - 1)) for ray in rays]
    out["t_total"] = time.time() - t0
    out["maxrss_GB"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e9
    os.makedirs(RUNS, exist_ok=True)
    json.dump(out, open(os.path.join(RUNS, tag + ".json"), "w"))
    extra = (f"M/(2(R+.5))={M / (2 * (geom['R'] + .5)):.5f} M/2-R={M / 2 - geom['R']:.4f} kM={out['kappaM']['avg']:.6f} "
             if kind == "ball" else f"M/L={M / geom['L']:.5f} M/(L+1)={M / (geom['L'] + 1):.5f} ")
    log(f"[{tag}] n={b.n} M={M:.4f} gap={out['gap']:.3e} skin={out['skin_share']:.4f} " + extra +
        f"t={out['t_total']:.0f}s rss={out['maxrss_GB']:.1f}GB")
    return out


def check():
    # one site and two adjacent sites against the proven values
    n = 2 * MARGIN + 1
    mE = np.zeros((n, n, n), bool); mO = np.zeros((n, n, n), bool)
    mE[MARGIN, MARGIN, MARGIN] = True
    b = Body2(mE, mO, 0.5); b.solve()
    print("one site k=0.5: Q =", b.Q, " proven", 2 / (1 + G0))
    mO[MARGIN, MARGIN, MARGIN] = True                       # the site (1,1,1)
    b = Body2(mE, mO, 0.5); b.solve()
    print("adjacent pair k=0.5: Q =", b.Q, " proven", 1 / G0)
    # a small ball against a dense solve
    for k in (0.5, 0.99):
        mE, mO, ctr = masks_ball(7)
        b = Body2(mE, mO, k); b.solve(); b.refine_core()
        pos = b.positions(ctr)
        d = pos[:, None, :] - pos[None, :, :]
        even = (d[..., 0] % 2 == 0)
        Gm = np.empty(d.shape[:2])
        h = d // 2                                           # floor: for odd d this is (d - 1)/2
        Gm[even] = kernel_value(h[..., 0][even], h[..., 1][even], h[..., 2][even], b.G, b.c5)
        odd = ~even
        acc = np.zeros(odd.sum())
        for c in CORNERS:                                    # (d + e)/2 with e = +-1: h + 1 - c
            acc += kernel_value(h[..., 0][odd] + 1 - c[0], h[..., 1][odd] + 1 - c[1], h[..., 2][odd] + 1 - c[2], b.G, b.c5)
        Gm[odd] = acc / 8
        Qd = np.linalg.solve(b.eps * np.eye(len(pos)) + Gm, np.full(len(pos), 2.0))
        wd = b.eps * Qd
        wc = np.concatenate([b.wE[b.iE], b.wO[b.iO]])
        print(f"ball R=7 k={k}: n={len(pos)}  max|Q - Q_dense| = {np.abs(b.Q - Qd).max():.1e}  "
              f"gap dense {wd.min():.6e} core {wc.min():.6e}")


if __name__ == "__main__":
    import subprocess
    cmd = sys.argv[1]
    if cmd == "check":
        check()
    elif cmd == "ball":
        R, k = int(sys.argv[2]), float(sys.argv[3])
        mE, mO, ctr = masks_ball(R)
        measure(f"ball_R{R}_k{k}", "ball", mE, mO, ctr, k, dict(R=R))
    elif cmd == "box":
        L, k = int(sys.argv[2]), float(sys.argv[3])
        mE, mO, ctr = masks_box(L)
        measure(f"box_L{L}_k{k}", "box", mE, mO, ctr, k, dict(L=L))
    elif cmd == "sweep":
        for line in open(sys.argv[2]):
            sp = line.split()
            if not sp or sp[0].startswith("#"):
                continue
            tag = f"ball_R{sp[1]}_k{float(sp[2])}" if sp[0] == "ball" else f"box_L{sp[1]}_k{float(sp[2])}"
            if not os.path.exists(os.path.join(RUNS, tag + ".json")):
                subprocess.run([sys.executable, __file__] + sp, check=False)
