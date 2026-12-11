"""Run 951 item 4: one packet over one orbit (existing numpy engine), compared with the walk's own rays.
Extended source (run 949 style) with M = 10, ball radius 12; U from direct sums near the ball, point-source lattice G
(plane table, far field beyond) outside r > Rs + 24 (checked).  python orbit951.py probe | run"""
import os, sys, json, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "run949"))
from walk949 import Walk                                   # noqa: E402
from extfield949 import U_ext, ball                         # noqa: E402
from green949 import U_grid, load_plane                     # noqa: E402
from probe949 import batches, edge_frac, rng_for, NB        # noqa: E402
from rays949 import ensemble                                # noqa: E402

RES = os.path.join(HERE, "results")
P = dict(M=10.0, Rs=12, ra=200, f=0.9, m=1.0, w=50, eps=0.1)


def field(lo, shape, M, Rs):
    coords = [np.arange(lo[i], lo[i] + shape[i]) for i in range(2)]
    U = U_grid(np.pi * M, coords, load_plane())            # point source, same M
    X, Y = np.meshgrid(*coords, indexing="ij")
    near = np.hypot(X, Y) <= Rs + 24
    ix = np.where(near.any(1))[0]; iy = np.where(near.any(0))[0]
    sub = [coords[0][ix[0]:ix[-1] + 1], coords[1][iy[0]:iy[-1] + 1]]
    Un, _ = U_ext(M, Rs, sub)
    U[ix[0]:ix[-1] + 1, iy[0]:iy[-1] + 1] = Un
    return U


def setup(p=P):
    half = int(p["ra"] + 6 * p["w"])
    lo = (-half, -half); shape = (2 * half, 2 * half)
    return lo, shape


def probe():
    t0 = time.time()
    p = P
    lo, shape = setup()
    U = field(lo, shape, p["M"], p["Rs"])
    t1 = time.time()
    # check the point-source join at r = Rs + 24 against the direct ball sum
    c = [np.array([p["Rs"] + 24, p["Rs"] + 30, 80]), np.array([0])]
    Ud, _ = U_ext(p["M"], p["Rs"], c)
    Up = U_grid(np.pi * p["M"], c, load_plane())
    print(f"field {shape} in {t1 - t0:.1f}s; U max {U.max():.3f}; ball vs point at r=36,42,80: "
          f"{(Ud / Up - 1).ravel()}", flush=True)
    v = p["f"] * np.sqrt(p["M"] / p["ra"]); k0 = p["m"] * v
    wk = Walk(lo, shape, 0.0, mode="full", m=p["m"], eps=p["eps"], Ufield=U)
    wk.packet((float(p["ra"]), 0.0), p["w"], (0.0, k0))
    wk.step(3)
    t2 = time.time(); wk.step(20); dt = (time.time() - t2) / 20
    asm = p["ra"] / (2 - p["f"] ** 2); Per = 2 * np.pi * np.sqrt(asm ** 3 / p["M"])
    nst = 1.2 * Per / p["eps"]
    print(f"k0={k0:.3f} dv/v={1 / (2 * p['w'] * k0):.3f}; {dt * 1e3:.0f} ms/step on {np.prod(shape)} cells; period {Per:.0f}, "
          f"1.2 orbits = {nst:.0f} steps -> {nst * dt / 60:.0f} min (one mode, at current load)", flush=True)


def run(K=200_000, reads=120):
    p = P
    lo, shape = setup()
    U = field(lo, shape, p["M"], p["Rs"])
    v = p["f"] * np.sqrt(p["M"] / p["ra"]); k0 = np.array([0.0, p["m"] * v]); c = np.array([float(p["ra"]), 0.0])
    asm = p["ra"] / (2 - p["f"] ** 2); Per = 2 * np.pi * np.sqrt(asm ** 3 / p["M"])
    nsteps = np.unique(np.round(np.linspace(0, 1.2 * Per, reads + 1) / p["eps"]).astype(int))
    t = nsteps * p["eps"]
    u = rng_for("orbit951").random(K)
    wk = Walk(lo, shape, 0.0, mode="full", m=p["m"], eps=p["eps"], Ufield=U)
    wk.packet(tuple(c), p["w"], tuple(k0))
    wk.psi = wk.psi.astype(np.complex64)                   # single precision (norm drift 3e-8 per 20 steps, checked)
    wk.cs = [(cc.astype(np.float32), ss.astype(np.float32)) for cc, ss in wk.cs]
    wk.mph = wk.mph.astype(np.complex64)
    xb, yb, rb, edge = [], [], [], 0.0
    t0 = time.time()
    for j, ns in enumerate(nsteps):
        wk.step(ns - wk.nstep)
        mk = wk.marks(K, u).astype(float)
        edge = max(edge, edge_frac(mk.astype(int), lo, shape))
        xb.append(batches(mk[:, 0])); yb.append(batches(mk[:, 1])); rb.append(batches(np.hypot(mk[:, 0], mk[:, 1])))
        if j % 10 == 0:
            print(time.strftime("%H:%M:%S"), f"read {j}/{len(nsteps)} t={t[j]:.0f} {time.time() - t0:.0f}s "
                  f"centroid ({np.mean(xb[-1]):.1f},{np.mean(yb[-1]):.1f}) <r>={np.mean(rb[-1]):.1f} edge {edge:.1e}", flush=True)
    xb, yb, rb = (np.array(a).T for a in (xb, yb, rb))
    out = dict(params=p, t=t.tolist(), x=xb.mean(0).tolist(), y=yb.mean(0).tolist(), r=rb.mean(0).tolist(),
               x_se=(xb.std(0, ddof=1) / np.sqrt(NB)).tolist(), r_se=(rb.std(0, ddof=1) / np.sqrt(NB)).tolist(),
               edge=edge, seconds=time.time() - t0)
    for disp in ("lat", "gr"):
        xy = ensemble(0.0, lo, shape, None, "full", p["m"], c, p["w"], k0, t, None, disp, 4000, Ufield=U, full_xy=True)
        out[f"rays_{disp}"] = dict(x=xy[:, 0].tolist(), y=xy[:, 1].tolist())
    one = ensemble(0.0, lo, shape, None, "full", p["m"], c, 1e-9, k0, t, None, "lat", 1, Ufield=U, full_xy=True)
    out["ray_central"] = dict(x=one[:, 0].tolist(), y=one[:, 1].tolist())
    json.dump(out, open(os.path.join(RES, "orbit951.json"), "w"))
    X, Y = np.array(out["x"]), np.array(out["y"])
    for k in ("rays_lat", "rays_gr", "ray_central"):
        Xr, Yr = np.array(out[k]["x"]), np.array(out[k]["y"])
        d = np.hypot(X - Xr, Y - Yr)
        print(f"  walk centroid vs {k}: max |d| {d.max():.2f}, at end {d[-1]:.2f} cells", flush=True)


if __name__ == "__main__":
    {"probe": probe, "run": run}[sys.argv[1]]()
