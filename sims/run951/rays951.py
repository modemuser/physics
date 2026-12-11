"""Run 951 item 3: single ray orbits of the walk's classical Hamiltonian H = sqrt(F^2 S + m^2 N^2),
S = sum sin^2 k_i ('lat', the walk's dispersion) or sum k_i^2 ('gr', continuum = GR geodesics in isotropic coords).
Field: run 949's point source on the lazy lattice (plane table, Q = 1.2, M = Q/pi), smooth bicubic spline of the
lattice U.  python rays951.py probe | full"""
import os, sys, json, time
import numpy as np
from scipy.interpolate import RectBivariateSpline
from scipy.integrate import solve_ivp
from scipy.optimize import brentq

HERE = os.path.dirname(os.path.abspath(__file__))
RES = os.path.join(HERE, "results")
Q = 1.2
M = Q / np.pi


def field():
    G = np.load(os.path.join(HERE, "..", "run949", "results", "Gplane949.npy"))   # |x|,|y| <= 256
    full = np.concatenate([G[:0:-1], G], 0)
    full = np.concatenate([full[:, :0:-1], full], 1)
    xs = np.arange(-256, 257)
    return RectBivariateSpline(xs, xs, Q * full, kx=3, ky=3)


SPL = None


ANALYTIC = False


def UdU(x, y):
    if ANALYTIC:                       # exact U = M/r (no lattice field): separates GR's own higher orders
        r2 = x * x + y * y; r = np.sqrt(r2)
        return M / r, -M * x / (r2 * r), -M * y / (r2 * r)
    u = SPL.ev(x, y); ux = SPL.ev(x, y, dx=1); uy = SPL.ev(x, y, dy=1)
    return u, ux, uy


def NF(u, mode):
    h = 1 + u / 2
    N = (1 - u / 2) / h
    dN = -1 / h ** 2
    if mode == "full":
        L = h * h; dL = h
        F = N / L; dF = (dN * L - N * dL) / L ** 2
    elif mode == "clock":
        F, dF = N, dN
    else:
        raise ValueError(mode)
    return N, dN, F, dF


def make_rhs(m, mode, disp):
    def rhs(t, z):
        x, y, kx, ky = z
        u, ux, uy = UdU(x, y)
        N, dN, F, dF = NF(u, mode)
        if disp == "lat":
            sx, sy = np.sin(kx), np.sin(ky); cx, cy = np.cos(kx), np.cos(ky)
        else:
            sx, sy, cx, cy = kx, ky, 1.0, 1.0
        S = sx * sx + sy * sy
        H = np.sqrt(F * F * S + m * m * N * N)
        g = (F * S * dF + m * m * N * dN) / H
        return [F * F * sx * cx / H, F * F * sy * cy / H, -g * ux, -g * uy]
    return rhs


def start_k(m, mode, disp, x0, v0):
    """ky such that the initial velocity at (x0, 0) is v0 (tangential)."""
    u, _, _ = UdU(x0, 0.0)
    N, dN, F, dF = NF(u, mode)
    def vy(ky):
        s = np.sin(ky) if disp == "lat" else ky
        c = np.cos(ky) if disp == "lat" else 1.0
        return F * F * s * c / np.sqrt(F * F * s * s + m * m * N * N) - v0
    top = np.pi / 4 if disp == "lat" else 50.0 * m
    if vy(top) < 0:
        return np.nan          # lattice cannot reach v0 (group speed capped)
    return brentq(vy, 0.0, top, xtol=1e-15)


def orbit(ra, m, mode="full", disp="lat", f=0.9, norb=5, phi0=0.0, rtol=1e-11):
    v0 = f * np.sqrt(M / ra)
    ky = start_k(m, mode, disp, ra, v0)
    if not np.isfinite(ky):
        return dict(ra=ra, m=m, mode=mode, disp=disp, ok=False)
    c, s = np.cos(phi0), np.sin(phi0)
    z0 = [ra * c, ra * s, -ky * s, ky * c]
    if disp == "lat" and phi0 != 0.0:
        # rotate the initial momentum by solving for the velocity direction is not exact on the lattice;
        # use the same |k| rotated (lattice anisotropy is part of what this checks)
        pass
    asm0 = ra / (2 - f * f)
    P0 = 2 * np.pi * np.sqrt(asm0 ** 3 / M)
    peri = lambda t, z: z[0] * make_rhs(m, mode, disp)(t, z)[0] + z[1] * make_rhs(m, mode, disp)(t, z)[1]
    rhs = make_rhs(m, mode, disp)
    def ev_peri(t, z):
        d = rhs(t, z); return z[0] * d[0] + z[1] * d[1]
    ev_peri.direction = 1
    def ev_apo(t, z):
        d = rhs(t, z); return z[0] * d[0] + z[1] * d[1]
    ev_apo.direction = -1
    t0 = time.time()
    sol = solve_ivp(rhs, (0, (norb + 0.3) * P0), z0, method="DOP853", rtol=rtol, atol=rtol * ra,
                    events=(ev_peri, ev_apo))
    tp, zp = sol.t_events[0], sol.y_events[0]
    ta, za = sol.t_events[1], sol.y_events[1]
    phip = np.unwrap(np.arctan2(zp[:, 1], zp[:, 0]))
    rp = np.hypot(zp[:, 0], zp[:, 1]); rap = np.hypot(za[:, 0], za[:, 1])
    out = dict(ra=ra, m=m, mode=mode, disp=disp, f=f, phi0=phi0, ok=len(tp) >= 2, k0=float(ky), v0=float(v0),
               nfev=int(sol.nfev), seconds=time.time() - t0)
    if len(tp) >= 2:
        P = float(np.mean(np.diff(tp)))
        dphi = float(np.mean(np.diff(phip)))          # unwrap already removed the 2 pi
        r_p = float(rp.mean()); r_a = float(np.r_[rap, ra].mean())
        asm = 0.5 * (r_p + r_a); e = (r_a - r_p) / (r_a + r_p)
        pred = 6 * np.pi * M / (asm * (1 - e * e))
        out.update(P=P, dphi=dphi, dphi_spread=float(np.std(np.diff(phip))), rp=r_p, r_a=r_a, asm=asm, e=e,
                   pred=pred, ratio=dphi / pred, K=P * P * M / (4 * np.pi ** 2 * asm ** 3), Ma=M / asm)
        Paz = P * 2 * np.pi / (2 * np.pi + dphi)            # azimuthal period (periapsis advance removed)
        out.update(Paz=Paz, Kaz=Paz * Paz * M / (4 * np.pi ** 2 * asm ** 3))
    return out


def line(o):
    if not o.get("ok"):
        return f"  ra={o['ra']} m={o['m']} {o['mode']}/{o['disp']}: no bound orbit / unreachable"
    return (f"  ra={o['ra']:4d} m={o['m']:<5} {o['mode']:5s}/{o['disp']}: k0={o['k0']:.3f} dphi={o['dphi']:.6f} "
            f"pred 6piM/a(1-e^2)={o['pred']:.6f} ratio={o['ratio']:.4f} (spread {o['dphi_spread']:.1e}); "
            f"K={o['K']:.5f}, K_az={o['Kaz']:.5f}, (K_az-1)a/M={(o['Kaz'] - 1) / o['Ma']:.2f}; M/a={o['Ma']:.4f}; e={o['e']:.3f}; "
            f"{o['seconds']:.1f}s")


def main(which):
    global SPL
    SPL = field()
    out = []
    if which == "analytic":
        global ANALYTIC
        ANALYTIC = True
        grid = [(ra, 1.0, "full", "gr") for ra in (16, 32, 64, 128, 192)]
    elif which == "probe":
        grid = [(32, 1.0, "full", "gr"), (32, 1.0, "full", "lat"), (128, 1.0, "full", "lat")]
    else:
        RA = (16, 24, 32, 48, 64, 96, 128, 192)
        grid = [(ra, 1.0, "full", "gr") for ra in RA]
        grid += [(ra, m, "full", "lat") for m in (0.25, 1.0, 4.0) for ra in RA]
        grid += [(ra, m, "full", "lat") for m in (0.5, 2.0) for ra in (32, 64, 128)]      # m^2 scaling (added after the probe)
        grid += [(ra, 1.0, "clock", "gr") for ra in RA]
        grid += [(ra, 1.0, "clock", "lat") for ra in RA]
    for ra, m, mode, disp in grid:
        o = orbit(ra, m, mode, disp)
        out.append(o); print(line(o), flush=True)
    if which == "full":
        for phi0 in (np.pi / 8, np.pi / 4):        # orientation check (lattice anisotropy)
            for m, disp in ((1.0, "gr"), (1.0, "lat")):
                o = orbit(48, m, "full", disp, phi0=phi0)
                out.append(o); print(line(o) + f"  [phi0={phi0:.3f}]", flush=True)
    json.dump(out, open(os.path.join(RES, f"rays_{which}.json"), "w"))


if __name__ == "__main__":
    main(sys.argv[1])
