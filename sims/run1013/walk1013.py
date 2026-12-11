"""Run 1013: the whole-step walk of Dirac3.lean on the lattice in three dimensions (see lab_notes.md).
usage: walk1013.py free | fall | bend"""
import json, math, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
N = 128
CT = np.complex64
R2 = np.float32(1 / math.sqrt(2))
SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]], complex); SZ = np.array([[1, 0], [0, -1]], complex)
AX = (1, 2, 3)                      # array axes of x, y, z in a spinor field of shape (2, N, N, N)


def shift(psi, axis, sign):
    """spin-dependent move along `axis` (0, 1, 2 = x, y, z): spin up moves by +sign, spin down by -sign"""
    if axis == 2:
        a, b = psi[0], psi[1]
    elif axis == 0:
        a, b = (psi[0] + psi[1]) * R2, (psi[0] - psi[1]) * R2
    else:
        a, b = (psi[0] - 1j * psi[1]) * R2, (psi[0] + 1j * psi[1]) * R2
    a = np.roll(a, sign, axis=axis); b = np.roll(b, -sign, axis=axis)
    out = np.empty_like(psi)
    if axis == 2:
        out[0], out[1] = a, b
    elif axis == 0:
        out[0], out[1] = (a + b) * R2, (a - b) * R2
    else:
        out[0], out[1] = (a + b) * R2, 1j * (a - b) * R2
    return out


def step(P, M, ang):
    """one step: the move, then the flip by the angle field `ang`"""
    P = shift(shift(shift(P, 2, 1), 1, 1), 0, 1)             # W = S_x S_y S_z
    M = shift(shift(shift(M, 0, -1), 1, -1), 2, -1)          # its inverse
    c, s = np.cos(ang).astype(np.float32), np.sin(ang).astype(np.float32)
    return c * P - s * M, s * P + c * M


def Wsym(p):
    def e(sig, q): return math.cos(q) * np.eye(2) - 1j * math.sin(q) * sig
    return e(SX, p[0]) @ e(SY, p[1]) @ e(SZ, p[2])


def step_sym(p, a):
    W = Wsym(p); Z = np.zeros((2, 2))
    D = np.block([[W, Z], [Z, W.conj().T]])
    Rm = np.block([[math.cos(a) * np.eye(2), -math.sin(a) * np.eye(2)], [math.sin(a) * np.eye(2), math.cos(a) * np.eye(2)]])
    return Rm @ D


def E_law(p, mu, th):
    r = float(np.trace(Wsym(p)).real / 2)
    return math.asin(math.sqrt(math.sin(mu) ** 2 * r * r + math.cos(th) ** 2 * (1 - r * r)))


def group_velocity(p, mu, th, h=1e-5):
    p = np.array(p, float); v = []
    for i in range(3):
        d = np.zeros(3); d[i] = h
        v.append((E_law(p + d, mu, th) - E_law(p - d, mu, th)) / (2 * h))
    return np.array(v)


def spinor(p, mu, th):
    """an eigenvector of two steps (first angle mu + th, then mu - th) with phase exp(-i E2), E2 > 0"""
    V = step_sym(p, mu - th) @ step_sym(p, mu + th)
    w, v = np.linalg.eig(V)
    k = int(np.argmin(np.angle(w)))
    u = v[:, k]
    return u / np.linalg.norm(u), -float(np.angle(w[k])) / 2


GX, GY, GZ = np.meshgrid(np.arange(N), np.arange(N), np.arange(N), indexing="ij")


def packet(p0, centre, width, u):
    g = np.exp(-(((GX - centre[0]) ** 2 + (GY - centre[1]) ** 2 + (GZ - centre[2]) ** 2) / (4 * width ** 2))
               + 1j * (p0[0] * GX + p0[1] * GY + p0[2] * GZ))
    P = np.stack([u[0] * g, u[1] * g]).astype(CT); M = np.stack([u[2] * g, u[3] * g]).astype(CT)
    n = math.sqrt(float((abs(P) ** 2).sum() + (abs(M) ** 2).sum()))
    return P / n, M / n


def density(P, M):
    return (abs(P) ** 2).sum(axis=0) + (abs(M) ** 2).sum(axis=0)


def centre_of(P, M, near):
    """mean position, measured from `near` on the periodic grid"""
    rho = density(P, M); out = []
    for G, c in ((GX, near[0]), (GY, near[1]), (GZ, near[2])):
        d = (G - c + N / 2) % N - N / 2
        out.append(c + float((d * rho).sum()))
    return np.array(out)


def mean_momentum(P, M):
    k = 2 * np.pi * np.fft.fftfreq(N)
    tot = np.zeros(3); w = 0.0
    for F in (P[0], P[1], M[0], M[1]):
        a = np.abs(np.fft.fftn(F)) ** 2
        w += float(a.sum())
        tot += np.array([float((a.sum(axis=(1, 2)) * k).sum()), float((a.sum(axis=(0, 2)) * k).sum()), float((a.sum(axis=(0, 1)) * k).sum())])
    return tot / w


def project(P, M, mu, th):
    """keep the part of the state whose phase in two steps is exp(-i E2): V has only the two phases exp(-+ i E2),
    so the projector is (V - exp(i E2)) / (exp(-i E2) - exp(i E2)), applied momentum by momentum"""
    P2, M2 = step(*step(P, M, mu + th), mu - th)
    k = 2 * np.pi * np.fft.fftfreq(N)
    KX, KY, KZ = np.meshgrid(k, k, k, indexing="ij")
    r = np.cos(KX) * np.cos(KY) * np.cos(KZ) - np.sin(KX) * np.sin(KY) * np.sin(KZ)
    E2 = 2 * np.arcsin(np.sqrt(np.clip(math.sin(mu) ** 2 * r * r + math.cos(th) ** 2 * (1 - r * r), 0, 1)))
    den = -2j * np.sin(E2)
    ok = np.abs(den) > 1e-6
    fac = np.where(ok, 1 / np.where(ok, den, 1), 0)
    ph = np.exp(1j * E2)
    out = []
    for A, B in ((P, P2), (M, M2)):
        comp = []
        for s in range(2):
            comp.append(np.fft.ifftn((np.fft.fftn(B[s]) - ph * np.fft.fftn(A[s])) * fac))
        out.append(np.stack(comp).astype(CT))
    n = math.sqrt(float((abs(out[0]) ** 2).sum() + (abs(out[1]) ** 2).sum()))
    return out[0] / n, out[1] / n, n


def field_angles(Mass, m, ruler=True):
    c0 = np.array([N / 2, N / 2, N / 2])
    r = np.sqrt((GX - c0[0]) ** 2 + (GY - c0[1]) ** 2 + (GZ - c0[2]) ** 2)
    U = Mass / np.maximum(r, 6.0)
    u = U / 2
    mu = m * (1 - u) / (1 + u)
    th = np.arccos(np.minimum((1 - u) / (1 + u) ** 3, 1.0)) if ruler else np.zeros_like(U)
    return U, mu, th


def rays(x0, p0, sx, sp, Mass, m, steps, n=1500, seed=1, ruler=True):
    """mean position and momentum of n rays of the proven law, H = E(p; mu(x), theta(x)), after `steps` steps"""
    rng = np.random.default_rng(seed)
    dX = sx * rng.standard_normal((n // 2, 3)); dP = sp * rng.standard_normal((n // 2, 3))
    X = np.concatenate([x0 + dX, x0 - dX, x0 + dX, x0 - dX]); Pm = np.concatenate([p0 + dP, p0 - dP, p0 - dP, p0 + dP])   # mirrored pairs
    cen = np.array([N / 2, N / 2, N / 2])
    def H(X, Pm):
        r_ = np.maximum(np.linalg.norm(X - cen, axis=1), 6.0); u = Mass / r_ / 2
        mu = m * (1 - u) / (1 + u)
        ct = np.minimum((1 - u) / (1 + u) ** 3, 1.0) if ruler else np.ones_like(u)
        c = np.cos(Pm); s = np.sin(Pm)
        r = c[:, 0] * c[:, 1] * c[:, 2] - s[:, 0] * s[:, 1] * s[:, 2]
        return np.arcsin(np.sqrt(np.clip(np.sin(mu) ** 2 * r * r + ct ** 2 * (1 - r * r), 0, 1)))
    def grad(f, A, h):
        g = np.zeros_like(A)
        for i in range(3):
            d = np.zeros(3); d[i] = h
            g[:, i] = (f(A + d) - f(A - d)) / (2 * h)
        return g
    def rhs(X, Pm):
        return grad(lambda P_: H(X, P_), Pm, 1e-5), -grad(lambda X_: H(X_, Pm), X, 1e-3)
    dt = 0.25
    for _ in range(int(round(steps / dt))):
        k1x, k1p = rhs(X, Pm)
        k2x, k2p = rhs(X + dt / 2 * k1x, Pm + dt / 2 * k1p)
        k3x, k3p = rhs(X + dt / 2 * k2x, Pm + dt / 2 * k2p)
        k4x, k4p = rhs(X + dt * k3x, Pm + dt * k3p)
        X = X + dt / 6 * (k1x + 2 * k2x + 2 * k3x + k4x); Pm = Pm + dt / 6 * (k1p + 2 * k2p + 2 * k3p + k4p)
    return X.mean(axis=0), Pm.mean(axis=0)


what = sys.argv[1]; OUT = {}
if what == "free":
    dirs = {"axis": (1, 0, 0), "face": (1, 1, 0), "body": (1, 1, 1)}
    for name, (mu, th) in (("light", (0.0, 0.3)), ("body", (0.2, 0.3))):
        for dn, d in dirs.items():
            d = np.array(d, float); d /= np.linalg.norm(d)
            p0 = 0.5 * d
            u, E = spinor(p0, mu, th)
            c0 = (N / 2, N / 2, N / 2)
            P, M = packet(p0, c0, 8.0, u)
            P, M, kept = project(P, M, mu, th)
            x0 = centre_of(P, M, c0); x1 = x0
            T = 40
            for t in range(T):
                P, M = step(P, M, mu + (th if t % 2 == 0 else -th))
                if (t + 1) % 4 == 0:
                    x1 = centre_of(P, M, x1)
            v = (x1 - x0) / T; vg = group_velocity(p0, mu, th)
            ang = math.acos(min(1.0, float(v @ vg / (np.linalg.norm(v) * np.linalg.norm(vg)))))
            OUT[f"{name}_{dn}"] = dict(kept=kept, v=v.tolist(), vg=vg.tolist(), speed=float(np.linalg.norm(v)), speed_law=float(np.linalg.norm(vg)), angle=ang, E=E, E_law=E_law(p0, mu, th))
            print(f"{name:5s} {dn:4s}: speed {np.linalg.norm(v):.4f}, law {np.linalg.norm(vg):.4f}, ratio {np.linalg.norm(v) / np.linalg.norm(vg):.4f}, "
                  f"angle between {ang:.4f} rad; phase per step {E:.5f}, law {E_law(p0, mu, th):.5f}; kept by the projection {kept:.4f}", flush=True)
elif what == "fall":
    Mass, m = 1.0, 0.3
    U, mu, th = field_angles(Mass, m)
    c0 = np.array([N / 2 + 30.0, N / 2, N / 2])
    i0 = tuple(int(round(v)) for v in c0)
    u, E = spinor((0.0, 0.0, 0.0), float(mu[i0]), float(th[i0]))
    P, M = packet((0.0, 0.0, 0.0), c0, 7.0, u)
    P, M, kept = project(P, M, float(mu[i0]), float(th[i0]))
    rho = density(P, M)
    forced = m / (1 + U / 2) ** 2
    gU = np.gradient(U)
    pred = np.array([float((rho * forced * g).sum()) for g in gU])
    ts, ps = [], []
    for t in range(61):
        if t % 10 == 0:
            ts.append(t); ps.append(mean_momentum(P, M))
        P, M = step(P, M, mu + (th if t % 2 == 0 else -th))
    ps = np.array(ps)
    rate = np.array([np.polyfit(ts, ps[:, i], 1)[0] for i in range(3)])
    xr, pr = rays(c0, np.zeros(3), 7.0, 1 / 14.0, Mass, m, 60)
    OUT = dict(rate=rate.tolist(), predicted=pred.tolist(), ratio=float(rate[0] / pred[0]), U_at_body=float(U[i0]),
               newton=float(-m * Mass / 30.0 ** 2), p_end=ps[-1].tolist(), p_start=ps[0].tolist(), rays_p=pr.tolist(),
               ratio_to_rays=float((ps[-1][0] - ps[0][0]) / pr[0]))
    print(f"fall: momentum after 60 steps {ps[-1] - ps[0]}; mean of 3000 rays of the law {pr}; ratio {(ps[-1][0] - ps[0][0]) / pr[0]:.4f}", flush=True)
    print(f"fall: gain of momentum per step {rate}, predicted {pred}; ratio along the line to the mass {rate[0] / pred[0]:.4f}; "
          f"-m M/r^2 = {-m * Mass / 900:.3e}; U at the body {U[i0]:.4f}", flush=True)
elif what == "bend":
    Mass, b = (float(sys.argv[2]) if len(sys.argv) > 2 else 1.0), 24.0
    for ruler in (True, False):
        U, mu, th = field_angles(Mass, 0.0, ruler)
        c0 = np.array([N / 2 - 45.0, N / 2 + b, N / 2])
        i0 = tuple(int(round(v)) for v in c0)
        p0 = (0.8, 0.0, 0.0)
        u, E = spinor(p0, 0.0, float(th[i0]))
        P, M = packet(p0, c0, 7.0, u)
        P, M, kept = project(P, M, 0.0, float(th[i0]))
        pa = mean_momentum(P, M); xa = centre_of(P, M, c0); t = 0; x = xa
        while x[0] < N / 2 + 45.0 and t < 140:
            P, M = step(P, M, mu + (th if t % 2 == 0 else -th)); t += 1
            if t % 4 == 0:
                x = centre_of(P, M, x)
        if t % 2 == 1:
            P, M = step(P, M, mu + (th if t % 2 == 0 else -th)); t += 1
        pb = mean_momentum(P, M); xb = centre_of(P, M, x)
        ang = math.atan2(pb[1], pb[0]) - math.atan2(pa[1], pa[0])
        # a ray in the same field, from the start to the same x
        def n_of(pos):
            r = max(np.linalg.norm(pos - N / 2), 6.0); uu = Mass / r / 2
            return (1 + uu) ** 3 / (1 - uu)
        def grad_n(pos, h=1e-3):
            g = np.zeros(3)
            for i in range(3):
                d = np.zeros(3); d[i] = h
                g[i] = (n_of(pos + d) - n_of(pos - d)) / (2 * h)
            return g
        pos = xa.copy(); kv = np.array([1.0, 0.0, 0.0]) * n_of(pos); dl = 0.05
        while pos[0] < xb[0]:
            nn = n_of(pos); pos = pos + dl * kv / nn; kv = kv + dl * grad_n(pos)
        ray = math.atan2(kv[1], kv[0]) if ruler else 0.0
        X0, X1 = xa[0] - N / 2, xb[0] - N / 2
        weak = -2 * Mass / b * (X1 / math.hypot(X1, b) - X0 / math.hypot(X0, b))
        key = "ruler" if ruler else "no_ruler"
        xr, pr = rays(xa, pa, 7.0, 1 / 14.0, Mass, 0.0, t, ruler=ruler)
        print(f"bend ({key}): walk ends at {np.round(xb, 2)} with momentum {np.round(pb, 4)}; mean of 3000 rays of the law: {np.round(xr, 2)}, {np.round(pr, 4)}; "
              f"change of p_y: walk {pb[1] - pa[1]:.4f}, rays {pr[1] - pa[1]:.4f}", flush=True)
        OUT[key] = dict(rays_x=xr.tolist(), rays_p=pr.tolist(), steps=t, start=xa.tolist(), end=xb.tolist(), p_start=pa.tolist(), p_end=pb.tolist(), angle=ang, ray=ray, weak_field=weak,
                        norm=float(density(P, M).sum()))
        print(f"bend ({key}): {t} steps, from {np.round(xa, 2)} to {np.round(xb, 2)}; momentum {np.round(pa, 4)} -> {np.round(pb, 4)}; "
              f"turned by {ang:.4f} rad; a ray turns by {ray:.4f}; weak-field value {weak:.4f}; ratio to the ray {ang / ray if ruler else float('nan'):.4f}", flush=True)
json.dump(OUT, open(os.path.join(HERE, f"res_{what}{'_M' + sys.argv[2] if len(sys.argv) > 2 else ''}.json"), "w"), indent=1)
