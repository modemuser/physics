"""Run 1023: the adopted step (move, half the mass flip, the dwell flip, half the mass flip) in a given field,
and the ripple (see lab_notes.md). usage: adopted1023.py slope1d | free | fall | bend [mass] | ripple | lone"""
import json, math, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "run1014"))
import joined1014 as J
N = J.N
SX, SY, SZ = J.SX, J.SY, J.SZ; I2 = np.eye(2)


def NL(U):
    u = U / 2
    return (1 - u) / (1 + u), (1 + u) ** 2


def cl(U):
    n, l = NL(U); return n / l


def dcl(U):
    u = U / 2
    return (u - 2) / (1 + u) ** 4


# ---------- the law
def r_of(p):
    p = np.asarray(p, float)
    c, s = np.cos(p), np.sin(p)
    return c[..., 0] * c[..., 1] * c[..., 2] - s[..., 0] * s[..., 1] * s[..., 2]


def E_law(p, m, U):
    """phase per step: sin E = (clock over ruler) sin E0, cos E0 = cos(m x ruler) r(p)"""
    n, l = NL(U)
    return np.arcsin(np.clip(np.minimum(n / l, 1.0) * np.sqrt(np.clip(1 - (np.cos(m * l) * r_of(p)) ** 2, 0, 1)), -1, 1))


def forced(p, m, U, h=1e-6):
    return -(E_law(p, m, U + h) - E_law(p, m, U - h)) / (2 * h)


def group_velocity(p, m, U, h=1e-5):
    p = np.array(p, float); v = []
    for i in range(3):
        d = np.zeros(3); d[i] = h
        v.append((E_law(p + d, m, U) - E_law(p - d, m, U)) / (2 * h))
    return np.array(v)


# ---------- the step in three dimensions
def step3(P, M, V, m, sg, amount=True):
    """the move, half the mass flip, the dwell flip, half the mass flip; returns the amplitudes and the amount written"""
    u = V / 2; mu = m * (1 + u) ** 2; c = np.minimum(cl(V), 1.0); sn = np.sqrt(1 - c * c)
    P, M = J.moved(P, M)
    if amount:
        o1 = 2 * np.imag(np.conj(P[0]) * M[0] + np.conj(P[1]) * M[1])
    P, M = J.flip(P, M, mu / 2)
    if amount:
        od = 2 * np.real(np.conj(P[0]) * M[0] + np.conj(P[1]) * M[1])
    P, M = c * P - 1j * sg * sn * M, c * M - 1j * sg * sn * P
    if amount:
        o2 = 2 * np.imag(np.conj(P[0]) * M[0] + np.conj(P[1]) * M[1])
    P, M = J.flip(P, M, mu / 2)
    if not amount:
        return P, M, None
    with np.errstate(divide="ignore", invalid="ignore"):
        dw = np.where(sn > 0, sg * dcl(V) * od / np.where(sn > 0, sn, 1), 0.0)
    return P, M, -m * (1 + u) * (o1 + o2) / 2 + dw


def W3(p, m, U, sg):
    n, l = NL(U); mu = m * l; c = min(1.0, n / l); sn = math.sqrt(1 - c * c)
    w = J.Wsym(p); Z = np.zeros((2, 2))
    move = np.block([[w, Z], [Z, w.conj().T]])
    mh = np.block([[math.cos(mu / 2) * I2, -math.sin(mu / 2) * I2], [math.sin(mu / 2) * I2, math.cos(mu / 2) * I2]])
    dw = np.block([[c * I2, -1j * sg * sn * I2], [-1j * sg * sn * I2, c * I2]])
    return mh @ dw @ mh @ move


def spinor(p, m, U):
    w, v = np.linalg.eig(W3(p, m, U, -1) @ W3(p, m, U, +1))
    k = int(np.argmin(np.angle(w)))
    return v[:, k] / np.linalg.norm(v[:, k]), -float(np.angle(w[k])) / 2


def packet(p0, centre, width, u):
    g = np.exp(-(((J.GX - centre[0]) ** 2 + (J.GY - centre[1]) ** 2 + (J.GZ - centre[2]) ** 2) / (4 * width ** 2))
               + 1j * (p0[0] * J.GX + p0[1] * J.GY + p0[2] * J.GZ))
    return np.stack([u[0] * g, u[1] * g]), np.stack([u[2] * g, u[3] * g])


def project(P, M, m, U):
    """keep the part whose phase in two steps is exp(-2iE), momentum by momentum, in the uniform field U"""
    V0 = np.full((N,) * 3, float(U))
    P1, M1, _ = step3(P, M, V0, m, +1, False); P2, M2, _ = step3(P1, M1, V0, m, -1, False)
    KX, KY, KZ = np.meshgrid(J.KF, J.KF, J.KF, indexing="ij")
    E2 = 2 * E_law(np.stack([KX, KY, KZ], axis=-1), m, U)
    den = -2j * np.sin(E2); ok = np.abs(den) > 1e-9
    fac = np.where(ok, 1 / np.where(ok, den, 1), 0); ph = np.exp(1j * E2)
    out = []
    for A0, B0 in ((P, P2), (M, M2)):
        out.append(np.stack([np.fft.ifftn((np.fft.fftn(B0[k]) - ph * np.fft.fftn(A0[k])) * fac) for k in range(2)]))
    nrm = math.sqrt(float((abs(out[0]) ** 2).sum() + (abs(out[1]) ** 2).sum()))
    n0 = math.sqrt(float((abs(P) ** 2).sum() + (abs(M) ** 2).sum()))
    return out[0] / nrm, out[1] / nrm, nrm / n0


def density(P, M):
    return (abs(P) ** 2).sum(axis=0) + (abs(M) ** 2).sum(axis=0)


def centre_of(P, M, near):
    rho = density(P, M); out = []
    for G, c in ((J.GX, near[0]), (J.GY, near[1]), (J.GZ, near[2])):
        d = (G - c + N / 2) % N - N / 2
        out.append(c + float((d * rho).sum()))
    return np.array(out)


def point_field(Mass):
    r = np.sqrt((J.GX - N / 2) ** 2 + (J.GY - N / 2) ** 2 + (J.GZ - N / 2) ** 2)
    return Mass / np.maximum(r, 6.0)


def rays(x0, p0, sx, sp, Mass, m, steps, n=1500, seed=1):
    """mean position and momentum of rays of the law, H = E(p; U(x)), after `steps` steps"""
    rng = np.random.default_rng(seed)
    dX = sx * rng.standard_normal((n // 2, 3)); dP = sp * rng.standard_normal((n // 2, 3))
    X = np.concatenate([x0 + dX, x0 - dX, x0 + dX, x0 - dX]); Pm = np.concatenate([p0 + dP, p0 - dP, p0 - dP, p0 + dP])
    cen = np.array([N / 2, N / 2, N / 2])
    def H(X, Pm):
        return E_law(Pm, m, Mass / np.maximum(np.linalg.norm(X - cen, axis=1), 6.0))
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


# ---------- one dimension
def flip_x(R, L, a):
    c, s = np.cos(a), np.sin(a)
    return c * R - 1j * s * L, -1j * s * R + c * L


def flip_y(R, L, a):
    c, s = np.cos(a), np.sin(a)
    return c * R - s * L, s * R + c * L


def step1(R, L, V, m, sg):
    u = V / 2; mu = m * (1 + u) ** 2; c = np.minimum(cl(V), 1.0)
    R, L = flip_x(R, L, mu / 2); R, L = flip_y(R, L, sg * np.arccos(c)); R, L = flip_x(R, L, mu / 2)
    return np.roll(R, 1), np.roll(L, -1)


def W1(p, m, U, sg):
    n, l = NL(U); mu = m * l; th = math.acos(min(1.0, n / l))
    rot = lambda g, a: math.cos(a) * I2 - 1j * math.sin(a) * g
    return np.diag([np.exp(-1j * p), np.exp(1j * p)]) @ rot(SX, mu / 2) @ rot(SY, sg * th) @ rot(SX, mu / 2)


def E1(p, m, U):
    n, l = NL(U)
    return np.arcsin(np.minimum(n / l, 1.0) * np.sqrt(1 - (np.cos(m * l) * np.cos(p)) ** 2))


def packet1(m, U0, p0, centre, n, width):
    PK = 2 * np.pi * np.fft.fftfreq(n)
    env = np.exp(-0.5 * ((((PK - p0 + np.pi) % (2 * np.pi)) - np.pi) * width) ** 2)
    R = np.zeros(n, complex); L = np.zeros(n, complex)
    for i in np.nonzero(env > 1e-14)[0]:
        p = PK[i]
        w, v = np.linalg.eig(W1(p, m, U0, -1) @ W1(p, m, U0, +1))
        k = int(np.argmin(np.angle(w))); j = 0 if abs(v[0, k]) > 1e-9 else 1
        u = v[:, k] / (v[j, k] / abs(v[j, k])); ph = np.exp(-1j * p * centre)
        R[i] = env[i] * u[0] * ph; L[i] = env[i] * u[1] * ph
    R = np.fft.ifft(R); L = np.fft.ifft(L)
    nrm = math.sqrt(float((abs(R) ** 2 + abs(L) ** 2).sum()))
    return R / nrm, L / nrm


what = sys.argv[1] if __name__ == "__main__" else None; OUT = {}
if what == "slope1d":
    n, width, U0, T = 8192, 80.0, 0.05, 200
    PK = 2 * np.pi * np.fft.fftfreq(n); X = np.arange(n)
    mom = lambda R, L: float((PK * (np.abs(np.fft.fft(R)) ** 2 + np.abs(np.fft.fft(L)) ** 2)).sum()) / n
    pos = lambda R, L: float((X * (abs(R) ** 2 + abs(L) ** 2)).sum())
    A = 1e-5 * n / (2 * np.pi)
    field = lambda x: U0 + A * np.sin(2 * np.pi * (x - n / 2) / n)
    dfield = lambda x: 1e-5 * np.cos(2 * np.pi * (x - n / 2) / n)
    for name, m, p0 in (("at rest", 0.2, 0.0), ("in motion", 0.2, 0.3), ("light", 0.0, 0.3), ("slow body", 0.2, 0.02)):
        # free: speed against dE/dp
        R, L = packet1(m, U0, p0, n // 2, n, width); x0 = pos(R, L)
        for t in range(T):
            R, L = step1(R, L, np.full(n, U0), m, 1 if t % 2 == 0 else -1)
        h = 1e-6; vlaw = (E1(p0 + h, m, U0) - E1(p0 - h, m, U0)) / (2 * h)
        v = (pos(R, L) - x0) / T
        # in the field with a slope: against a ray
        R, L = packet1(m, U0, p0, n // 2, n, width); pa = mom(R, L); V = field(X.astype(float))
        for t in range(T):
            R, L = step1(R, L, V, m, 1 if t % 2 == 0 else -1)
        gain = mom(R, L) - pa
        x, p = float(n // 2), pa; dt = 0.25
        def rhs(x, p):
            U = field(x)
            return (E1(p + h, m, U) - E1(p - h, m, U)) / (2 * h), (E1(p, m, U + h) - E1(p, m, U - h)) / (2 * h) * -dfield(x)
        for _ in range(int(T / dt)):
            k1 = rhs(x, p); k2 = rhs(x + dt / 2 * k1[0], p + dt / 2 * k1[1]); k3 = rhs(x + dt / 2 * k2[0], p + dt / 2 * k2[1]); k4 = rhs(x + dt * k3[0], p + dt * k3[1])
            x += dt / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0]); p += dt / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
        f0 = -(E1(pa, m, U0 + h) - E1(pa, m, U0 - h)) / (2 * h)
        OUT[name] = dict(v=v, v_law=float(vlaw), gain=gain, ray=p - pa, forced=float(f0), E=float(E1(pa, m, U0)))
        print(f"{name}: speed {v:.5f}, law {vlaw:.5f} (difference {v - vlaw:+.1e}); momentum gained in {T} steps {gain:+.5e}, ray of the law {p - pa:+.5e}, "
              f"ratio {gain / (p - pa):.4f}; forced amount {f0:.4f}, phase per step {E1(pa, m, U0):.4f}", flush=True)
    print(f"light over the slow body, forced amount per phase: {OUT['light']['forced'] / OUT['light']['E'] / (OUT['slow body']['forced'] / OUT['slow body']['E']):.3f}")

elif what == "free":
    U0 = 0.022
    dirs = {"axis": (1, 0, 0), "face": (1, 1, 0), "body": (1, 1, 1), "body, other sense": (-1, -1, -1)}
    for name, m in (("light", 0.0), ("body", 0.2)):
        for dn, d in dirs.items():
            d = np.array(d, float); d /= np.linalg.norm(d); p0 = 0.5 * d
            u, E = spinor(p0, m, U0); c0 = (N / 2, N / 2, N / 2)
            P, M, kept = project(*packet(p0, c0, 8.0, u), m, U0)
            x0 = centre_of(P, M, c0); x1 = x0; T = 40; V0 = np.full((N,) * 3, U0)
            # the group velocity of the law averaged over the momenta of the packet
            wk = sum(np.abs(np.fft.fftn(F)) ** 2 for F in (P[0], P[1], M[0], M[1])); wk /= wk.sum()
            KK = np.stack(np.meshgrid(J.KF, J.KF, J.KF, indexing="ij"), axis=-1); hh = 1e-5; vavg = []
            for i in range(3):
                dd = np.zeros(3); dd[i] = hh
                vavg.append(float((wk * (E_law(KK + dd, m, U0) - E_law(KK - dd, m, U0)) / (2 * hh)).sum()))
            vavg = np.array(vavg)
            for t in range(T):
                P, M, _ = step3(P, M, V0, m, 1 if t % 2 == 0 else -1, False)
                if (t + 1) % 4 == 0:
                    x1 = centre_of(P, M, x1)
            v = (x1 - x0) / T; vg = group_velocity(p0, m, U0)
            ang = math.acos(min(1.0, float(v @ vg / (np.linalg.norm(v) * np.linalg.norm(vg)))))
            OUT[f"{name}_{dn}"] = dict(kept=kept, v=v.tolist(), vg=vg.tolist(), v_avg=vavg.tolist(), speed=float(np.linalg.norm(v)), speed_law=float(np.linalg.norm(vg)),
                                       speed_avg=float(np.linalg.norm(vavg)), angle=ang, E=E, E_law=float(E_law(p0, m, U0)))
            print(f"{name:5s} {dn:18s}: speed {np.linalg.norm(v):.5f}; law at the central momentum {np.linalg.norm(vg):.5f}; law averaged over the packet {np.linalg.norm(vavg):.5f} "
                  f"(largest difference of a component {np.abs(v - vavg).max():.1e}); angle to the law at the centre {ang:.4f} rad; phase per step {E:.6f}, law {E_law(p0, m, U0):.6f}; "
                  f"kept by the projection {kept:.3f}", flush=True)

elif what == "fall":
    Mass, m = 1.0, 0.3
    U = point_field(Mass); V = J.avg8(U)
    c0 = np.array([N / 2 + 30.0, N / 2, N / 2]); i0 = tuple(int(round(v)) for v in c0)
    u, E = spinor((0.0, 0.0, 0.0), m, float(V[i0]))
    P, M, kept = project(*packet((0.0, 0.0, 0.0), c0, 7.0, u), m, float(V[i0]))
    rho = density(P, M)
    DV = np.real(np.fft.ifftn(1j * J.KF.reshape(N, 1, 1) * np.fft.fftn(V)))
    f_rest = forced(np.zeros(3), m, V)
    pred = float((rho * f_rest * np.gradient(V)[0]).sum())
    ts, ps, wr = [], [], []
    for t in range(61):
        if t % 10 == 0:
            ts.append(t); ps.append(J.mean_momentum(P, M))
        P, M, s = step3(P, M, V, m, 1 if t % 2 == 0 else -1)
        wr.append(float(s.sum()))
    ps = np.array(ps)
    xr, pr = rays(c0, np.zeros(3), 7.0, 1 / 14.0, Mass, m, 60)
    wr = np.array(wr)
    OUT = dict(p_gain=(ps[-1] - ps[0]).tolist(), rays_p=pr.tolist(), ratio_to_rays=float((ps[-1][0] - ps[0][0]) / pr[0]), kept=kept,
               rate_first=float((ps[1][0] - ps[0][0]) / 10), predicted_rate=pred, U_at_body=float(V[i0]), newton=float(-m * Mass / 900),
               written_mean=float(wr.mean()), written_min=float(wr.min()), written_max=float(wr.max()), forced_centre=float(forced(np.zeros(3), m, float(V[i0]))))
    print(f"fall: momentum gained in 60 steps {ps[-1] - ps[0]}; mean of rays of the law {pr}; ratio {OUT['ratio_to_rays']:.4f}\n"
          f"   gain per step over the first ten steps {OUT['rate_first']:.4e}; sum of weight x forced amount at rest x slope {pred:.4e}; -m M / r^2 = {-m * Mass / 900:.4e}\n"
          f"   written per step: mean {wr.mean():.5f}, between {wr.min():.5f} and {wr.max():.5f}; forced amount at rest at the centre {OUT['forced_centre']:.5f}; "
          f"m / ruler there {m / (1 + V[i0] / 2) ** 2:.5f}", flush=True)

elif what == "bend":
    Mass, b = (float(sys.argv[2]) if len(sys.argv) > 2 else 1.0), 24.0
    U = point_field(Mass); V = J.avg8(U)
    c0 = np.array([N / 2 - 45.0, N / 2 + b, N / 2]); i0 = tuple(int(round(v)) for v in c0); p0 = (0.8, 0.0, 0.0)
    u, E = spinor(p0, 0.0, float(V[i0]))
    P, M, kept = project(*packet(p0, c0, 7.0, u), 0.0, float(V[i0]))
    pa = J.mean_momentum(P, M); xa = centre_of(P, M, c0); t = 0; x = xa
    while x[0] < N / 2 + 45.0 and t < 140:
        P, M, _ = step3(P, M, V, 0.0, 1 if t % 2 == 0 else -1, False); t += 1
        if t % 4 == 0:
            x = centre_of(P, M, x)
    if t % 2 == 1:
        P, M, _ = step3(P, M, V, 0.0, 1 if t % 2 == 0 else -1, False); t += 1
    pb = J.mean_momentum(P, M); xb = centre_of(P, M, x)
    xr, pr = rays(xa, pa, 7.0, 1 / 14.0, Mass, 0.0, t)
    old = json.load(open(os.path.join(HERE, "..", "run1013", "res_bend.json" if Mass == 1.0 else f"res_bend_M{sys.argv[2]}.json")))["ruler"]
    OUT = dict(steps=t, start=xa.tolist(), end=xb.tolist(), p_start=pa.tolist(), p_end=pb.tolist(), rays_x=xr.tolist(), rays_p=pr.tolist(),
               dpy=float(pb[1] - pa[1]), dpy_rays=float(pr[1] - pa[1]), dpy_two_angles=float(old["p_end"][1] - old["p_start"][1]), kept=kept)
    print(f"bend: {t} steps, from {np.round(xa, 2)} to {np.round(xb, 2)} (rays {np.round(xr, 2)}); change of p_y: walk {OUT['dpy']:+.5f}, rays of the law {OUT['dpy_rays']:+.5f}, "
          f"ratio {OUT['dpy'] / OUT['dpy_rays']:.4f}; the walk with two angles in run 1013: {OUT['dpy_two_angles']:+.5f} (ratio {OUT['dpy'] / OUT['dpy_two_angles']:.4f})", flush=True)

elif what == "ripple":
    g, m, width, U0, eps, T = 0.0275, 1.2, 7.0, 3e-4, 1e-3, 105
    Cw = (N // 2,) * 3; AXw = np.arange(N) - N // 2

    def envelope(Uc, t_from):
        r = np.abs(Uc[8:] - 4 * Uc[6:-2] + 6 * Uc[4:-4] - 4 * Uc[2:-6] + Uc[:-8]) / 16
        ts = np.arange(8, len(Uc)) - 4; sel = ts >= t_from
        return ts[sel][:-1], np.sqrt(r[sel][:-1] ** 2 + r[sel][1:] ** 2)

    u, _ = spinor((0.0, 0.0, 0.0), m, U0)
    P0, M0, kept = project(*packet((0.0, 0.0, 0.0), Cw, width, u), m, U0)
    for reads, gg in (("the arriving field", g), ("the field at the site", g), ("no field of its own", 0.0)):
        P, M = P0.copy(), M0.copy()
        Uold = np.full((N,) * 3, U0); Ucur = Uold.copy(); Uc = []; wr = []
        for t in range(T):
            if t == 62:
                S = float(Ucur[Cw] + Uold[Cw]) / 2
                wave = np.cos(np.pi * AXw / 2)[:, None, None] * np.cos(np.pi * AXw / 2)[None, :, None] * np.ones(N)[None, None, :]
                bell = np.exp(-((J.GX - Cw[0]) ** 2 + (J.GY - Cw[1]) ** 2 + (J.GZ - Cw[2]) ** 2) / (2 * width ** 2))
                Ucur = Ucur + eps * S * wave * bell
            Vr = Ucur if reads == "the field at the site" else J.avg8(Ucur)
            if float(Vr.min()) <= 0:
                print(f"   the field read reached flat at step {t}"); break
            P, M, s = step3(P, M, Vr, m, 1 if t % 2 == 0 else -1)
            Uc.append(float(Ucur[Cw])); wr.append(float(s.sum()))
            Unew = 2 * J.avg8(Ucur) - Uold + 2 * gg * s
            Uold, Ucur = Ucur, Unew
        tt, env = envelope(np.array(Uc), 68)
        rate = float(np.polyfit(tt, np.log(env + 1e-300), 1)[0]); wr = np.array(wr)
        OUT[reads] = dict(rate=rate, first=float(env[0]), last=float(env[-1]), field=float(Uc[-1]), written=float(wr[40:60].mean()),
                          written_after=[float(wr[64:].min()), float(wr[64:].max())])
        print(f"reading {reads}: ripple {env[0]:.2e} -> {env[-1]:.2e}, rate {rate:+.4f} per step; field at the centre at the end {Uc[-1]:.3e}; "
              f"written per step before the ripple {wr[40:60].mean():.4f} (between {wr[40:60].min():.4f} and {wr[40:60].max():.4f}), after it between {wr[64:].min():.4f} and {wr[64:].max():.4f}", flush=True)

elif what == "lone":
    g, m, width, T = 0.3, 0.3, 7.0, 100
    U0 = float(sys.argv[2]) if len(sys.argv) > 2 else 0.02
    Cw = (N // 2,) * 3
    u, _ = spinor((0.0, 0.0, 0.0), m, U0)
    P, M, kept = project(*packet((0.0, 0.0, 0.0), Cw, width, u), m, U0)
    wk = sum(np.abs(np.fft.fftn(F)) ** 2 for F in (P[0], P[1], M[0], M[1])); wk /= wk.sum()
    KK = np.stack(np.meshgrid(J.KF, J.KF, J.KF, indexing="ij"), axis=-1)
    Uold = np.full((N,) * 3, U0); Ucur = Uold.copy(); rec = []; side = (N // 2, N // 2, N // 2 + 7); Us = []
    for t in range(T):
        V = J.avg8(Ucur); rho = density(P, M); Vb = float((rho * V).sum())
        want = float((wk * forced(KK, m, Vb)).sum()) if t % 10 == 0 or t >= T - 2 else float("nan")
        P, M, s = step3(P, M, V, m, 1 if t % 2 == 0 else -1)
        rec.append((t, float(s.sum()), want, float((rho * m / (1 + V / 2) ** 2).sum()), Vb, float(np.minimum(s, 0).sum()), float(s.min())))
        Us.append(float(V[side]))
        Unew = 2 * J.avg8(Ucur) - Uold + 2 * g * s
        Uold, Ucur = Ucur, Unew
    rec = np.array(rec); late = rec[40:]; Us = np.array(Us)
    jump = float((np.abs(np.diff(late[:, 1])) / late[1:, 1]).max())
    wl = late[~np.isnan(late[:, 2])]
    alt = np.abs(Us[2:] - 2 * Us[1:-1] + Us[:-2]) / 4
    OUT = dict(U0=U0, amount=float(late[:, 1].mean()), least=float(late[:, 1].min()), most=float(late[:, 1].max()), over_packet=float((wl[:, 1] / wl[:, 2]).mean()),
               over_bare=float((late[:, 1] / late[:, 3]).mean()), jump=jump, field_end=float(rec[-1, 4]), negative=float(late[:, 5].mean()), least_site=float(rec[:, 6].min()),
               alt_side=float(alt[40:].mean()), field_side=float(Us[-1]), kept=kept)
    print(f"lone body, uniform field {U0:g}: writes {OUT['amount']:.5f} per step (between {OUT['least']:.5f} and {OUT['most']:.5f}; largest change from step to step {jump:.1e} of it); "
          f"over the forced amount of the law averaged over the packet, at the field read {OUT['over_packet']:.4f}; field read, mean over the body, at the end {OUT['field_end']:.5f}\n"
          f"   site by site: the negative amounts add up to {OUT['negative']:+.4f} per step; 7 sites from the centre along the spin the field read alternates by {OUT['alt_side']:.2e} "
          f"(field there {OUT['field_side']:.5f})", flush=True)

elif what == "sites1d":
    n, WIDTH, g, U0, m, T = 16384, 300.0, 1e-4, 0.02, 0.2, 800
    def step1s(R, L, V, sg):
        u = V / 2; mu = m * (1 + u) ** 2; c = np.minimum(cl(V), 1.0); sn = np.sqrt(1 - c * c)
        o1 = 2 * np.real(np.conj(R) * L); R, L = flip_x(R, L, mu / 2)
        od = 2 * np.imag(np.conj(R) * L); R, L = flip_y(R, L, sg * np.arccos(c))
        o2 = 2 * np.real(np.conj(R) * L); R, L = flip_x(R, L, mu / 2)
        return np.roll(R, 1), np.roll(L, -1), -m * (1 + u) * (o1 + o2) / 2 + sg * dcl(V) * od / sn
    for width in (300.0, 40.0):
        R, L = packet1(m, U0, 0.0, n // 2, n, width)
        Uold = np.full(n, U0); Ucur = Uold.copy(); S = []; Vs = []; x1 = n // 2 + int(width)
        for t in range(T):
            V = 0.5 * (np.roll(Ucur, 1) + np.roll(Ucur, -1))
            R, L, s = step1s(R, L, V, 1 if t % 2 == 0 else -1)
            S.append((float(s.sum()), float(np.minimum(s, 0).sum()), float(s[x1]), float(s[n // 2]))); Vs.append((float(V[x1]), float(V[n // 2])))
            Unew = 2 * V - Uold + 2 * g * s
            Uold, Ucur = Ucur, Unew
        S = np.array(S); Vs = np.array(Vs); late = slice(T - 100, T)
        A1 = np.abs(np.diff(S[late, 2])).mean() / 2; A0 = np.abs(np.diff(S[late, 3])).mean() / 2
        B1 = (np.abs(Vs[2:, 0] - 2 * Vs[1:-1, 0] + Vs[:-2, 0]) / 4)[-100:].mean(); B0 = (np.abs(Vs[2:, 1] - 2 * Vs[1:-1, 1] + Vs[:-2, 1]) / 4)[-100:].mean()
        OUT[f"width{width:g}"] = dict(total=float(S[late, 0].mean()), negative=float(S[late, 1].mean()), alt_amount_side=float(A1), mean_amount_side=float(S[late, 2].mean()),
                                      alt_amount_centre=float(A0), alt_field_side=float(B1), alt_field_centre=float(B0), field_side=float(Vs[-1, 0]))
        print(f"width {width:g}: the body writes {S[late, 0].mean():.5f} per step; the negative amounts add up to {S[late, 1].mean():+.5f}; one width from the centre the amount is "
              f"{S[late, 2].mean():.3e} with an alternating part {A1:.3e} (at the centre {A0:.1e}); the field read there alternates by {B1:.3e}, -g A / 2 = {g * A1 / 2:.3e} "
              f"(at the centre {B0:.1e}); field there {Vs[-1, 0]:.5f}", flush=True)
if what:
    json.dump(OUT, open(os.path.join(HERE, f"res_{what}{'_' + sys.argv[2] if len(sys.argv) > 2 else ''}.json"), "w"), indent=1)
