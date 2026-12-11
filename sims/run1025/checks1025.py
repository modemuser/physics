"""Run 1025: checks after the hostile read of the rewritten section 7 (see lab_notes.md).
usage: checks1025.py slope1d | time1d | spin3d | sites1d | light3d | amounts3d | angle"""
import json, math, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "run1023")); sys.path.insert(0, os.path.join(HERE, "..", "run1014"))
import adopted1023 as A
J = A.J; N = A.N
what = sys.argv[1]; OUT = {}


def step1s(R, L, V, m, sg):
    """one dimension: half the mass flip, the dwell flip, half the mass flip, the move; with the amounts site by site"""
    u = V / 2; mu = m * (1 + u) ** 2; c = np.minimum(A.cl(V), 1.0); sn = np.sqrt(1 - c * c)
    o1 = 2 * np.real(np.conj(R) * L); R, L = A.flip_x(R, L, mu / 2)
    od = 2 * np.imag(np.conj(R) * L); R, L = A.flip_y(R, L, sg * np.arccos(c))
    o2 = 2 * np.real(np.conj(R) * L); R, L = A.flip_x(R, L, mu / 2)
    return np.roll(R, 1), np.roll(L, -1), -m * (1 + u) * (o1 + o2) / 2 + sg * A.dcl(V) * od / sn


def theta(U):
    return np.arccos(A.cl(U))


def d2theta(U, h=1e-5):
    return (theta(U + h) - 2 * theta(U) + theta(U - h)) / h ** 2


if what == "slope1d":
    n = 8192; X = np.arange(n) - n // 2
    for m, U0, slope, width in ((0.2, 0.02, 1e-5, 80.0), (0.2, 0.02, 1e-5, 300.0), (0.2, 0.05, 1e-5, 80.0), (0.1, 0.02, 1e-5, 80.0), (0.2, 0.005, 1e-4, 10.0)):
        V = U0 + slope * np.clip(X, -U0 / (2 * slope), U0 / (2 * slope))          # the slope ends where the field would be half or one and a half times U0
        R, L = A.packet1(m, U0, 0.0, n // 2, n, width); S = []
        for t in range(60):
            R, L, s = step1s(R, L, V, m, 1 if t % 2 == 0 else -1); S.append(float(s.sum()))
        S = np.array(S); alt = float(np.abs(np.diff(S[:40])).mean() / 2); mu = m * (1 + U0 / 2) ** 2
        form = slope * abs(d2theta(U0)) / (2 * mu)
        OUT[f"m{m}_U{U0}_s{slope}_w{width}"] = dict(mean=float(S[:40].mean()), alt=alt, formula=float(form), first=S[:6].tolist(), least=float(S.min()))
        print(f"m = {m}, field {U0}, slope {slope}, width {width:g}: the sum over the body is {S[:40].mean():.5f} in the mean and alternates by +-{alt:.3e}; "
              f"slope |theta''| / (2 mu) = {form:.3e}; slope / (4 mu U^1.5) = {slope / (4 * mu * U0 ** 1.5):.3e}; first steps {np.round(S[:6], 4)}; least {S.min():+.4f}", flush=True)

elif what == "time1d":
    n = 8192; m, U0, width = 0.2, 0.02, 300.0
    for rate in (2e-5, 0.0):
        R, L = A.packet1(m, U0, 0.0, n // 2, n, width); S = []
        for t in range(400):
            R, L, s = step1s(R, L, np.full(n, U0 + rate * t), m, 1 if t % 2 == 0 else -1); S.append(float(s.sum()))
        S = np.array(S); alt = np.abs(np.diff(S)) / 2
        OUT[f"rate{rate}"] = dict(alt_max=float(alt.max()), mean=float(S.mean()))
        print(f"uniform field rising by {rate:g} per step: the sum alternates by at most +-{alt.max():.3e} of {S.mean():.4f} ({alt.max() / S.mean():.2%})", flush=True)

elif what == "spin3d":
    m, U0, slope, width = 0.3, 0.03, 5e-4, 7.0; Cw = (N // 2,) * 3
    u, _ = A.spinor((0.0, 0.0, 0.0), m, U0)
    P0, M0, _ = A.project(*A.packet((0.0, 0.0, 0.0), Cw, width, u), m, U0)
    # the direction of the spin of the packet
    def sexp(F, sg):
        G0 = sg[0, 0] * F[0] + sg[0, 1] * F[1]; G1 = sg[1, 0] * F[0] + sg[1, 1] * F[1]
        return float(np.real(np.conj(F[0]) * G0 + np.conj(F[1]) * G1).sum())
    spin = [sexp(P0, sg) + sexp(M0, sg) for sg in (A.SX, A.SY, A.SZ)]
    print("spin of the packet (x, y, z):", np.round(spin, 3))
    for name, G in (("along z", J.GZ), ("along x", J.GX), ("along y", J.GY), ("none", None)):
        V = np.full((N,) * 3, U0) if G is None else U0 + slope * (G - N // 2)
        P, M = P0.copy(), M0.copy(); S = []
        for t in range(12):
            P, M, s = A.step3(P, M, V, m, 1 if t % 2 == 0 else -1); S.append(float(s.sum()))
        S = np.array(S)
        OUT[name] = dict(sums=S.tolist(), mean=float(S.mean()), alt=float(np.abs(np.diff(S)).mean() / 2))
        print(f"slope {name}: sums {np.round(S[:6], 4)}; mean {S.mean():.4f}; alternating part +-{np.abs(np.diff(S)).mean() / 2:.4f}", flush=True)
    mu = m * (1 + U0 / 2) ** 2
    print(f"slope |theta''| / (2 mu) = {slope * abs(d2theta(U0)) / (2 * mu):.4f}")

elif what == "sites1d":
    n = 16384; m, U0 = 0.2, 0.02
    for width in (300.0, 40.0):
        R, L = A.packet1(m, U0, 0.0, n // 2, n, width); V = np.full(n, U0); x1 = n // 2 + int(width); rows = []
        for t in range(800):
            R, L, s = step1s(R, L, V, m, 1 if t % 2 == 0 else -1)
            rows.append((float(s[x1]), float(np.minimum(s, 0).sum()), float(s.sum())))
        rows = np.array(rows)
        for a, b in ((0, 20), (780, 800)):
            seg = rows[a:b]; sw = np.abs(np.diff(seg[:, 0])).mean() / 2 / abs(seg[:, 0].mean())
            OUT[f"w{width:g}_t{a}"] = dict(swing=float(sw), negative_share=float(-seg[:, 1].mean() / seg[:, 2].mean()))
            print(f"uniform field {U0}, packet {width:g} wide, steps {a} to {b}: one starting width from the centre the amount swings by {sw:.1%} of its mean there; "
                  f"the negative sites add up to {-seg[:, 1].mean() / seg[:, 2].mean():.2%} of what the body writes", flush=True)

elif what == "light3d":
    n = 16
    for comp in range(2):
        P = np.zeros((2, n, n, n), complex); P[comp, n // 2, n // 2, n // 2] = 1.0; back = []
        for t in range(1, 7):
            P = J.shift(J.shift(J.shift(P, 2, 1), 1, 1), 0, 1)
            back.append((complex(P[comp, n // 2, n // 2, n // 2]), float((abs(P[:, n // 2, n // 2, n // 2]) ** 2).sum())))
        OUT[f"comp{comp}"] = [[b[0].real, b[0].imag, b[1]] for b in back]
        print(f"one amplitude on one site, component {comp}: after 1 to 6 moves the amplitude on that site is " + ", ".join(f"{b[0].real:+.4f}{b[0].imag:+.4f}i" for b in back)
              + "; weight on the site " + ", ".join(f"{b[1]:.4f}" for b in back), flush=True)

elif what == "amounts3d":
    rng = np.random.default_rng(3); worst = 0.0; worst_eq = 0.0
    GM = np.block([[np.zeros((2, 2)), -1j * A.I2], [1j * A.I2, np.zeros((2, 2))]]); GD = np.block([[np.zeros((2, 2)), A.I2], [A.I2, np.zeros((2, 2))]])
    for _ in range(400):
        m, U = rng.uniform(0, 1.2), rng.uniform(1e-5, 0.3); p = rng.uniform(-1.2, 1.2, 3)
        n_, l_ = A.NL(U); mu = m * l_; c = n_ / l_; sn = math.sqrt(1 - c * c)
        w, v = np.linalg.eig(A.W3(p, m, U, -1) @ A.W3(p, m, U, +1)); k = int(np.argmin(np.angle(w))); st = v[:, k] / np.linalg.norm(v[:, k])
        Z = np.zeros((2, 2)); ww = J.Wsym(p); mv = np.block([[ww, Z], [Z, ww.conj().T]])
        mh = np.block([[math.cos(mu / 2) * A.I2, -math.sin(mu / 2) * A.I2], [math.sin(mu / 2) * A.I2, math.cos(mu / 2) * A.I2]]); am = []
        for sg in (1, -1):
            dw = np.block([[c * A.I2, -1j * sg * sn * A.I2], [-1j * sg * sn * A.I2, c * A.I2]])
            a = mv @ st; o1 = np.vdot(a, GM @ a).real; a = mh @ a; od = np.vdot(a, GD @ a).real; a = dw @ a; o2 = np.vdot(a, GM @ a).real; st = mh @ a
            am.append(-m * (1 + U / 2) * (o1 + o2) / 2 + sg * A.dcl(U) * od / sn)
        f = float(A.forced(p, m, U, 1e-6))
        worst = max(worst, abs(am[0] - f) / (abs(f) + 1e-9)); worst_eq = max(worst_eq, abs(am[0] - am[1]) / (abs(f) + 1e-9))
    OUT = dict(amount_vs_slope=worst, two_steps=worst_eq)
    print(f"three dimensions, 400 random plane waves: largest relative difference between the amount of a step and -dE/dU (difference quotient, h = 1e-6): {worst:.1e}; "
          f"between the amounts of the two steps: {worst_eq:.1e}")

elif what == "angle":
    U = 1e-7; h = 1e-4
    for mu in (0.01, 0.1, 0.2, 0.3, 0.6, 1.2):
        z = np.zeros(3); px = np.array([h, 0, 0])
        amount = float(A.forced(z, mu, U, 1e-8))
        inertia = h * h / (float(A.E_law(px, mu, U)) - float(A.E_law(z, mu, U))) / 2
        OUT[str(mu)] = dict(amount=amount, inertia=inertia, acceleration=amount / inertia, formula=2 - mu / math.tan(mu), over_m=amount / mu)
        print(f"flip angle {mu}: writes {amount:.5f} ({amount / mu:.4f} of its mass; 2 tan - mu = {2 * math.tan(mu) - mu:.5f}); momentum per unit of speed {inertia:.5f} (tan = {math.tan(mu):.5f}); "
              f"acceleration over the slope {amount / inertia:.4f} (2 - mu cot(mu) = {2 - mu / math.tan(mu):.4f})")
json.dump(OUT, open(os.path.join(HERE, f"res_{what}.json"), "w"), indent=1)
