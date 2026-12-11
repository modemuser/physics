"""Run 1016: what the body takes back, and where it goes (see lab_notes.md). usage: swing1016.py [g]"""
import json, math, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
N, WIDTH, T_END = 8192, 150.0, 1200
G = float(sys.argv[1]) if len(sys.argv) > 1 else 1e-5
PK = 2 * np.pi * np.fft.fftfreq(N)


def cl(U):
    u = U / 2
    return (1 - u) / (1 + u) ** 3                     # clock over ruler


def dcl(U):
    u = U / 2
    return (u - 2) / (1 + u) ** 4                     # its slope in U


def angles(U, m, sg):
    u = U / 2; c = cl(U)
    dth = -dcl(U) / np.sqrt(1 - c ** 2)
    return m * (1 - u) / (1 + u) + sg * np.arccos(c), -m / (1 + u) ** 2 + sg * dth


def step(R, L, th):
    c, s = np.cos(th), np.sin(th)
    return np.roll(c * R - 1j * s * L, 1), np.roll(-1j * s * R + c * L, -1)


def W1(p, th):
    c, s = math.cos(th), math.sin(th)
    return np.array([[np.exp(-1j * p) * c, -1j * np.exp(-1j * p) * s], [-1j * np.exp(1j * p) * s, np.exp(1j * p) * c]])


def packet(mu, theta, p0, centre):
    env = np.exp(-0.5 * ((((PK - p0 + np.pi) % (2 * np.pi)) - np.pi) * WIDTH) ** 2)
    R = np.zeros(N, complex); L = np.zeros(N, complex)
    for i in np.nonzero(env > 1e-14)[0]:
        p = PK[i]
        w, v = np.linalg.eig(W1(p, mu - theta) @ W1(p, mu + theta))
        k = int(np.argmin(np.angle(w)))
        j = 0 if abs(v[0, k]) > 1e-9 else 1
        u = v[:, k] / (v[j, k] / abs(v[j, k]))
        ph = np.exp(-1j * p * centre)
        R[i] = env[i] * u[0] * ph; L[i] = env[i] * u[1] * ph
    R = np.fft.ifft(R); L = np.fft.ifft(L)
    n = math.sqrt(float((abs(R) ** 2 + abs(L) ** 2).sum()))
    return R / n, L / n


def E_law(mu, th, p):
    return math.asin(math.sqrt(math.sin(mu) ** 2 * math.cos(p) ** 2 + math.cos(th) ** 2 * math.sin(p) ** 2))


def law(U, m, p):
    """mean amount and swing X per unit weight from the walk's law"""
    u = U / 2; mu = m * (1 - u) / (1 + u); th = math.acos(cl(U)); h = 1e-6
    Emu = (E_law(mu + h, th, p) - E_law(mu - h, th, p)) / (2 * h)
    Eth = (E_law(mu, th + h, p) - E_law(mu, th - h, p)) / (2 * h)
    dmu = -m / (1 + u) ** 2; dth = -dcl(U) / math.sqrt(1 - cl(U) ** 2)
    return -(dmu * Emu + dth * Eth), dth * Emu + dmu * Eth, dth


def run(m, p0, U0, rule):
    x0 = N // 4 if p0 else N // 2
    mu0 = m * (1 - U0 / 2) / (1 + U0 / 2); th0 = math.acos(cl(U0))
    R, L = packet(mu0, th0, p0, x0)
    Uold = np.full(N, U0); Ucur = Uold.copy(); prev = None
    rec = dict(W=[], Uc=[], sc=[], E=[], far=[]); keep = None; c = None
    for t in range(T_END + 1):
        sg = 1 if t % 2 == 0 else -1
        th, dth = angles(Ucur, m, sg)
        ov = 2 * np.real(np.conj(R) * L)
        ex = -dth * ov
        s = ex if rule == "step" else 0.5 * (ex + (0.0 if prev is None else prev))     # the mean of this step and the last; nothing before the start
        prev = ex
        if t >= T_END - 200:
            rho = abs(R) ** 2 + abs(L) ** 2
            if c is None:
                c = int(round(float((np.arange(N) * rho).sum()))) + (int(0.45 * 100) if p0 and m else 0)   # one fixed site, near the centre mid-way
            if keep is not None:
                rec["E"].append(-float(np.angle(np.vdot(keep[0], R) + np.vdot(keep[1], L))))
            keep = (R.copy(), L.copy())
            rec["W"].append(float(s.sum())); rec["Uc"].append(float(Ucur[c])); rec["sc"].append(float(s[c]))
            rec["c"] = c; rec["rho2"] = float((rho ** 2).sum()); rec["far"].append(float(Ucur[(c + int(4 * WIDTH)) % N] - U0))
            rec["Umin"], rec["Umax"] = float(Ucur.min()), float(Ucur.max())
        R, L = step(R, L, th)
        Unew = np.roll(Ucur, 1) + np.roll(Ucur, -1) - Uold + 2 * G * s
        Uold, Ucur = Ucur, Unew
    return rec


def alt(a, i):
    """the alternating part of a series at index i, with the sign of even steps (T_END - 200 is even)"""
    return (a[i] - 0.5 * (a[i - 1] + a[i + 1])) / 2 * (1 if i % 2 == 0 else -1)


OUT = {}
for name, m, p0, U0 in (("light", 0.0, 0.1, 0.02), ("rest", 0.2, 0.0, 0.005), ("rest", 0.2, 0.0, 0.02), ("rest", 0.2, 0.0, 0.08),
                        ("moving", 0.2, 0.1, 0.02)):
    a = run(m, p0, U0, "step"); b = run(m, p0, U0, "mean")
    W = a["W"]; i = len(W) - 3
    even = np.mean(W[0::2][-20:]); odd = np.mean(W[1::2][-20:])
    Ub = float(np.mean(a["Uc"][-20:]))
    mean_law, X_law, dth = law(Ub, m, p0)
    A = alt(a["sc"], i); bU = alt(a["Uc"], i)
    fa = 0.5 * (a["far"][-1] + a["far"][-2]); fb = b["far"][-1]      # the mean of two successive values under the per-step rule against the mean rule's field
    Ea = float(np.mean(a["E"][-100:])); Eb = float(np.mean(b["E"][-100:]))
    dUc = float(np.mean(a["Uc"][-100:]) - np.mean(b["Uc"][-100:]))          # difference of the smooth field at the centre
    dmu = -m / (1 + Ub / 2) ** 2
    k_even, k_odd = G * a["sc"][-3] / 2, G * a["sc"][-2] / 2
    OUT[f"{name}_U{U0}"] = dict(even=float(even), odd=float(odd), mean_law=mean_law, X_law=X_law, U_body=Ub, A=A, swing_U=bU,
                                far_step=fa, far_mean=fb, E_step=Ea, E_mean=Eb, dU_centre=dUc, rho2=a["rho2"], dth=dth,
                                written_mean_rule=float(np.mean(b["W"][-40:])))
    print(f"{name:6s} m = {m}, p = {p0}, U0 = {U0}: field at the body {Ub:.5f}\n"
          f"   written at even steps {even:+.4f}, at odd steps {odd:+.4f}; mean {(even + odd) / 2:.4f} (law {mean_law:.4f}), "
          f"swing {(odd - even) / 2:.4f} (law {X_law:.4f}); the mean rule writes {np.mean(b['W'][-40:]):.4f}\n"
          f"   field at the centre swings by {bU:+.3e}; -g A / 2 = {-G * A / 2:+.3e}; ratio {bU / (-G * A / 2) if A else float('nan'):.4f}\n"
          f"   far field (4 widths off), change from the start: per-step rule {fa:.6e}, mean rule {fb:.6e}, "
          f"difference / change {abs(fa - fb) / abs(fb):.1e}\n"
          f"   phase per step: per-step rule - mean rule = {Ea - Eb:+.3e}; of that from the difference of the smooth field at the centre "
          f"({dUc:+.2e}) {dmu * dUc:+.3e}; rest {Ea - Eb - dmu * dUc:+.3e}; (g/2) theta'^2 sum rho^2 = {G / 2 * dth ** 2 * a['rho2']:.3e}\n"
          f"   conversion chance at the centre: {k_even:+.2e}, {k_odd:+.2e} in turn", flush=True)
json.dump(OUT, open(os.path.join(HERE, f"res_swing_g{G:g}.json"), "w"))
