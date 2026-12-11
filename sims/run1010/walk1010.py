"""Run 1010: the one-dimensional walk of paper I's body (right and left amplitude, flip angle m) and a local rule
for the amount it must write: phase per step times weight, plus phase per site times net weight moving right."""
import json, math, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
N, WIDTH, T = 4096, 80.0, 200


def step(R, L, m):
    c, s = math.cos(m), math.sin(m)
    R2 = c * R - 1j * s * L
    L2 = -1j * s * R + c * L
    return np.roll(R2, 1), np.roll(L2, -1)          # right amplitude moves right, left amplitude moves left


def packet(m, p0):
    """positive-energy packet around momentum p0, built in momentum space"""
    x = np.arange(N)
    pk = 2 * np.pi * np.fft.fftfreq(N)               # momenta of the box
    env = np.exp(-0.5 * ((((pk - p0 + np.pi) % (2 * np.pi)) - np.pi) * WIDTH) ** 2)
    c, s = math.cos(m), math.sin(m)
    R = np.zeros(N, complex); L = np.zeros(N, complex)
    for i, p in enumerate(pk):
        if env[i] < 1e-14:
            continue
        W = np.array([[np.exp(-1j * p) * c, -1j * np.exp(-1j * p) * s], [-1j * np.exp(1j * p) * s, np.exp(1j * p) * c]])
        w, v = np.linalg.eig(W)
        k = int(np.argmin(np.angle(w)))               # eigenvalue exp(-iE) with E > 0
        u = v[:, k] * np.exp(-1j * np.angle(v[0, k] if abs(v[0, k]) > 1e-9 else v[1, k]))
        R[i] = env[i] * u[0]; L[i] = env[i] * u[1]
    R = np.fft.ifft(R) * np.exp(1j * pk[0]); L = np.fft.ifft(L)
    R = np.roll(R, N // 2); L = np.roll(L, N // 2)   # centre the packet
    n = math.sqrt(float((abs(R) ** 2 + abs(L) ** 2).sum()))
    return R / n, L / n


def disp(m, p):
    E = math.acos(math.cos(m) * math.cos(p))
    Ep = math.cos(m) * math.sin(p) / math.sin(E) if E > 0 else 1.0
    Em = math.sin(m) * math.cos(p) / math.sin(E) if E > 0 else 0.0
    return E, Ep, Em


OUT = {}
for m, p0 in ((0.1, 0.0), (0.1, 0.05), (0.1, 0.2), (0.1, 0.5), (0.02, 0.3), (0.0, 0.3)):
    R, L = packet(m, p0)
    x = np.arange(N)
    hist = []
    for t in range(T):
        hist.append((R, L))
        R, L = step(R, L, m)
    hist.append((R, L))
    wr, mv, cen, own = [], [], [], []
    for t in range(100, 110):
        (R0, L0), (R1, L1) = hist[t], hist[t + 1]
        rho = abs(R0) ** 2 + abs(L0) ** 2
        ok = rho > 1e-12 * rho.max()
        ph_t = -np.angle(np.conj(R0) * R1 + np.conj(L0) * L1)                       # phase turned per step, per site
        ph_x = np.angle(np.conj(R0) * np.roll(R0, -1) + np.conj(L0) * np.roll(L0, -1))  # phase per site
        net = abs(R0) ** 2 - abs(L0) ** 2                                           # weight moving right minus left
        wr.append(float((rho * ph_t)[ok].sum() + (ph_x * net)[ok].sum()))
        own.append(float((rho * ph_t)[ok].sum() - (ph_x * net)[ok].sum()))
        mv.append(float(net.sum()))
        cen.append(float((x * rho).sum()))
    E, Ep, Em = disp(m, p0)
    target = E + p0 * Ep
    vcen = (cen[-1] - cen[0]) / (len(cen) - 1)
    o = dict(m=m, p0=p0, E=E, v=Ep, written=float(np.mean(wr)), target=target,
             ratio=float(np.mean(wr) / target) if target > 0 else None,
             net_right=float(np.mean(mv)), centre_speed=vcen,
             own_phase=float(np.mean(own)), own_phase_exact=E - p0 * Ep, m_dE_dm=m * Em,
             continuum=math.sqrt(m * m + p0 * p0) + (p0 * p0 / math.sqrt(m * m + p0 * p0) if m or p0 else 0.0))
    OUT[f"m{m}_p{p0}"] = o
    print(f"m = {m:4.2f}, p0 = {p0:4.2f}: written {o['written']:.6f}, E + p E' = {target:.6f}, ratio {o['ratio']:.6f}; "
          f"net weight right {o['net_right']:.5f}, centre speed {vcen:.5f}, E' = {Ep:.5f}; "
          f"own phase {o['own_phase']:.6f}, m dE/dm = {o['m_dE_dm']:.6f}; continuum value {o['continuum']:.6f}")
json.dump(OUT, open(os.path.join(HERE, "res_walk.json"), "w"), indent=1)
