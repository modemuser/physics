"""Run 1041: the quaternion step on the lattice and its amounts (see lab_notes.md). usage: lattice1041.py"""
import itertools, json, os
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); OUT = {}
STEPS = list(itertools.product((1, -1), repeat=3)); E8 = np.array(STEPS); chi = E8[:, 0] * E8[:, 1] * E8[:, 2]
REV = [STEPS.index(tuple(-c for c in e)) for e in STEPS]
N = 32; m = 0.3


def angles(U):
    L = (1 + U / 2) ** 2; Nc = (1 - U / 2) / (1 + U / 2); mu = m * L; ct = Nc / L; th = np.arccos(ct)
    return np.cos(th) * np.cos(mu), np.cos(th) * np.sin(mu), np.sin(th)


def dangles(U, h=1e-7):
    a = angles(U + h); b = angles(U - h); return tuple((x - y) / (2 * h) for x, y in zip(a, b))


def other_end(phi_j, e):
    """phi(x + e, -e) as a function of x"""
    return np.roll(phi_j, shift=(-e[0], -e[1], -e[2]), axis=(0, 1, 2))


def step(phi, U, want_amounts=False):
    """one step: Q on every link, each four turned by itself, counted from the other end. Returns the new
    amplitudes and (if wanted) the amount written at each site."""
    out = np.empty_like(phi); amount = np.zeros(U.shape) if want_amounts else None
    for i, e in enumerate(STEPS):
        Ul = (U + np.roll(U, shift=(-e[0], -e[1], -e[2]), axis=(0, 1, 2))) / 2
        q0, qA, qK = angles(Ul); partner = other_end(phi[REV[i]], e)
        out[i] = q0 * phi[i] + (-1j * qA + qK * chi[i]) * partner
        if want_amounts:
            d0, dA, dK = dangles(Ul); dq = d0 * phi[i] + (-1j * dA + dK * chi[i]) * partner
            s = -(1j * np.conj(out[i]) * dq).real          # this end's share of the link's amount (the other end's share is counted at its site)
            amount += s / 2; amount += np.roll(s, shift=(e[0], e[1], e[2]), axis=(0, 1, 2)) / 2
    for four in (1, -1):                                    # each four turned around by itself
        idx = [i for i in range(8) if chi[i] == four]; mean = sum(out[i] for i in idx) / 4
        for i in idx:
            out[i] = 2 * mean - out[i]
    new = np.empty_like(out)
    for i, e in enumerate(STEPS):                           # counted from the other end
        new[i] = other_end(out[REV[i]], e)
    return (new, amount) if want_amounts else new


def Vk(k, U):
    q0, qA, qK = angles(U); A = np.zeros((8, 8), complex)
    for i, e in enumerate(STEPS):
        A[i, REV[i]] = np.exp(1j * (k @ np.array(e)))
    X = np.diag(chi).astype(complex); G = np.zeros((8, 8))
    for i in range(8):
        for j in range(8):
            if chi[i] == chi[j]:
                G[i, j] = 0.5
    G -= np.eye(8)
    return A @ G @ (q0 * np.eye(8) - 1j * qA * A + qK * X @ A)


def law(k, U):
    q0, qA, qK = angles(U); k = np.atleast_2d(k); c = np.cos(k).prod(axis=1); s = np.sin(k).prod(axis=1)
    return np.arcsin(np.sqrt((q0 ** 2) * (1 - c * c - s * s) + qA ** 2))


def packet(U, width=4.0):
    """a packet at rest from the travelling waves with the phase near +E"""
    kk = 2 * np.pi * np.fft.fftfreq(N); phik = np.zeros((8, N, N, N), complex); wts = np.zeros((N, N, N)); ref = np.ones(8) + 0.3 * chi + 0.2 * E8[:, 0]
    for a in range(N):
        for b in range(N):
            for c in range(N):
                k = np.array([kk[a], kk[b], kk[c]]); g = np.exp(-(k @ k) * width ** 2)
                if g < 1e-12:
                    continue
                ev, vec = np.linalg.eig(Vk(k, U)); E = law(k, U)[0]; sel = np.abs(np.angle(ev * np.exp(1j * E))) < 1e-6
                if not sel.any():
                    continue
                B = vec[:, sel]; Qb, _ = np.linalg.qr(B); v = Qb @ (Qb.conj().T @ ref)
                phik[:, a, b, c] = g * v; wts[a, b, c] = g * g * (np.abs(v) ** 2).sum()
    phi = np.fft.ifftn(phik, axes=(1, 2, 3)); nrm = np.sqrt((np.abs(phi) ** 2).sum()); return phi / nrm, wts / wts.sum(), kk


rng = np.random.default_rng(41)
# check of the step against the 8 x 8 matrix on a plane wave
k = 2 * np.pi * np.array([3, -2, 5]) / N; x = np.stack(np.meshgrid(np.arange(N), np.arange(N), np.arange(N), indexing="ij")); pw = np.exp(1j * (k[0] * x[0] + k[1] * x[1] + k[2] * x[2]))
v = rng.standard_normal(8) + 1j * rng.standard_normal(8); phi = v[:, None, None, None] * pw; out = step(phi, np.full((N, N, N), 0.02))
OUT["plane_wave"] = float(np.abs(out[:, 0, 0, 0] - Vk(k, 0.02) @ v).max()); print("the step on the lattice against the 8 x 8 matrix on a plane wave: %.1e" % OUT["plane_wave"])
# L1
phi = rng.standard_normal((8, N, N, N)) + 1j * rng.standard_normal((8, N, N, N)); phi /= np.sqrt((np.abs(phi) ** 2).sum()); Ur = rng.uniform(0.01, 0.05, (N, N, N))
for _ in range(5):
    phi = step(phi, Ur)
OUT["L1"] = float(abs((np.abs(phi) ** 2).sum() - 1)); print("L1: sum of squares after 5 steps in a random field: off by %.1e" % OUT["L1"])
# L2, L3
for U0 in (0.02, 1e-3, 1e-5):
    U = np.full((N, N, N), U0); phi, wts, kk = packet(U0)
    K = np.stack(np.meshgrid(kk, kk, kk, indexing="ij"), -1).reshape(-1, 3); w = wts.reshape(-1); h = 1e-6 * max(U0, 1e-4)
    E_av = float(law(K, U0) @ w); forced = float(-(law(K, U0 + h) - law(K, U0 - h)) / (2 * h) @ w)
    tot = []; site = []; phase = []; neg = []; c0 = N // 2
    xs = (np.arange(N) + N // 2) % N - N // 2; ctr = (0, 0, 0); off = (4, 0, 0); off2 = (2, 2, 2)
    for t in range(40):
        new, am = step(phi, U, True); rho = (np.abs(phi) ** 2).sum(axis=0)
        tot.append(am.sum()); phase.append(-np.angle((np.conj(phi) * new).sum())); neg.append(-am[am < 0].sum() / am.sum())
        site.append([am[p] / rho[p] for p in (ctr, off, off2)]); phi = new
    tot = np.array(tot); site = np.array(site)
    r = dict(U=U0, forced=forced, total_mean=float(tot.mean()), total_swing=float(np.ptp(tot)), phase=float(np.mean(phase)), law=E_av,
             site_mean=[float(x) for x in site.mean(axis=0)], site_swing=[float(x) for x in np.ptp(site, axis=0)], negative_share=float(np.max(neg)))
    OUT[f"U{U0}"] = r
    print("uniform field %g: forced amount (law, averaged over the packet) %.6f; written per step %.6f (swing %.1e); phase per step %.8f, law %.8f" %
          (U0, forced, r["total_mean"], r["total_swing"], r["phase"], E_av))
    print("    amount over weight at the centre, 4 sites along an axis, (2,2,2): mean %.4f %.4f %.4f; swing over 40 steps %.1e %.1e %.1e; share of negative amounts %.1e" %
          (*r["site_mean"], *r["site_swing"], r["negative_share"]))
json.dump(OUT, open(os.path.join(HERE, "res_lattice.json"), "w"), indent=1)
