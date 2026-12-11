"""Run 1323: knots under the order of the thirds.

(c) The fall of two masses in a weak clock field, the map's walk (xyz every tick) against the palindromic
walk (xyz then zyx), theta = 0, split step: the move in momentum space, the flip in place.
Also by sympy: k^2 and k^3 coefficients of E with mass for both walks along three directions.
"""
import json, math
import numpy as np
import sympy as sp

AX = {"x": 0, "y": 1, "z": 2}


def Lmat(a, b, c, d):  # quaternion -> 2x2 complex, arrays allowed
    return np.stack([np.stack([a + 1j * b, c + 1j * d], -1), np.stack([-c + 1j * d, a - 1j * b], -1)], -2)


def q_axis(ax, k):
    t = k[ax]
    comp = [np.cos(t), np.zeros_like(t), np.zeros_like(t), np.zeros_like(t)]
    comp[1 + ax] = -np.sin(t)
    return comp


def qmul(a, b):
    a0, a1, a2, a3 = a; b0, b1, b2, b3 = b
    return [a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3, a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
            a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1, a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0]


def wq(order, k):
    q = q_axis(AX[order[0]], k)
    for c in order[1:]:
        q = qmul(q, q_axis(AX[c], k))
    return q


def move_mats(order, k):
    w = wq(order, k)
    wb = [w[0], -w[1], -w[2], -w[3]]
    return Lmat(*w), Lmat(*wb)  # (..., 2, 2)


def run_fall(pattern, m, Lsz=96, g=0.002, s=6.0, ticks=40):
    n = np.arange(Lsz) - Lsz // 2
    kk = 2 * np.pi * np.fft.fftfreq(Lsz)
    K = np.meshgrid(kk, kk, kk, indexing="ij")
    Z = np.meshgrid(n, n, n, indexing="ij")[2].astype(float)
    N = 1 - g * (Lsz / (2 * np.pi)) * np.sin(2 * np.pi * Z / Lsz)
    mu = m * N
    cm, sm = np.cos(mu), np.sin(mu)
    mats = {o: move_mats(o, K) for o in set(pattern)}

    def move(psi, o):  # psi: (4, L, L, L) position
        ph = np.fft.fftn(psi, axes=(1, 2, 3))
        A, B = mats[o]
        h1 = np.einsum("...ij,j...->i...", A, ph[0:2])
        h2 = np.einsum("...ij,j...->i...", B, ph[2:4])
        return np.fft.ifftn(np.concatenate([h1, h2]), axes=(1, 2, 3))

    def flip(psi):
        return np.concatenate([cm * psi[0:2] - sm * psi[2:4], sm * psi[0:2] + cm * psi[2:4]])

    # free period matrix at mass m (N = 1), for the projector on positive E
    T = len(pattern)
    U = np.broadcast_to(np.eye(4, dtype=complex), K[0].shape + (4, 4)).copy()
    c0, s0 = math.cos(m), math.sin(m)
    for o in pattern:
        A, B = mats[o]
        S = np.zeros(K[0].shape + (4, 4), dtype=complex)
        S[..., 0:2, 0:2] = c0 * A; S[..., 0:2, 2:4] = -s0 * B
        S[..., 2:4, 0:2] = s0 * A; S[..., 2:4, 2:4] = c0 * B
        U = S @ U
    D = U - np.conj(np.swapaxes(U, -1, -2))
    tr = np.real(np.trace(U, axis1=-2, axis2=-1)) / 4  # cos(T E)
    sinTE = np.sqrt(np.clip(1 - tr**2, 1e-30, None))
    P = 0.5 * (np.eye(4) + D / (2j * sinTE[..., None, None]))
    R2 = Z**2 + np.meshgrid(n, n, n, indexing="ij")[0] ** 2 + np.meshgrid(n, n, n, indexing="ij")[1] ** 2
    psi0 = np.zeros((4,) + Z.shape, dtype=complex)
    psi0[0] = np.exp(-R2 / (4 * s * s))
    ph = np.fft.fftn(psi0, axes=(1, 2, 3))
    ph = np.einsum("...ij,j...->i...", P, ph)
    psi = np.fft.ifftn(ph, axes=(1, 2, 3))
    psi /= np.sqrt((np.abs(psi) ** 2).sum())
    zs, cosav = [], []
    for t in range(ticks + 1):
        rho = (np.abs(psi) ** 2).sum(0)
        zs.append(float((rho * Z).sum()))
        cosav.append(float((rho * np.cos(2 * np.pi * Z / Lsz)).sum()))
        if t < ticks:
            psi = flip(move(psi, pattern[t % T]))
    zs = np.array(zs); cosav = np.array(cosav)
    # the law averaged over the packet: a(t) = g * m cot m * <cos>
    a_pred = g * m / math.tan(m) * cosav
    zp = np.zeros_like(zs); v = 0.0; zp[0] = zs[0]
    for t in range(ticks):
        # leapfrog-like: z(t+1) = z(t) + v + a/2 ; v += a
        zp[t + 1] = zp[t] + v + 0.5 * a_pred[t]
        v += a_pred[t]
    tt = np.arange(ticks + 1)
    fit = np.polyfit(tt, zs, 2)
    return {"z": zs.tolist(), "fall_measured": float(zs[-1] - zs[0]), "fall_law_avg": float(zp[-1] - zp[0]),
            "fit_acc": float(2 * fit[0]), "fit_v0": float(fit[1]), "norm_end": float((np.abs(psi) ** 2).sum()),
            "cos_avg_start_end": [float(cosav[0]), float(cosav[-1])]}


def k_coeffs():
    k, mu = sp.symbols("k mu", positive=True)
    out = {}
    dirs = {"axis": (1, 0, 0), "face": (1, 1, 0), "body+": (1, 1, 1), "body-": (-1, -1, -1)}
    for name, d in dirs.items():
        nd = sp.sqrt(sum(c * c for c in d))
        p = [k * c / nd for c in d]

        def qq(ax):
            comp = [sp.cos(p[ax]), 0, 0, 0]; comp[1 + ax] = -sp.sin(p[ax]); return comp

        def qm(a, b):
            a0, a1, a2, a3 = a; b0, b1, b2, b3 = b
            return [a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3, a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
                    a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1, a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0]
        w1 = qm(qm(qq(0), qq(1)), qq(2))  # xyz
        w2 = qm(qm(qq(2), qq(1)), qq(0))  # zyx
        r = w1[0]
        # map's walk, theta = 0: cos E = cos mu * r
        Emap = sp.acos(sp.cos(mu) * r)
        # palindrome, theta = 0: sin^2 E = sin^2 mu + cos^2 mu D1 - sin^2 mu D2
        R1 = qm(w2, w1)[0]
        w2b = [w2[0], -w2[1], -w2[2], -w2[3]]
        R2 = qm(w2b, w1)[0]
        D1 = (1 - R1) / 2; D2 = (1 - R2) / 2
        Epal = sp.asin(sp.sqrt(sp.sin(mu) ** 2 + sp.cos(mu) ** 2 * D1 - sp.sin(mu) ** 2 * D2))
        row = {}
        for lab, E in (("map", Emap), ("palindrome", Epal)):
            ser = sp.series(E, k, 0, 4).removeO()
            row[lab] = {n: str(sp.simplify(ser.coeff(k, n))) for n in range(0, 4)}
        out[name] = row
    return out


if __name__ == "__main__":
    res = {}
    res["k_coefficients_theta0"] = k_coeffs()
    print(json.dumps(res["k_coefficients_theta0"], indent=1), flush=True)
    res["fall"] = {}
    for m in (0.4, 0.8):
        for name, pat in (("map xyz", ["xyz"]), ("palindrome xyz,zyx", ["xyz", "zyx"])):
            r = run_fall(pat, m)
            res["fall"][f"{name} m={m}"] = r
            print(name, m, {k_: v for k_, v in r.items() if k_ != "z"}, flush=True)
    f = res["fall"]
    for name in ("map xyz", "palindrome xyz,zyx"):
        a4, a8 = f[f"{name} m=0.4"]["fall_measured"], f[f"{name} m=0.8"]["fall_measured"]
        l4, l8 = f[f"{name} m=0.4"]["fall_law_avg"], f[f"{name} m=0.8"]["fall_law_avg"]
        res[f"ratio_{name}"] = {"measured": a8 / a4, "law_avg": l8 / l4,
                                "m_cot_m_ratio": (0.8 / math.tan(0.8)) / (0.4 / math.tan(0.4))}
        print(name, res[f"ratio_{name}"])
    for m in (0.4, 0.8):
        a, b = f[f"map xyz m={m}"]["fall_measured"], f[f"palindrome xyz,zyx m={m}"]["fall_measured"]
        res[f"walks_relative_difference_m={m}"] = (b - a) / a
        print("walks differ", m, (b - a) / a)
    json.dump(res, open(__file__.replace("run.py", "results.json"), "w"), indent=1)
