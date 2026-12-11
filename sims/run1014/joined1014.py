"""Run 1014: the walk of Dirac3.lean joined to the rule in time for the field, in three dimensions.
usage: joined1014.py clock | ruler"""
import json, math, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
N = 128
R2 = 1 / math.sqrt(2)
SX = np.array([[0, 1], [1, 0]], complex); SY = np.array([[0, -1j], [1j, 0]], complex); SZ = np.array([[1, 0], [0, -1]], complex)
GX, GY, GZ = np.meshgrid(np.arange(N), np.arange(N), np.arange(N), indexing="ij")
KF = 2 * np.pi * np.fft.fftfreq(N)


def shift(psi, axis, sign):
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


def moved(P, M):
    return shift(shift(shift(P, 2, 1), 1, 1), 0, 1), shift(shift(shift(M, 0, -1), 1, -1), 2, -1)


def flip(P, M, ang):
    c, s = np.cos(ang), np.sin(ang)
    return c * P - s * M, s * P + c * M


def step(P, M, ang):
    return flip(*moved(P, M), ang)


def Wsym(p):
    def e(sig, q): return math.cos(q) * np.eye(2) - 1j * math.sin(q) * sig
    return e(SX, p[0]) @ e(SY, p[1]) @ e(SZ, p[2])


def spinor(p, mu, th):
    def ss(a):
        W = Wsym(p); Z = np.zeros((2, 2))
        D = np.block([[W, Z], [Z, W.conj().T]])
        Rm = np.block([[math.cos(a) * np.eye(2), -math.sin(a) * np.eye(2)], [math.sin(a) * np.eye(2), math.cos(a) * np.eye(2)]])
        return Rm @ D
    w, v = np.linalg.eig(ss(mu - th) @ ss(mu + th))
    k = int(np.argmin(np.angle(w)))
    return v[:, k] / np.linalg.norm(v[:, k])


def project(P, M, mu, th):
    P2, M2 = step(*step(P, M, mu + th), mu - th)
    KX, KY, KZ = np.meshgrid(KF, KF, KF, indexing="ij")
    r = np.cos(KX) * np.cos(KY) * np.cos(KZ) - np.sin(KX) * np.sin(KY) * np.sin(KZ)
    E2 = 2 * np.arcsin(np.sqrt(np.clip(math.sin(mu) ** 2 * r * r + math.cos(th) ** 2 * (1 - r * r), 0, 1)))
    den = -2j * np.sin(E2); ok = np.abs(den) > 1e-9
    fac = np.where(ok, 1 / np.where(ok, den, 1), 0); ph = np.exp(1j * E2)
    out = []
    for A, B in ((P, P2), (M, M2)):
        out.append(np.stack([np.fft.ifftn((np.fft.fftn(B[s]) - ph * np.fft.fftn(A[s])) * fac) for s in range(2)]))
    n = math.sqrt(float((abs(out[0]) ** 2).sum() + (abs(out[1]) ** 2).sum()))
    return out[0] / n, out[1] / n


def packet(centre, width, u):
    g = np.exp(-(((GX - centre[0]) ** 2 + (GY - centre[1]) ** 2 + (GZ - centre[2]) ** 2) / (4 * width ** 2))).astype(complex)
    return np.stack([u[0] * g, u[1] * g]), np.stack([u[2] * g, u[3] * g])


def mean_momentum(P, M):
    tot = np.zeros(3); w = 0.0
    for F in (P[0], P[1], M[0], M[1]):
        a = np.abs(np.fft.fftn(F)) ** 2
        w += float(a.sum())
        tot += np.array([float((a.sum(axis=(1, 2)) * KF).sum()), float((a.sum(axis=(0, 2)) * KF).sum()), float((a.sum(axis=(0, 1)) * KF).sum())])
    return tot / w


def avg8(f):
    for ax in range(3):
        f = 0.5 * (np.roll(f, 1, axis=ax) + np.roll(f, -1, axis=ax))
    return f


def written(P, M, U, m, rule, ruler, sg=1):
    rho = (abs(P) ** 2).sum(axis=0) + (abs(M) ** 2).sum(axis=0)
    u = U / 2
    if rule == "absorber":
        return m * rho * (1 - u)
    if rule == "plain":
        return m * rho
    ov = 2 * np.imag(np.conj(P[0]) * M[0] + np.conj(P[1]) * M[1])
    if rule == "exact":
        c = np.minimum((1 - u) / (1 + u) ** 3, 1 - 1e-12)
        dth = -((u - 2) / (1 + u) ** 4) / np.sqrt(1 - c ** 2) if ruler else 0.0
        return (m / (1 + u) ** 2 - sg * dth) * ov          # minus d(angle)/dU times the overlap, this step's angle
    s = m * ov / (1 + u) ** 2
    if ruler:
        cross = np.zeros_like(rho)
        for ax, sig in ((0, SX), (1, SY), (2, SZ)):
            ph = np.angle(sum(np.conj(F) * np.roll(F, -1, axis=ax) for F in (P[0], P[1], M[0], M[1])))
            def cur(F):
                G0 = sig[0, 0] * F[0] + sig[0, 1] * F[1]; G1 = sig[1, 0] * F[0] + sig[1, 1] * F[1]
                return np.real(np.conj(F[0]) * G0 + np.conj(F[1]) * G1)
            cross += ph * (cur(P) - cur(M))
        s = s + (2 - u) / ((1 + u) * (1 - u)) * cross
    return s


def run(case, rule, g=3.0, masses=(0.3, 0.6), t_end=90):
    ruler = case == "ruler"
    U0 = 0.02 if ruler else 0.0
    th0 = math.acos((1 - U0 / 2) / (1 + U0 / 2) ** 3) if ruler else 0.0
    cA = (N / 2 - 15.0, N / 2, N / 2); cB = (N / 2 + 15.0, N / 2, N / 2)
    bodies = []
    for m, c in zip(masses, (cA, cB)):
        mu0 = m * (1 - U0 / 2) / (1 + U0 / 2)
        bodies.append(list(project(*packet(c, 7.0, spinor((0.0, 0.0, 0.0), mu0, th0)), mu0, th0)))
    Told = np.full((N, N, N), 1 - U0 / 2); Tcur = Told.copy(); rec = []
    for t in range(t_end + 1):
        U = 2 - 2 * Tcur; uu = U / 2
        th = np.arccos(np.minimum((1 - uu) / (1 + uu) ** 3, 1.0)) if ruler else 0.0
        s = np.zeros((N, N, N)); new = []
        for (P, M), m in zip(bodies, masses):
            ang = m * (1 - uu) / (1 + uu) + (th if t % 2 == 0 else -th)
            Pm, Mm = moved(P, M)
            s += written(Pm, Mm, U, m, rule, ruler, 1 if t % 2 == 0 else -1)   # read between the move and the flip
            new.append(list(flip(Pm, Mm, ang)))
        Tnew = 2 * avg8(Tcur) - Told - g * s
        if t % 10 == 0:
            Ut = -(Tnew - Told)
            Uk = np.fft.fftn(2 - 2 * Tcur)                    # gradient of U from its Fourier transform
            Pf = []
            for ax in range(3):
                shape = [1, 1, 1]; shape[ax] = N
                Ux = np.real(np.fft.ifftn(1j * KF.reshape(shape) * Uk))
                Pf.append(-float((Ut * Ux).sum()) / (2 * g))
            Pa = mean_momentum(*bodies[0]); Pb = mean_momentum(*bodies[1])
            # the same count at the half step t + 1/2: field momentum from U(t+1) - U(t), bodies as the mean of t and t+1
            Uh = np.fft.fftn(2 - Tcur - Tnew); Uth = -2 * (Tnew - Tcur); Pfh = []
            for ax in range(3):
                shape = [1, 1, 1]; shape[ax] = N
                Pfh.append(-float((Uth * np.real(np.fft.ifftn(1j * KF.reshape(shape) * Uh))).sum()) / (2 * g))
            Pah = (Pa + mean_momentum(*new[0])) / 2; Pbh = (Pb + mean_momentum(*new[1])) / 2
            i0 = (int(cA[0]), N // 2, N // 2)
            rec.append(dict(t=t, PA=Pa.tolist(), PB=Pb.tolist(), Pf=Pf, Ptot=(Pa + Pb + np.array(Pf)).tolist(),
                            Ptot_half=(Pah + Pbh + np.array(Pfh)).tolist(), Pf_half=Pfh,
                            U_A=float(U[i0]), U_mid=float(U[N // 2, N // 2, N // 2]), written=float(s.sum()), Umin=float(U.min())))
            r = rec[-1]
            print(f"{case} {rule:8s} t = {t:3d}: P_A x {r['PA'][0]:+.5e}, P_B x {r['PB'][0]:+.5e}, field x {Pf[0]:+.5e}, total x {r['Ptot'][0]:+.3e}; "
                  f"U at A {r['U_A']:.4f}, midway {r['U_mid']:.4f}; written {r['written']:.4f}", flush=True)
        bodies = new; Told, Tcur = Tcur, Tnew
    return rec


if __name__ == "__main__":
    case = sys.argv[1]; rules = sys.argv[2:] or ["forced", "absorber", "plain"]
    OUT = {}
    for rule in rules:
        t0 = time.time()
        rec = run(case, rule)
        OUT[rule] = rec
        gain = max(abs(rec[-1]["PA"][0] - rec[0]["PA"][0]), abs(rec[-1]["PB"][0] - rec[0]["PB"][0]))
        drift = max(abs(r["Ptot"][0] - rec[0]["Ptot"][0]) for r in rec)
        dh = max(abs(r["Ptot_half"][0] - rec[0]["Ptot_half"][0]) for r in rec)
        print(f"== {case} {rule}: gain {gain:.3e}; largest change of the total / gain = {drift / gain:.2e}; at the end {abs(rec[-1]['Ptot'][0] - rec[0]['Ptot'][0]) / gain:.2e}; "
              f"counted at half steps: largest {dh / gain:.2e}, at the end {abs(rec[-1]['Ptot_half'][0] - rec[0]['Ptot_half'][0]) / gain:.2e}   [{time.time() - t0:.0f} s]", flush=True)
    json.dump(OUT, open(os.path.join(HERE, f"res_{case}.json"), "w"))
