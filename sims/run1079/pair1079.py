"""Run 1079: the adopted step and the step with the pair, in one code (see lab_notes.md)."""
import math, os, sys
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, "..", "run1023"))
_argv = sys.argv; sys.argv = [sys.argv[0]]
import adopted1023 as A
sys.argv = _argv
J = A.J; I2 = np.eye(2); SIG = (J.SX, J.SY, J.SZ)
ty = lambda P, M: 2 * np.imag(np.conj(P[0]) * M[0] + np.conj(P[1]) * M[1])
moved3 = J.moved
moved1 = lambda P, M: (J.shift(P, 0, 1), J.shift(M, 0, -1))


class Step:
    def __init__(self, kind, axis=(0, 0, 1), moved=moved3):
        self.kind = kind; self.n = np.array(axis, float) / np.linalg.norm(axis); self.moved = moved
        self.sn = sum(self.n[i] * SIG[i] for i in range(3))

    def sdot(self, a):
        n = self.n
        return np.stack([n[2] * a[0] + (n[0] - 1j * n[1]) * a[1], (n[0] + 1j * n[1]) * a[0] - n[2] * a[1]])

    def step(self, P, M, V, m, sg, amount=True):
        if self.kind == "adopted":
            if self.moved is moved3:
                return A.step3(P, M, V, m, sg, amount)
            u = V / 2; mu = m * (1 + u) ** 2; c = np.minimum(A.cl(V), 1.0); sn = np.sqrt(1 - c * c)
            P, M = self.moved(P, M); o1 = ty(P, M); P, M = J.flip(P, M, mu / 2)
            od = 2 * np.real(np.conj(P[0]) * M[0] + np.conj(P[1]) * M[1])
            P, M = c * P - 1j * sg * sn * M, c * M - 1j * sg * sn * P
            o2 = ty(P, M); P, M = J.flip(P, M, mu / 2)
            return P, M, -m * (1 + u) * (o1 + o2) / 2 + sg * A.dcl(V) * od / sn
        u = V / 2; mu = m * (1 - u) / (1 + u); c = np.minimum(A.cl(V), 1.0); sn = np.sqrt(1 - c * c)
        cA, sA = 2 * c * c - 1, 2 * c * sn
        P, M = self.moved(P, M); o1 = ty(P, M); P, M = J.flip(P, M, mu / 2)
        ap, am = (P - 1j * M) * J.R2, (P + 1j * M) * J.R2; sa = self.sdot(ap)
        g = np.real(np.conj(ap[0]) * sa[0] + np.conj(ap[1]) * sa[1])
        ap = cA * ap - 1j * sg * sA * sa
        P, M = (ap + am) * J.R2, 1j * (ap - am) * J.R2
        o2 = ty(P, M); P, M = J.flip(P, M, mu / 2)
        if not amount:
            return P, M, None
        self.parts = (m / (1 + u) ** 2 * (o1 + o2) / 2, 2 * sg * A.dcl(V) * g / sn)
        return P, M, self.parts[0] + self.parts[1]

    def E_law(self, p, m, U):
        if self.kind == "adopted":
            return A.E_law(p, m, U)
        n, l = A.NL(U); r = A.r_of(p); c = np.minimum(n / l, 1.0)
        return np.arcsin(np.sqrt(np.clip(np.sin(m * n) ** 2 * r * r + c * c * (1 - r * r), 0, 1)))

    def W(self, p, m, U, sg):
        if self.kind == "adopted":
            return A.W3(p, m, U, sg)
        n, l = A.NL(U); mu = m * n; c = min(1.0, n / l); Aang = 2 * math.acos(c)
        w = J.Wsym(p); Z = np.zeros((2, 2)); move = np.block([[w, Z], [Z, w.conj().T]])
        mh = np.kron(np.array([[math.cos(mu / 2), -math.sin(mu / 2)], [math.sin(mu / 2), math.cos(mu / 2)]]), I2)
        Pp = np.kron(np.array([[1, -1j], [1j, 1]]) / 2, I2)
        Rt = np.eye(4) + Pp @ np.kron(I2, math.cos(Aang) * I2 - 1j * sg * math.sin(Aang) * self.sn - I2)
        return mh @ Rt @ mh @ move

    def spinor(self, p, m, U):
        """the part of (1,0,0,0) with positive energy"""
        w, v = np.linalg.eig(self.W(p, m, U, -1) @ self.W(p, m, U, +1)); E = -np.angle(w) / 2
        e0 = np.array([1, 0, 0, 0], complex); c = np.linalg.solve(v, e0); u = v[:, E > 0] @ c[E > 0]
        return u / np.linalg.norm(u), float(E[E > 0].mean())

    def project(self, P, M, m, U):
        N = P.shape[1]; V0 = np.full(P.shape[1:], float(U))
        P1, M1, _ = self.step(P, M, V0, m, +1, False); P2, M2, _ = self.step(P1, M1, V0, m, -1, False)
        KK = np.stack(np.meshgrid(J.KF, J.KF, J.KF, indexing="ij"), axis=-1); E2 = 2 * self.E_law(KK, m, U)
        den = -2j * np.sin(E2); ok = np.abs(den) > 1e-9; fac = np.where(ok, 1 / np.where(ok, den, 1), 0); ph = np.exp(1j * E2)
        out = [np.stack([np.fft.ifftn((np.fft.fftn(B0[k]) - ph * np.fft.fftn(A0[k])) * fac) for k in range(2)]) for A0, B0 in ((P, P2), (M, M2))]
        nrm = math.sqrt(float((abs(out[0]) ** 2).sum() + (abs(out[1]) ** 2).sum()))
        return out[0] / nrm, out[1] / nrm


if __name__ == "__main__":      # T0: single waves and the forced amount
    rng = np.random.default_rng(0); N = J.N; worst = 0.0; split = 0.0
    for ax in ((0, 0, 1), (1, 0, 0), (1, 1, 1)):
        S = Step("pair", ax)
        for _ in range(100):
            p = rng.uniform(-math.pi, math.pi, 3); m = rng.uniform(0.05, 1.2); U = rng.uniform(0.001, 0.3)
            E = np.sort(-np.angle(np.linalg.eigvals(S.W(p, m, U, -1) @ S.W(p, m, U, +1))) / 2)[2:]
            worst = max(worst, abs(E.mean() - float(S.E_law(p, m, U)))); split = max(split, E[1] - E[0])
    print("T0a. 300 waves, three axes: phase per step against the law, at most %.1e; the two spin states differ by at most %.1e" % (worst, split))
    for ax in ((0, 0, 1), (1, 0, 0), (1, 1, 1)):
        for kind in ("adopted", "pair"):
            S = Step(kind, ax); m, U0 = 0.3, 0.02; n = np.array([3, 2, 1]); p = 2 * np.pi * n / N
            u, E = S.spinor(p, m, U0); g = np.exp(1j * (p[0] * J.GX + p[1] * J.GY + p[2] * J.GZ)); P = np.stack([u[0] * g, u[1] * g]); M = np.stack([u[2] * g, u[3] * g])
            P, M = P / math.sqrt(N ** 3), M / math.sqrt(N ** 3); V0 = np.full((N,) * 3, U0); tot = []; ov = []
            for t in range(2):
                Pn, Mn, s = S.step(P, M, V0, m, +1 if t == 0 else -1); tot.append(float(s.sum())); P, M = Pn, Mn
            h = 1e-6; f = -(float(S.E_law(p, m, U0 + h)) - float(S.E_law(p, m, U0 - h))) / (2 * h)
            print("T0b. %s, axis %s: a wave on the lattice writes %.6f and %.6f at the two steps, mean %.6f; forced amount of the law %.6f; least and largest at a site (x N^3): %+.4f %+.4f"
                  % (kind, ax, tot[0], tot[1], sum(tot) / 2, f, s.min() * N ** 3, s.max() * N ** 3), flush=True)

