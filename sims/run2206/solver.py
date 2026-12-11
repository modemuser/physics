"""run2206 solver: control B (run 2185's four-component step, m = pi/4) bound in a spherical well, no-pair projection on
the positive-energy spin-1/2 band, solved in partial waves on a momentum grid (Nystrom, Gauss-Legendre on 0 < k < qc).

    H = P [ (w(k) - m) + Sigma(r) (upper) + Delta(r) (lower) ] P

Free spinor of the step, partial wave kappa (l upper, lbar = 2j - l lower): (a(k) j_l(kr), b(k) j_lbar(kr)) with
a^2 = (1 + <X>)/2, b^2 = (1 - <X>)/2, <X>(k) and w(k) the direction averages of the step's own band (computed here from
run 2185's model_B, imported read-only). The phase of the lower component is constant (cos m = sin m), so it cancels.
Sigma = V + S = -(g_s - g_v) f + V_C, Delta = V - S = (g_s + g_v) f + V_C.
"""
import math, os, importlib.util
import numpy as np
from scipy.special import spherical_jn

HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(os.path.dirname(HERE))
M_STEP = math.pi / 4
ALPHA_FS = 1 / 137.035999


def free_tables(qc=0.8, nk=400, ndir=600):
    s = importlib.util.spec_from_file_location("r2185", os.path.join(ROOT, "sims/run2187/run2185_copy.py"))
    r = importlib.util.module_from_spec(s); s.loader.exec_module(r)
    MB = r.model_B(); X = MB["X"]
    rng = np.random.default_rng(0); d = rng.normal(size=(ndir, 3)); d /= np.linalg.norm(d, axis=1)[:, None]
    ks = np.linspace(0, qc * 1.02, nk); W = np.zeros(nk); XX = np.ones(nk)
    for i, k in enumerate(ks):
        if k == 0: continue
        U = MB["U"](k * d, M_STEP); Uh = np.conj(np.swapaxes(U, 1, 2)); Hh = (U + Uh) / 2 + 0.7 * (U - Uh) / 2j
        _, V = np.linalg.eigh(Hh); lam = np.einsum("mia,mij,mja->ma", V.conj(), U, V); E = -np.angle(lam)
        o = np.argsort(E, 1); E = np.take_along_axis(E, o, 1); V = np.take_along_axis(V, o[:, None, :], 2)
        B = V[:, :, 2:4]
        W[i] = E[:, 2:4].mean() - M_STEP
        XX[i] = np.real(np.einsum("mca,cd,mda->m", B.conj(), X, B)).mean() / 2
    return ks, W, XX


class Solver:
    def __init__(s, qc=0.8, nk=72, lmax=13, tables=None):
        s.qc, s.nk, s.lmax = qc, nk, lmax
        ks, W, XX = tables if tables is not None else free_tables(qc)
        x, w = np.polynomial.legendre.leggauss(nk)
        s.k = (x + 1) * qc / 2; s.wk = w * qc / 2
        s.T = np.interp(s.k, ks, W); X = np.interp(s.k, ks, XX)
        s.a = np.sqrt((1 + X) / 2); s.b = np.sqrt(np.clip((1 - X) / 2, 0, None))
        s.sq = np.sqrt(s.wk) * s.k * math.sqrt(2 / math.pi)

    def setup_r(s, rmax, nr):
        xr, wr = np.polynomial.legendre.leggauss(nr)
        s.r = (xr + 1) * rmax / 2; s.wr = wr * rmax / 2
        kr = np.outer(s.k, s.r)
        s.J = [spherical_jn(l, kr) for l in range(s.lmax + 2)]

    def levels(s, Sig, Dlt, emax=None):
        """Sig, Dlt on s.r. Returns list of (E, l, j2, n) for every eigenvalue (bound and pseudo-continuum), and the free ones."""
        out, free = [], []
        wS = Sig * s.r ** 2 * s.wr; wD = Dlt * s.r ** 2 * s.wr
        for l in range(s.lmax + 1):
            for j2 in ((2 * l + 1, 2 * l - 1) if l > 0 else (1,)):
                lb = l + 1 if j2 == 2 * l + 1 else l - 1
                Ju, Jl = s.J[l], s.J[lb]
                Vu = (Ju * wS) @ Ju.T; Vl = (Jl * wD) @ Jl.T
                H = np.diag(s.T) + np.outer(s.sq * s.a, s.sq * s.a) * Vu + np.outer(s.sq * s.b, s.sq * s.b) * Vl
                e = np.linalg.eigvalsh(H)
                for n, E in enumerate(e):
                    if emax is None or E < emax: out.append((E, l, j2, n))
                for E in s.T:
                    if emax is None or E < emax: free.append((E, l, j2))
        return out, free


def well(r, A, D=0.10, rv=0.8, r0=24 / 100 ** (1 / 3), a=2.4, Zc=0, iso=0.0):
    R = r0 * A ** (1 / 3)
    f = 1 / (1 + np.exp(np.clip((r - R) / a, -700, 700)))
    f0 = 1 / (1 + math.exp(-R / a))
    Dq = D * (1 + iso)
    gs = Dq / ((1 - rv) * f0); gv = rv * gs
    Sig = -(gs - gv) * f; Dlt = (gs + gv) * f
    if Zc:
        VC = np.where(r < R, Zc * ALPHA_FS / (2 * R) * (3 - (r / R) ** 2), Zc * ALPHA_FS / np.maximum(r, 1e-9))
        Sig = Sig + VC; Dlt = Dlt + VC
    return Sig, Dlt
