"""Run 2230: shared pieces. The atom of CRY-1569 (run 1933), rebuilt:
H = [omega(k) - m] - g K  on the body-centred net (sites x = y = z mod 2 of Z^3), cos omega = cos m cx cy cz.

kinf_table(): the infinite-net kernel K = (-Delta_net)^-1 delta, Delta_net with symbol -2(1 - cx cy cz), from a periodic
  256^3 box with the background fitted out (run 1933's method; fit basis r^2, 1 and the cubic harmonic x^4+y^4+z^4-3r^4/5
  of the periodic images), tabulated for 0 <= x, y, z <= 56; 1/(pi r) beyond (CRY-1204).
Setup: the full periodic box (as run 1933), used in part 1.
Sector: the same operator on one parity sector of the three mirrors x -> -x, y -> -y, z -> -z (CRY-1706), on the
  octant 0..L/2 with DCT-I (even) / DST-I (odd) along each axis: exact for states of that sector, 8 times less memory.
"""
import os, math
import numpy as np
import scipy.fft as sfft

HERE = os.path.dirname(os.path.abspath(__file__))
G0 = math.gamma(0.25) ** 4 / (4 * math.pi ** 3)
NTAB = 57

_K = {}
def kinf_table(L2=256):
    if "k" in _K:
        return _K["k"]
    fn = os.path.join(HERE, "kinf.npz")
    if os.path.exists(fn):
        d = np.load(fn)
        _K["k"] = (d["K"], dict(zip(d["info_k"], d["info_v"])))
        return _K["k"]
    q = 2 * np.pi * np.fft.fftfreq(L2).astype(np.float64)
    qh = 2 * np.pi * np.fft.rfftfreq(L2)
    lam = 1 - np.cos(q)[:, None, None] * np.cos(q)[None, :, None] * np.cos(qh)[None, None, :]
    mk = lam > 1e-12
    lam[mk] = 1 / (2 * lam[mk]); lam[~mk] = 0
    K = np.fft.irfftn(lam, s=(L2, L2, L2), axes=(0, 1, 2))
    del lam, mk
    n = NTAB
    Ks = K[:n, :n, :n].copy(); del K
    X, Y, Z = np.indices((n, n, n)).astype(float)
    sub = (X % 2 == Y % 2) & (Y % 2 == Z % 2)
    R = np.sqrt(X ** 2 + Y ** 2 + Z ** 2)
    C4 = X ** 4 + Y ** 4 + Z ** 4 - 0.6 * R ** 4
    fit = sub & (R >= 12) & (R <= 52)
    A = np.stack([R[fit] ** 2, np.ones(fit.sum()), C4[fit]], 1)
    y = 1 / (np.pi * R[fit]) - Ks[fit]
    coef, *_ = np.linalg.lstsq(A, y, rcond=None)
    res = np.max(np.abs(A @ coef - y))
    Kinf = Ks + coef[1] + coef[0] * R ** 2 + coef[2] * C4
    info = dict(b=float(coef[0]), c=float(coef[1]), c4=float(coef[2]), fitres=float(res), K0=float(Kinf[0, 0, 0]),
                Knn=float(Kinf[1, 1, 1]), G0half=G0 / 2)
    np.savez(fn, K=Kinf, info_k=np.array(list(info.keys())), info_v=np.array(list(info.values())))
    _K["k"] = (Kinf, info)
    return _K["k"]

def kernel_at(dx, dy, dz):
    Kinf, info = kinf_table()
    n = NTAB
    r = np.sqrt(dx.astype(float) ** 2 + dy.astype(float) ** 2 + dz.astype(float) ** 2)
    inside = (dx < n) & (dy < n) & (dz < n) & (r < n - 1)
    out = 1 / (np.pi * np.maximum(r, 1e-9))
    out[inside] = Kinf[dx[inside], dy[inside], dz[inside]]
    return out

def F_of_lam(lam, m):
    return np.arccos(np.clip(math.cos(m) * (1 - lam), -1, 1)) - m


class Setup:
    """Full periodic box L^3, sites x=y=z mod 2 (run 1933)."""
    def __init__(self, L, g, m):
        self.L = L
        ii = np.indices((L, L, L), dtype=np.int32).reshape(3, -1)
        sel = (ii[0] % 2 == ii[1] % 2) & (ii[1] % 2 == ii[2] % 2)
        self.xs, self.ys, self.zs = ii[0][sel], ii[1][sel], ii[2][sel]
        del ii, sel
        c = lambda a: np.where(a <= L // 2, a, a - L)
        self.cx, self.cy, self.cz = c(self.xs).astype(float), c(self.ys).astype(float), c(self.zs).astype(float)
        self.r = np.sqrt(self.cx ** 2 + self.cy ** 2 + self.cz ** 2)
        self.V = -g * kernel_at(np.abs(c(self.xs)), np.abs(c(self.ys)), np.abs(c(self.zs)))
        q = 2 * np.pi * np.fft.fftfreq(L)
        self.lam = 1 - np.cos(q)[:, None, None] * np.cos(q)[None, :, None] * np.cos(q)[None, None, :]
        self.Eq = F_of_lam(self.lam, m)
        self.lam_sites = None

    def apply_symbol_c(self, S, psi):
        L = self.L
        grid = np.zeros((L, L, L), complex); grid[self.xs, self.ys, self.zs] = psi
        t = np.fft.ifftn(S * np.fft.fftn(grid))
        return t[self.xs, self.ys, self.zs]

    apply_symbol = apply_symbol_c


class Sector:
    """One parity sector (px, py, pz), each 'e' or 'o', of the three mirrors, on a periodic box of side L (L % 4 == 0).
    Coordinates 0..L/2 (even axis) or 1..L/2-1 (odd axis); DCT-I / DST-I diagonalise every symbol even in each q_i.
    The vector space is the sublattice sites of the octant, in the weighted (orthonormal) coordinates
    v = sqrt(w) f, w = product over axes of the orbit factor (1 on the mirror planes x = 0, L/2 of an even axis, else 2)."""
    def __init__(self, L, g, m, par, keep_lam=True):
        assert L % 4 == 0
        self.L, self.par, self.m, self.g = L, par, m, g
        h = L // 2
        self.ax = []
        for p in par:
            if p == 'e':
                x = np.arange(0, h + 1); w = np.where((x == 0) | (x == h), 1.0, 2.0); k = np.arange(0, h + 1)
            else:
                x = np.arange(1, h); w = np.full(h - 1, 2.0); k = np.arange(1, h)
            self.ax.append((x, w, 2 * np.pi * k / L))
        shp = tuple(len(a[0]) for a in self.ax)
        self.shape = shp
        X = self.ax[0][0][:, None, None]; Y = self.ax[1][0][None, :, None]; Z = self.ax[2][0][None, None, :]
        sel = ((X % 2) == (Y % 2)) & ((Y % 2) == (Z % 2))
        self.idx = np.nonzero(sel.ravel())[0]
        del sel
        ix, iy, iz = np.unravel_index(self.idx, shp)
        self.x = self.ax[0][0][ix].astype(np.int32); self.y = self.ax[1][0][iy].astype(np.int32); self.z = self.ax[2][0][iz].astype(np.int32)
        self.w = self.ax[0][1][ix] * self.ax[1][1][iy] * self.ax[2][1][iz]
        self.sw = np.sqrt(self.w)
        del ix, iy, iz
        self.r = np.sqrt(self.x.astype(float) ** 2 + self.y.astype(float) ** 2 + self.z.astype(float) ** 2)
        self.V = -g * kernel_at(self.x, self.y, self.z)
        cq = [np.cos(a[2]) for a in self.ax]
        lam = 1 - cq[0][:, None, None] * cq[1][None, :, None] * cq[2][None, None, :]
        self.T = F_of_lam(lam, m)
        self.lam = lam if keep_lam else None
        del lam
        self.n = len(self.idx)

    def _fwd(self, a):
        for i, p in enumerate(self.par):
            a = sfft.dct(a, type=1, axis=i) if p == 'e' else sfft.dst(a, type=1, axis=i)
        return a

    def _inv(self, a):
        for i, p in enumerate(self.par):
            a = sfft.idct(a, type=1, axis=i) if p == 'e' else sfft.idst(a, type=1, axis=i)
        return a

    def apply_symbol(self, S, v):
        """v in weighted coordinates (real). Returns sqrt(w) * [S(q) acting on f = v/sqrt(w)]."""
        grid = np.zeros(self.shape)
        grid.ravel()[self.idx] = v / self.sw
        out = self._inv(S * self._fwd(grid))
        return out.ravel()[self.idx] * self.sw

    def H(self, v):
        return self.apply_symbol(self.T, v) + self.V * v

    def full_norm2(self, v):
        return float(v @ v)

    def moment(self, v, f):
        """<v| f(x) |v> with v normalised in weighted coordinates (the full-box value)."""
        return float(np.sum(v * v * f))
