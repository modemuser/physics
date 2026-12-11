"""Run 949 engine: the Dirac (checkerboard) walk with gates advanced by local own-tick rates.

State psi[c, i0, i1(, i2)] on a box of the lazy lattice (2D plane z = 0: 2 components, alpha = sx, sy,
beta = sz; 3D: 4 components, Dirac matrices). Coordinates are relative to the source at the origin.

One global step (Delta t = eps global time units) is the palindrome
  [mass, x-even, x-odd, y-even, y-odd, (z-even, z-odd)] at half angles, then the same reversed.
Link gate on (x, x+e_i):  a <- cos th a - sin th alpha_i b,  b <- cos th b + sin th alpha_i a,
  th = (eps/2) * rate_link / 2 per half layer,  rate_link = (F(x) + F(x+e_i))/2,
  F = N/L ('full': clock + ruler), N ('clock': ruler removed), 1 ('free': U == 0 control).
Mass gate on x: exp(-i * (eps/2) * m * Nm(x) * beta) per half layer, Nm = N ('full', 'clock') or 1 ('free').
Free generator H0 = sum_i alpha_i sin k_i + beta m (naive lattice Dirac).

ticked=True: every link and site keeps a deterministic accumulator phi += rate per global step (phases start
uniform-random from a fixed seed); a gate fires with the full proper angle (rate = 1) only on global steps where
its phi crosses an integer, and is the identity otherwise.
The field enters only through these rates. No force term, no metric tensor, no coin angle from a metric formula.
"""
import numpy as np
from green949 import U_grid, Nclock, Lruler, load_plane, load_cube


def apply_alpha(dim, axis, v):
    """alpha_axis @ v along the component axis 0."""
    if dim == 2:
        if axis == 0:
            return v[::-1].copy()
        out = np.empty_like(v)
        out[0] = -1j * v[1]
        out[1] = 1j * v[0]
        return out
    # 3D Dirac representation: alpha_i = [[0, s_i], [s_i, 0]]
    u, l = v[0:2], v[2:4]
    out = np.empty_like(v)
    out[0:2] = apply_alpha(2, axis, l) if axis < 2 else np.stack([l[0], -l[1]])
    out[2:4] = apply_alpha(2, axis, u) if axis < 2 else np.stack([u[0], -u[1]])
    return out


def apply_beta(dim, v):
    out = v.copy()
    if dim == 2:
        out[1] *= -1
    else:
        out[2:4] *= -1
    return out


class Walk:
    def __init__(self, lo, shape, Q, mode="full", m=0.0, eps=0.25, ticked=False, table=None, seed=949, Ufield=None,
                 leak=0.0, leak_seed=0, tick_phase="random"):
        self.dim = len(shape)
        self.nc = 2 if self.dim == 2 else 4
        self.shape = tuple(shape)
        self.lo = np.array(lo)
        self.coords = [np.arange(lo[i], lo[i] + shape[i]) for i in range(self.dim)]
        if mode == "free":
            self.U = np.zeros(self.shape)
        elif Ufield is not None:
            self.U = np.asarray(Ufield, float)
        else:
            if table is None:
                table = load_plane() if self.dim == 2 else load_cube()
            self.U = U_grid(Q, self.coords, table)
        N = Nclock(self.U)
        if mode == "full":
            F, Nm = N / Lruler(self.U), N
        elif mode == "clock":
            F, Nm = N, N
        elif mode == "free":
            F, Nm = np.ones(self.shape), np.ones(self.shape)
        else:
            raise ValueError(mode)
        self.mode, self.m, self.eps, self.ticked = mode, m, eps, ticked
        self.F, self.Nm = F, Nm
        self.t = 0.0
        self.nstep = 0
        self.layers = []
        for ax in range(self.dim):
            for p in (0, 1):
                n = self.shape[ax]
                sa = [slice(None)] * self.dim
                sb = [slice(None)] * self.dim
                sa[ax] = slice(p, n - 1, 2)
                sb[ax] = slice(p + 1, n, 2)
                rate = 0.5 * (F[tuple(sa)] + F[tuple(sb)])
                self.layers.append((ax, tuple(sa), tuple(sb), rate))
        rng = np.random.default_rng(seed)
        if ticked:
            if tick_phase == "random":
                self.phi_links = [rng.random(l[3].shape) for l in self.layers]
                self.phi_mass = rng.random(self.shape)
            else:                                   # all clocks start in step
                self.phi_links = [np.zeros(l[3].shape) for l in self.layers]
                self.phi_mass = np.zeros(self.shape)
        # smooth gate coefficients (fixed field -> precomputed)
        h = 0.5 * eps
        self.cs = [(np.cos(0.5 * h * l[3]), np.sin(0.5 * h * l[3])) for l in self.layers]
        self.mph = np.exp(-1j * h * m * Nm)          # half-step mass phase for beta = +1
        self.c0, self.s0 = np.cos(0.5 * h), np.sin(0.5 * h)
        self.mph0 = np.exp(-1j * h * m)
        self.psi = None
        # leak (full run item 5): heat events at rate leak per unit own time at each site; an event erases the
        # walker's direction bit along a random axis i: with probability 1/2 apply alpha_i at that site
        # (random-unitary unravelling of local dephasing in the alpha_i basis).
        self.leak = leak
        self.lrng = np.random.default_rng(leak_seed)
        self.pleak = 0.5 * leak * eps * Nm
        self.nleak = 0

    def _leak(self):
        hit = self.lrng.random(self.shape) < self.pleak
        if not hit.any():
            return
        ax = self.lrng.integers(0, self.dim, size=self.shape)
        for i in range(self.dim):
            sel = hit & (ax == i)
            if sel.any():
                v = self.psi[:, sel]
                self.psi[:, sel] = apply_alpha(self.dim, i, v)
                self.nleak += int(sel.sum())

    # ------------------------------------------------------------------ state
    def kgrid(self):
        return np.meshgrid(*[2 * np.pi * np.fft.fftfreq(n) for n in self.shape], indexing="ij")

    def packet(self, center, w, k0, chi=None):
        """Gaussian |psi|^2 of std w around center, momentum k0, projected on E > 0 of H0 (free, mass m)."""
        mesh = np.meshgrid(*self.coords, indexing="ij")
        env = np.ones(self.shape, complex)
        for i in range(self.dim):
            env *= np.exp(-((mesh[i] - center[i]) ** 2) / (4 * w * w) + 1j * k0[i] * (mesh[i] - center[i]))
        if chi is None:
            chi = np.zeros(self.nc, complex)
            chi[0] = 1
            if self.m == 0:      # +1 eigenvector of alpha_x
                chi[:] = 0
                if self.dim == 2:
                    chi[:] = [1, 1]
                else:
                    chi[:] = [1, 0, 0, 1]
        psi = chi[:, None] * env.reshape(1, -1)
        psi = psi.reshape((self.nc,) + self.shape)
        axes = tuple(range(1, self.dim + 1))
        pk = np.fft.fftn(psi, axes=axes)
        ks = self.kgrid()
        Hp = self.m * apply_beta(self.dim, pk)
        for i in range(self.dim):
            Hp += np.sin(ks[i])[None] * apply_alpha(self.dim, i, pk)
        E = np.sqrt(sum(np.sin(k) ** 2 for k in ks) + self.m ** 2)
        Es = np.where(E > 0, E, 1.0)
        pk = 0.5 * (pk + Hp / Es[None])
        psi = np.fft.ifftn(pk, axes=axes)
        psi /= np.sqrt((np.abs(psi) ** 2).sum())
        self.psi = psi
        return psi

    # ------------------------------------------------------------------ evolution
    def _link(self, j, c, s):
        ax, sa, sb, _ = self.layers[j]
        A = (slice(None),) + sa
        B = (slice(None),) + sb
        a = self.psi[A]
        b = self.psi[B]
        na = c * a - s * apply_alpha(self.dim, ax, b)
        nb = c * b + s * apply_alpha(self.dim, ax, a)
        self.psi[A] = na
        self.psi[B] = nb

    def _mass(self, ph):
        if self.m == 0:
            return
        if self.dim == 2:
            self.psi[0] *= ph
            self.psi[1] *= np.conj(ph)
        else:
            self.psi[0:2] *= ph
            self.psi[2:4] *= np.conj(ph)

    def step(self, n=1):
        for _ in range(n):
            if self.ticked:
                ticks = []
                for j, l in enumerate(self.layers):
                    old = self.phi_links[j]
                    new = old + l[3]
                    ticks.append(np.floor(new) > np.floor(old))
                    self.phi_links[j] = new % 1.0
                newm = self.phi_mass + self.Nm
                mt = np.floor(newm) > np.floor(self.phi_mass)
                self.phi_mass = newm % 1.0
                cs = [(np.where(tk, self.c0, 1.0), np.where(tk, self.s0, 0.0)) for tk in ticks]
                mph = np.where(mt, self.mph0, 1.0)
            else:
                cs, mph = self.cs, self.mph
            self._mass(mph)
            for j in range(len(self.layers)):
                self._link(j, *cs[j])
            for j in reversed(range(len(self.layers))):
                self._link(j, *cs[j])
            self._mass(mph)
            if self.leak > 0:
                self._leak()
            self.t += self.eps
            self.nstep += 1

    # ------------------------------------------------------------------ marks
    def probs(self):
        return (np.abs(self.psi) ** 2).sum(0)

    def marks(self, K, u):
        """K Born samples (cell coordinates relative to the source), using the uniforms u (CRN)."""
        p = self.probs().ravel()
        cdf = np.cumsum(p)
        idx = np.searchsorted(cdf, u[:K] * cdf[-1])
        idx = np.minimum(idx, p.size - 1)
        sub = np.unravel_index(idx, self.shape)
        return np.stack([sub[i] + self.lo[i] for i in range(self.dim)], axis=1)
