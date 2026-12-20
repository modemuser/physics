"""The net: E12's four null links as a body-centred cubic net in a periodic box, the one place every walk on links runs.

A place is a point (x, y, z) of a box of side L whose three coordinates are all even or all odd; its eight links go to
(x +- 1, y +- 1, z +- 1): the four links forward and the same four back. A walker on the net hops along a link a step.
Every computation of the atom, the molecule and the nucleus on links runs on this net (until 13 Dec there were seven
copies of it: feynman_kac.BCCLattice, molecule.Net, the box inside atom.net_hamiltonian and four more).

    Net(L)                    the places, their signed coordinates (nearest image), the distance r to the origin, the
                              eight links, the mirror place -x, and the hop (the mean over the eight links)
    box(L)                    the cached Net of side L
    Net.symbol()              the hop in momentum space, cos qx cos qy cos qz, on the real-FFT grid
    Net.dispersion(m)         the walk's own dispersion at mass angle m: omega(q) = arccos(cos m cos qx cos qy cos qz) - m
    Net.apply(symbol, p)      a translation-invariant operator, given by its symbol, applied to amplitudes on the places
    green_table(L_ref, fit)   the infinite net's Green function G(dx, dy, dz) of the walk, normalised so G -> 1/r far out

The forward links (1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1) are the four null links of E12 seen in three
dimensions (observer.spacetime.modem_links); a step along one and back is the walk's 'hop'.
"""
from __future__ import annotations

import math
from functools import lru_cache
from typing import Any

import weakref

import numpy as np
import scipy.sparse as sp_sparse
from numpy.typing import NDArray

from physics.math import alphabet
from physics.cache import freeze

FORWARD: tuple[tuple[int, int, int], ...] = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
LINKS: tuple[tuple[int, int, int], ...] = FORWARD + tuple((-a, -b, -c) for a, b, c in FORWARD)


class Net:
    """The places of the four-link net in a periodic box of side L (L even, at least 4), in one fixed order: the order
    of np.indices((L, L, L)) restricted to the places, the same everywhere in the package."""

    __frozen__ = True

    def __init__(self, L: int) -> None:
        L = int(L)
        if L < 4 or L % 2:
            raise ValueError(f"the net's box side L must be an even integer >= 4, got {L}")
        self.L = L
        ii = np.indices((L, L, L)).reshape(3, -1)
        sel = (ii[0] % 2 == ii[1] % 2) & (ii[1] % 2 == ii[2] % 2)
        self.xs: NDArray[np.intp] = freeze(np.asarray(ii[0][sel], dtype=np.intp))
        self.ys: NDArray[np.intp] = freeze(np.asarray(ii[1][sel], dtype=np.intp))
        self.zs: NDArray[np.intp] = freeze(np.asarray(ii[2][sel], dtype=np.intp))
        self.n = int(self.xs.shape[0])
        self.sx, self.sy, self.sz = (freeze(self._signed(a)) for a in (self.xs, self.ys, self.zs))
        self.r: NDArray[np.float64] = freeze(np.sqrt(self.sx.astype(np.float64) ** 2 + self.sy.astype(np.float64) ** 2
                                                     + self.sz.astype(np.float64) ** 2))
        place_at: NDArray[np.intp] = np.full((L, L, L), -1, dtype=np.intp)
        place_at[self.xs, self.ys, self.zs] = np.arange(self.n, dtype=np.intp)
        self.place_at: NDArray[np.intp] = freeze(place_at)
        self.origin = int(self.place_at[0, 0, 0])
        self._links: NDArray[np.intp] | None = None
        self._hop: Any = None
        self._splits: dict[int, tuple[Any, NDArray[Any], NDArray[Any], NDArray[Any]]] = {}   # folded symbols, weakref-keyed
        self._even: NDArray[np.intp] | None = None
        self._symbol: NDArray[np.float64] | None = None

    def __setattr__(self, name: str, value: Any) -> None:
        if hasattr(self, "_symbol"):
            raise AttributeError("Net is immutable")
        object.__setattr__(self, name, value)

    def __delattr__(self, name: str) -> None:
        raise AttributeError("Net is immutable")

    def _signed(self, a: NDArray[np.intp]) -> NDArray[np.intp]:
        """a coordinate as its nearest image: L/2 + 1 .. L - 1 become negative"""
        out = a.copy()
        over = out > self.L // 2
        out[over] = out[over] - self.L
        return out

    @property
    def links(self) -> NDArray[np.intp]:
        """(n, 8): the place each of the eight links leads to, in the order of LINKS (four forward, then four back)"""
        if self._links is None:
            L = self.L
            links_arr = np.empty((self.n, 8), dtype=np.intp)
            for k, (dx, dy, dz) in enumerate(LINKS):
                links_arr[:, k] = self.place_at[(self.xs + dx) % L, (self.ys + dy) % L, (self.zs + dz) % L]
            object.__setattr__(self, "_links", freeze(links_arr))
        assert self._links is not None
        return self._links

    @property
    def mirror(self) -> NDArray[np.intp]:
        """the place at -x for every place x"""
        L = self.L
        return self.place_at[(-self.xs) % L, (-self.ys) % L, (-self.zs) % L]

    @property
    def odd(self) -> NDArray[np.bool_]:
        """the places with odd coordinates (the net's second sublattice)"""
        return (self.xs % 2) == 1

    @property
    def hop(self) -> Any:
        """the hop as a sparse matrix: the mean over the eight links, P = (1/8) sum over links"""
        if self._hop is None:
            rows = np.repeat(np.arange(self.n, dtype=np.intp), 8)
            vals = np.full(rows.shape[0], 1.0 / 8.0, dtype=np.float64)  # number: one over the eight hops of the net
            hop = sp_sparse.csr_matrix((vals, (rows, self.links.reshape(-1))), shape=(self.n, self.n), dtype=np.float64)
            object.__setattr__(self, "_hop", hop)
        return self._hop

    def symbol(self) -> NDArray[np.float64]:
        """cos qx cos qy cos qz on the real-FFT grid (L, L, L // 2 + 1): the hop in momentum space"""
        if self._symbol is None:
            full_turn = alphabet.turn()
            q = full_turn * np.fft.fftfreq(self.L)
            qh = full_turn * np.fft.rfftfreq(self.L)
            sym = np.cos(q)[:, None, None] * np.cos(q)[None, :, None] * np.cos(qh)[None, None, :]
            object.__setattr__(self, "_symbol", freeze(sym))
        assert self._symbol is not None
        return self._symbol

    def dispersion(self, m: float) -> NDArray[np.float64]:
        """the walk's own dispersion at mass angle m, omega(q) - m with cos omega = cos m cos qx cos qy cos qz"""
        return np.arccos(np.minimum(np.maximum(math.cos(m) * self.symbol(), -1.0), 1.0)) - m

    def to_grid(self, p: NDArray[Any]) -> NDArray[Any]:
        grid = np.zeros((self.L,) * 3, dtype=np.result_type(p, np.float64))
        grid[self.xs, self.ys, self.zs] = p
        return grid

    def apply(self, symbol: NDArray[np.float64], p: NDArray[np.float64]) -> NDArray[np.float64]:
        """the operator with the given symbol (on the real-FFT grid) applied to real amplitudes p on the places.

        The net is two simple cubic sublattices of side L/2, the even places 2j and the odd places 2j + (1, 1, 1); the
        box's grid of L^3 points holds the net's L^3/4 places and three empty points for each. Fold the symbol S over the
        eight corners k' + (L/2) n, n in {0, 1}^3, of the sublattices' momentum grid:

            A(k') = sum_n S(k' + L n / 2),     B(k') = sum_n (-1)^(n1 + n2 + n3) S(k' + L n / 2),
            w(k') = the transform's phase of the odd sublattice's shift (1, 1, 1) at k',

        then with p_E, p_O the amplitudes on the two sublattices and ^ their FFTs on (L/2)^3:

            out_E = IFFT[(A p_E^ + w B p_O^) / 8],        out_O = IFFT[(conj(w) B p_E^ + A p_O^) / 8],

        the same operator with four transforms of (L/2)^3 points in place of two of L^3 (_apply_full, the reference)."""
        p = np.asarray(p)
        if np.iscomplexobj(p) or self.L % 4:
            return self._apply_full(symbol, p)
        _ref, A, B, w = self._folded(symbol)
        h = self.L // 2
        ev = self._even_order()
        grid = np.empty((2, h, h, h), dtype=np.float64)
        grid.reshape(-1)[ev] = p
        f = np.fft.rfftn(grid, axes=(1, 2, 3))
        fe, fo = f[0], f[1]
        g = np.empty_like(f)
        g[0] = A * fe + w * B * fo
        g[1] = np.conj(w) * B * fe + A * fo
        out: NDArray[np.float64] = np.fft.irfftn(g, s=(h, h, h), axes=(1, 2, 3))
        return out.reshape(-1)[ev] / 8.0

    def apply_batch(self, symbol: NDArray[Any], cols: NDArray[np.float64], workers: int = 1) -> NDArray[np.float64]:
        """Apply a translation-invariant symbol (on the real-FFT grid) to columns (n_sites, m) via two-sublattice
        (L/2)^3 folding using scipy.fft (falls back to full grid when L % 4 != 0 or complex)."""
        import scipy.fft as sfft
        cols = np.asarray(cols)
        if np.iscomplexobj(cols) or self.L % 4:
            L = self.L
            m = cols.shape[1]
            out = np.empty_like(cols)
            for s in range(0, m, 16):  # number: numerics: columns transformed in one batch
                b = cols[:, s:s + 16].T  # number: numerics: columns transformed in one batch
                grid = np.zeros((b.shape[0], L, L, L), dtype=np.result_type(cols, np.float64))
                grid[:, self.xs, self.ys, self.zs] = b
                u = sfft.irfftn(symbol[None, ...] * sfft.rfftn(grid, axes=(1, 2, 3), workers=workers),
                                s=(L, L, L), axes=(1, 2, 3), workers=workers)
                out[:, s:s + 16] = u[:, self.xs, self.ys, self.zs].T  # number: numerics: columns transformed in one batch
            return out
        _ref, A, B, w = self._folded(symbol)
        h = self.L // 2
        ev = self._even_order()
        m = cols.shape[1]
        out = np.empty_like(cols)
        for s in range(0, m, 16):  # number: numerics: columns transformed in one batch
            b = cols[:, s:s + 16].T  # number: numerics: columns transformed in one batch
            nb = b.shape[0]
            grid = np.empty((nb, 2, h, h, h), dtype=np.float64)
            grid.reshape(nb, -1)[:, ev] = b
            f = sfft.rfftn(grid, axes=(2, 3, 4), workers=workers)
            fe, fo = f[:, 0], f[:, 1]
            g = np.empty_like(f)
            g[:, 0] = A * fe + w * B * fo
            g[:, 1] = np.conj(w) * B * fe + A * fo
            u = sfft.irfftn(g, s=(h, h, h), axes=(2, 3, 4), workers=workers)
            out[:, s:s + 16] = u.reshape(nb, -1)[:, ev].T / 8.0  # number: numerics: columns in one batch; the folded transform's eight, two to the three directions
        return out

    def _apply_full(self, symbol: NDArray[np.float64], p: NDArray[np.float64]) -> NDArray[np.float64]:
        """apply on the box's full grid of L^3 points (the reference the sublattice form is checked against)"""
        out: NDArray[np.float64] = np.fft.irfftn(symbol * np.fft.rfftn(self.to_grid(p)), s=(self.L,) * 3, axes=(0, 1, 2))
        return out[self.xs, self.ys, self.zs]

    def _even_order(self) -> NDArray[np.intp]:
        """each place's flat index on the (2, L/2, L/2, L/2) grid of the two sublattices (even first, then odd)"""
        if self._even is None:
            h = self.L // 2
            par = self.xs % 2
            arr = np.asarray(((par * h + self.xs // 2) * h + self.ys // 2) * h + self.zs // 2, dtype=np.intp)
            object.__setattr__(self, "_even", freeze(arr))
        assert self._even is not None
        return self._even

    def _folded(self, symbol: NDArray[Any]) -> tuple[Any, NDArray[Any], NDArray[Any], NDArray[Any]]:
        """(symbol, A, B, w) of apply on the sublattices' real-FFT grid (h, h, h/2 + 1), h = L/2; cached by weakref."""
        sid = id(symbol)
        got = self._splits.get(sid)
        if got is not None and got[0]() is symbol:
            return got
        L, h = self.L, self.L // 2
        S = np.asarray(symbol)
        full = np.empty((L, L, L), dtype=S.dtype)            # the symbol on the whole grid: S(-k) = conj S(k), the kernel real
        nz = S.shape[2]
        full[:, :, :nz] = S
        kz = np.arange(nz, L)
        full[:, :, nz:] = np.conj(S[(-np.arange(L)) % L][:, (-np.arange(L)) % L][:, :, L - kz])
        hz = h // 2 + 1
        A = np.zeros((h, h, hz), dtype=np.result_type(S, np.float64))
        B = np.zeros_like(A)
        for n1 in (0, 1):
            for n2 in (0, 1):
                for n3 in (0, 1):
                    blk = full[n1 * h:(n1 + 1) * h, n2 * h:(n2 + 1) * h, n3 * h:n3 * h + hz]
                    A += blk
                    B += -blk if (n1 + n2 + n3) % 2 else blk
        k = np.arange(h)
        kh = np.arange(hz)
        r = np.fft.fft(np.eye(1, L, 1)[0])                   # the transform's own phase of a shift by one place, per axis
        w = r[k][:, None, None] * r[k][None, :, None] * r[kh][None, None, :]
        for a in (A, B, w):
            a.setflags(write=False)
        out = (weakref.ref(symbol), A, B, w)   # the symbol by reference only: the caller's array stays the caller's
        # Prune dead weakrefs and cap cache size
        for dead in [key for key, val in self._splits.items() if val[0]() is None]:
            self._splits.pop(dead, None)
        if len(self._splits) >= 16:  # number: numerics: how many folded symbols are kept
            self._splits.pop(next(iter(self._splits)), None)
        self._splits[sid] = out
        return out


@lru_cache(maxsize=12)
def box(L: int) -> Net:
    """the net in a periodic box of side L (cached)"""
    return Net(L)


@alphabet.turn_cache(maxsize=4)
def green_table(L_ref: int = 128, fit: tuple[float, float] = (10.0, 30.0)) -> tuple[NDArray[np.float64], int]:  # number: the fit window of the far field, r from 10 to 30 sites
    """The infinite net's Green function G(dx, dy, dz), 0 <= d < L_ref/2: (pi/2) (1 - P)^-1 on a periodic box of side
    L_ref, with the constant and r^2 term of the periodic images removed by a least-squares fit to 1/r on `fit`, so that
    G -> 1/r far out. The atom's kernel K (observer.atoms.on_the_net.kernel_table) is G / pi."""
    full_turn = alphabet.turn()
    q = full_turn * np.fft.fftfreq(L_ref)
    qh = full_turn * np.fft.rfftfreq(L_ref)
    lam = 1.0 - np.cos(q)[:, None, None] * np.cos(q)[None, :, None] * np.cos(qh)[None, None, :]
    inv = np.zeros_like(lam, dtype=np.float64)
    nz = lam > 1e-12
    inv[nz] = (full_turn / 4) / lam[nz]                  # pi/2, the quarter turn
    g_grid: NDArray[np.float64] = np.fft.irfftn(inv, s=(L_ref, L_ref, L_ref), axes=(0, 1, 2))
    n = L_ref // 2
    gs = g_grid[:n, :n, :n].copy()
    xi, yi, zi = np.indices((n, n, n))
    r_grid = np.sqrt(xi ** 2 + yi ** 2 + zi ** 2)
    sel = (xi % 2 == yi % 2) & (yi % 2 == zi % 2) & (r_grid >= fit[0]) & (r_grid <= fit[1])
    r_sel2 = r_grid[sel] ** 2
    y_target = 1.0 / r_grid[sel] - gs[sel]
    n_pts = float(r_sel2.shape[0])
    s1 = float(r_sel2.sum())
    s2 = float((r_sel2 * r_sel2).sum())
    rhs0 = float((r_sel2 * y_target).sum())
    rhs1 = float(y_target.sum())
    det_fit = s2 * n_pts - s1 * s1
    b_coef = (rhs0 * n_pts - s1 * rhs1) / det_fit
    c_coef = (s2 * rhs1 - s1 * rhs0) / det_fit
    return freeze((gs + c_coef + b_coef * (r_grid ** 2), n))
