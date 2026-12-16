"""The net's walkers in the limit alpha -> 0, solved: few-electron atoms with explicitly correlated Gaussians (run 2738).

The signed walkers (observer.atoms.walkers.signed, run 2264) hop on the BCC net with K = 1 - (1/8) sum over the eight hops and
meet through V = alpha interaction(q_a, q_b) G(x), G the net's Green function (-> 1/r). In lattice units the Bohr
radius is 1/alpha links and the Hartree alpha^2; as alpha -> 0, K -> q^2/2 and G -> 1/r, so the walkers' energies in
Hartree units tend to the eigenvalues of

    H_inf = sum_i ( -(1/2) nabla_i^2 + interaction(q_e, Z q_p) / r_i ) + sum_(i<j) interaction(q_e, q_e) / r_ij,

the charges from the roots (feynman_kac.bitstream_charges) and the sign of their meeting from observer.light.exchange, as the
walkers use them. The walkers cannot reach alpha small enough for per-mille energies on one machine (run 2264: the
net's core at the nucleus keeps Li III 10 per cent off at alpha = 0.08); here H_inf is solved directly.

The amplitude is a sum of correlated Gaussians, each exp(-r^T A r) for the electrons' places r = (r_1, ..., r_N) (A an
N x N positive matrix, times the 3 x 3 unit), antisymmetrized with a spin function chi:

    Psi = sum_k c_k  sum_P sign(P) P [ exp(-r^T A_k r) chi ],

sign(P) the modes' amplitude for the permutation (observer.quantum.fermions.amplitude: the Slater determinant the sixteen's
fermion modes give). With C = A + B (B already permuted) and S = (pi^N / det C)^(3/2):

    <A|B> = S,   <A| -(1/2) sum nabla^2 |B> = 3 tr(A C^-1 B) S,   <A| 1/|w.r| |B> = 2 sqrt(c/pi) S, c = 1/(w C^-1 w),

w = e_i for the nucleus, e_i - e_j for a pair. The widths are chosen one function at a time among random trials by
the energy alone (the stochastic variational method, Suzuki and Varga 1998), then refined: no fit to any measured
number, no screening constant. Numerics settings: config 'ecg_basis'.

Standard physics used: the continuum limit of the walkers' Hamiltonian (law_the_thread), Coulomb's 1/r
(law_coulomb_1_over_r, the walk's own kernel), the charges (law_electric_charges), the swap sign
(law_pauli_antisymmetry, the modes'). Not here: recoil (the nucleus is fixed), relativity, QED.
"""
from __future__ import annotations

import itertools
import math
from collections.abc import Mapping, Sequence
from functools import lru_cache
from typing import Any

import numpy as np
import scipy.linalg as sla
from numpy.typing import NDArray

from physics.math import alphabet
from physics import config
from physics.observer import si
from physics.cache import disk_cache, freeze
from physics.observer.light import exchange
from physics.observer.quantum import fermions

BORROWED_LAWS: tuple[str, ...] = ("law_the_thread", "law_coulomb_1_over_r", "law_electric_charges",
                                  "law_pauli_antisymmetry")

HARTREE_EV = si.convert(1, "E_h", "eV")


# ------------------------------------------------------------------------------------------------ the swap sign

def _sign(p: Sequence[int]) -> int:
    """The modes' amplitude for electrons put in by orbitals delta(k, p(j)), all spins alike: det of the permutation."""
    n = len(p)
    vals = np.zeros((n, n))
    for j, k in enumerate(p):
        vals[j, k] = 1.0
    return int(round(float(fermions.amplitude(vals, [fermions.UP] * n, [fermions.UP] * n))))


def permutation_signs(n: int) -> dict[tuple[int, ...], int]:
    """{permutation: its sign from the modes} for n electrons."""
    return {p: _sign(p) for p in itertools.permutations(range(n))}


def spin_function(n: int, spin2: int) -> NDArray[np.float64]:
    """The spin function chi on the 2^n spin labels (index bit j set: electron j down), total spin S = spin2/2 at its
    top M = S: n = 1 up; n = 2 the singlet (up down - down up)/sqrt2 or the triplet up up; n = 3 the doublet with
    electrons 0 and 1 a singlet, 2 up, or the quartet up up up."""
    chi = np.zeros(2 ** n)
    if spin2 == n:
        chi[0] = 1.0
    elif n == 2 and spin2 == 0:
        chi[0b10], chi[0b01] = 1.0, -1.0
    elif n == 3 and spin2 == 1:
        chi[0b010], chi[0b001] = 1.0, -1.0
    else:
        raise ValueError(f"no spin function for n = {n}, 2S = {spin2}")
    return chi / np.linalg.norm(chi)


def _spin_overlap(chi: NDArray[np.float64], p: Sequence[int]) -> float:
    """<chi | P chi>, (P chi)(s_1 .. s_n) = chi(s_p(1) .. s_p(n))."""
    n = len(p)
    out = 0.0
    for idx in range(2 ** n):
        bits = [(idx >> j) & 1 for j in range(n)]
        pidx = sum(bits[p[j]] << j for j in range(n))
        out += chi[idx] * chi[pidx]
    return out


def space_sign(spin2: int) -> int:
    """The swap sign of two electrons' places in the spin state 2S = spin2: sign(P) <chi|P chi> for the swap."""
    return int(round(_sign((1, 0)) * _spin_overlap(spin_function(2, spin2), (1, 0))))


def _coefficients(n: int, spin2: int) -> list[tuple[NDArray[np.float64], float]]:
    """[(Q_p, sign(p) <chi|P chi>)] over the permutations with a nonzero weight; (Q_p r)_i = r_p(i)."""
    chi = spin_function(n, spin2)
    out = []
    for p, s in permutation_signs(n).items():
        w = s * _spin_overlap(chi, p)
        if abs(w) > 1e-12:
            q = np.zeros((n, n))
            for i, k in enumerate(p):
                q[i, k] = 1.0
            out.append((q, w))
    return out


# ------------------------------------------------------------------------------------------------ matrix elements

def _charges(z: int) -> tuple[float, float]:
    """The nucleus' and the pair's coefficients of 1/r, from the walkers' own charges and observer.light.exchange."""
    from physics.observer.atoms.walkers import signed
    q_e, q_n = signed._charges(z)
    return exchange.interaction(q_e, q_n), exchange.interaction(q_e, q_e)


def _directions(n: int) -> tuple[NDArray[np.float64], NDArray[np.float64]]:
    """The vectors w of the nucleus distances (e_i) and of the pair distances (e_i - e_j)."""
    eye = np.eye(n)
    pairs = [eye[i] - eye[j] for i in range(n) for j in range(i + 1, n)]
    return eye, (np.array(pairs) if pairs else np.zeros((0, n)))


def _elements(a: NDArray[np.float64], b: NDArray[np.float64], z: int) -> tuple[NDArray[np.float64], NDArray[np.float64]]:
    """Overlap and Hamiltonian between the Gaussians a[..., n, n] and b[..., n, n] (broadcast), for H_inf at charge z."""
    pi = alphabet.half_turn()
    n = a.shape[-1]
    c = a + b
    cinv = np.linalg.inv(c)
    s = np.sqrt((pi ** n / np.linalg.det(c)) ** 3)
    kin = 3 * np.einsum("...ij,...jk,...ki->...", a, cinv, b) * s
    v_nuc, v_pair = _charges(z)
    nuc, pairs = _directions(n)
    pot = np.zeros_like(s)
    for w, coef in [(w, v_nuc) for w in nuc] + [(w, v_pair) for w in pairs]:
        q = np.einsum("i,...ij,j->...", w, cinv, w)
        pot = pot + coef * 2 * np.sqrt(1 / (q * pi))
    return s, kin + pot * s


def _matrices(mats: NDArray[np.float64], coefs: list[tuple[NDArray[np.float64], float]], z: int,
              rows: NDArray[np.float64] | None = None) -> tuple[NDArray[np.float64], NDArray[np.float64]]:
    """S and H between the antisymmetrized functions: rows (default: all) against mats, summed over the permutations."""
    rows = mats if rows is None else rows
    S = np.zeros((len(rows), len(mats)))
    H = np.zeros_like(S)
    for q, w in coefs:
        bp = np.einsum("ji,ajk,kl->ail", q, mats, q)            # Q^T B Q: B evaluated at the permuted places
        s, h = _elements(rows[:, None], bp[None, :], z)
        S += w * s
        H += w * h
    return S, H


def _norms(mats: NDArray[np.float64], coefs: list[tuple[NDArray[np.float64], float]], z: int) -> NDArray[np.float64]:
    """sqrt <k|k> of each antisymmetrized function."""
    out = np.zeros(len(mats))
    for q, w in coefs:
        s, _ = _elements(mats, np.einsum("ji,ajk,kl->ail", q, mats, q), z)
        out += w * s
    return np.sqrt(out)


def _root(S: NDArray[np.float64], H: NDArray[np.float64], k: int) -> float:
    """The k-th eigenvalue of H c = E S c (normalized to the diagonal); inf where S is not safely positive."""
    d = 1 / np.sqrt(np.abs(np.diag(S)))
    Sn = S * d[:, None] * d[None, :]
    Hn = H * d[:, None] * d[None, :]
    Sn, Hn = (Sn + Sn.T) / 2, (Hn + Hn.T) / 2
    try:
        if np.linalg.eigvalsh(Sn)[0] < 1e-11:
            return math.inf
        e = sla.eigh(Hn, Sn, eigvals_only=True)
    except (np.linalg.LinAlgError, ValueError):
        return math.inf
    return float(e[k]) if len(e) > k else math.inf


# ------------------------------------------------------------------------------------------------ the widths

def _draw(rng: np.random.Generator, n: int, z: int) -> NDArray[np.float64]:
    """One trial's log-widths: n for the nucleus' distances (in units of 1/z) and one for each pair, drawn log-uniform
    between config 'ecg_basis' 'widths' and 'pair_widths'; a pair's term is kept in the share 'pair_share' of the
    trials (otherwise its width is infinite: no term)."""
    st = config.get("ecg_basis")
    lo, hi = np.log(st["widths"])
    plo, phi_ = np.log(st["pair_widths"])
    npair = n * (n - 1) // 2
    nuc = rng.uniform(lo, hi, n) - math.log(z)
    pair = np.where(rng.uniform(0, 1, npair) < st["pair_share"], rng.uniform(plo, phi_, npair), np.inf)
    return np.concatenate([nuc, pair])


def _matrix(logw: NDArray[np.float64], n: int) -> NDArray[np.float64]:
    """A = sum_i e_i e_i^T / rho_i^2 + sum_(i<j) w_ij w_ij^T / rho_ij^2 from the log-widths log rho."""
    nuc, pairs = _directions(n)
    a = np.zeros((n, n))
    for w, lr in zip(list(nuc) + list(pairs), logw):
        if np.isfinite(lr):
            a += np.outer(w, w) * math.exp(-2 * lr)
    return a


def _bordered_root(lam: NDArray[np.float64], u: NDArray[np.float64], v: NDArray[np.float64], s0: float, h0: float,
                   k: int) -> float:
    """The k-th eigenvalue after one function joins a basis with eigenvalues lam (S-orthonormal eigenvectors): u, v its
    overlap and Hamiltonian with them, s0, h0 its own. Secular equation g - E = sum_i w_i^2 / (lam_i - E) on the part
    orthogonal to the basis; inf when that part is too small."""
    nrm = s0 - float(u @ u)
    if not nrm > config.get("ecg_basis")["independence"] * s0:       # too close to the basis already there
        return math.inf
    w = (v - lam * u) / math.sqrt(nrm)
    g = (h0 - 2 * float(u @ v) + float(lam @ (u * u))) / nrm
    f = lambda e: g - e - float(np.sum(w * w / (lam - e)))
    lo = (lam[k - 1] if k > 0 else min(g, float(lam[0]) if len(lam) else g) - 1 - float(np.sum(np.abs(w))))
    hi = lam[k] if k < len(lam) else max(g, float(lam[-1]) if len(lam) else g) + 1 + float(np.sum(np.abs(w)))
    if k > 0 and k - 1 >= len(lam):
        return math.inf
    a, b = float(lo), float(hi)
    eps = 1e-14 * (1 + abs(b))
    fa = f(a + eps) if k > 0 else f(a)
    while b - a > 1e-15 * (1 + abs(b)):                             # f falls from + to - on (a, b): bisection
        m = (a + b) / 2
        if m in (a, b):
            break
        if f(m) > 0:
            a = m
        else:
            b = m
    e = (a + b) / 2
    return e if fa > 0 and math.isfinite(e) else math.inf


def _eigen(S: NDArray[np.float64], H: NDArray[np.float64]) -> tuple[NDArray[np.float64], NDArray[np.float64]]:
    """Eigenvalues and S-orthonormal eigenvectors of H c = E S c."""
    if len(S) == 0:
        return np.zeros(0), np.zeros((0, 0))
    lam, vec = sla.eigh((H + H.T) / 2, (S + S.T) / 2)
    return lam, vec


def _solve(z: int, n: int, spin2: int, root: int) -> dict[str, Any]:
    """Stochastic variational choice of the basis for the root-th state of H_inf with n electrons of spin 2S = spin2:
    each new function is the best of the trials, then walked in its log-widths while the energy falls; sweeps then
    try to replace each function. The energy of a trial is read from the secular equation (_bordered_root)."""
    st = config.get("ecg_basis")
    rng = np.random.default_rng(st["seed"] + 1000 * z + 100 * n + 10 * spin2 + root)
    coefs = _coefficients(n, spin2)
    size, trials = st["size"][n], st["trials"]
    logws: list[NDArray[np.float64]] = []
    base_norms = np.zeros(0)
    mats = np.zeros((0, n, n))
    S = np.zeros((0, 0))
    H = np.zeros((0, 0))

    def trial_energy(lw: NDArray[np.float64], base: NDArray[np.float64], lam: NDArray[np.float64],
                     vec: NDArray[np.float64], k: int) -> tuple[float, NDArray[np.float64], NDArray[np.float64]]:
        a = _matrix(lw, n)
        allm = np.concatenate([base, a[None]])
        s_row, h_row = _matrices(allm, coefs, z, rows=a[None])
        s_row, h_row = s_row[0], h_row[0]
        s_row[:-1], h_row[:-1] = s_row[:-1] / base_norms, h_row[:-1] / base_norms      # the basis normalized
        sc = 1 / math.sqrt(s_row[-1])                                # the trial normalized
        s_row, h_row = s_row * sc, h_row * sc
        s_row[-1], h_row[-1] = s_row[-1] * sc, h_row[-1] * sc
        e = _bordered_root(lam, vec.T @ s_row[:-1], vec.T @ h_row[:-1], float(s_row[-1]), float(h_row[-1]), k)
        return (e if math.isfinite(e) else math.inf), s_row, h_row

    def best_new(base: NDArray[np.float64], bS: NDArray[np.float64], bH: NDArray[np.float64], k: int,
                 to_beat: float) -> tuple[float, Any, Any, Any]:
        nonlocal base_norms
        base_norms = _norms(base, coefs, z) if len(base) else np.zeros(0)
        lam, vec = _eigen(bS, bH)
        best: tuple[float, Any, Any, Any] = (to_beat, None, None, None)
        for _ in range(trials):
            lw = _draw(rng, n, z)
            e, sr, hr = trial_energy(lw, base, lam, vec, k)
            if e < best[0]:
                best = (e, lw, sr, hr)
        if best[1] is None:
            return best
        step = st["walk"]
        for _ in range(trials):                                       # walk the best trial's widths
            lw = best[1] + np.where(np.isfinite(best[1]), rng.normal(0, step, len(best[1])), 0.0)
            e, sr, hr = trial_energy(lw, base, lam, vec, k)
            if e < best[0]:
                best = (e, lw, sr, hr)
        return best

    def joined(bS: NDArray[np.float64], bH: NDArray[np.float64], sr: NDArray[np.float64],
               hr: NDArray[np.float64]) -> tuple[NDArray[np.float64], NDArray[np.float64]]:
        m = len(bS)
        S2, H2 = np.zeros((m + 1, m + 1)), np.zeros((m + 1, m + 1))
        S2[:m, :m], H2[:m, :m] = bS, bH
        S2[m, :], S2[:, m], H2[m, :], H2[:, m] = sr, sr, hr, hr
        return S2, H2

    energy = math.inf
    misses = 0
    while len(mats) < size and misses < trials:                      # grow
        k = min(root, len(mats))
        e, lw, sr, hr = best_new(mats, S, H, k, math.inf)
        if lw is None:
            misses += 1
            continue
        energy = e if len(mats) >= root else energy
        logws.append(lw)
        mats = np.concatenate([mats, _matrix(lw, n)[None]])
        S, H = joined(S, H, sr, hr)
    energy = float(_eigen(S, H)[0][root])
    for _ in range(st["sweeps"]):                                    # refine: a better function takes the place of k
        for k in range(len(mats)):
            keep = np.delete(np.arange(len(mats)), k)
            e, lw, sr, hr = best_new(mats[keep], S[np.ix_(keep, keep)], H[np.ix_(keep, keep)], root, energy)
            if lw is not None:
                bS, bH = S[np.ix_(keep, keep)], H[np.ix_(keep, keep)]
                logws = [logws[i] for i in keep] + [lw]
                mats = np.concatenate([mats[keep], _matrix(lw, n)[None]])
                S, H = joined(bS, bH, sr, hr)
                energy = e
    energy = float(_eigen(S, H)[0][root])
    return {"E": energy, "size": len(mats), "Z": z, "electrons": n, "spin2": spin2, "root": root}


@disk_cache
def _solve_cached(z: int, n: int, spin2: int, root: int) -> Mapping[str, Any]:
    return freeze(_solve(z, n, spin2, root))


def solve(z: int, n: int, spin2: int | None = None, root: int = 0) -> dict[str, Any]:
    """The root-th eigenvalue of H_inf (E_h) for n electrons round charge z with total spin 2S = spin2 (default: the
    least, n mod 2), with the basis size and seed used."""
    return dict(_solve_cached(int(z), int(n), int(n % 2 if spin2 is None else spin2), int(root)))


def ground(z: int, n: int) -> float:
    """The ground energy (E_h) of n electrons round charge z (the least spin); the bare nucleus has none."""
    return float(solve(z, n)["E"]) if n else 0.0


def helium_1s2s() -> tuple[float, float]:
    """(2 3S, 2 1S) of helium in E_h: the triplet's lowest S state, the singlet's second."""
    return float(solve(2, 2, 2, 0)["E"]), float(solve(2, 2, 0, 1)["E"])


@lru_cache(maxsize=None)
def ionization(z: int) -> float:
    """The neutral atom's first ionization energy, eV: E(ion with z - 1 electrons) - E(atom), both from H_inf."""
    return (ground(z, z - 1) - ground(z, z)) * HARTREE_EV
