"""A few nucleons walking on the raster with twelve neighbours, pulled together on neighbouring holons (13 Dec, run 2363).

Positions are taken relative to nucleon 0 (the sector of total momentum zero, exact on the raster); relatives lie in a ball
|r|^2 <= R2; one nucleon a holon. Each nucleon walks with kappa (1 - Hop/12) (the raster's 1 - lambda, whose inverse is the
free spread g; slow limit kappa k^2/3, the walk's Schrodinger limit CRY-090). A pair on neighbouring holons is pulled by g.

    hamiltonian(A, R2)   (T, P): the walk T (units of kappa) and the count P of neighbouring pairs, sparse, diagonal P
    gain(A, x, R2)       B / kappa = minus the lowest eigenvalue of T - x P, x = g / kappa
    threshold(R2)        the pull x_c at which two nucleons first bind (about 0.706)

    ground, mean_inverse_distance   the ground state; <1/|r_ij|> in it (units of the raster unit u)
    light_per_unit(alpha, mc2/kappa)   the light between two protons one unit apart, in units of kappa: the push of
                         charge, first order <sum over proton pairs 1/|r_ij|> times it (run 2368)
    light_nuclei(x_d)    binding (units of kappa) of the deuteron, the triton (= helium-3 without its light) and helium-4,
                         each pair pulled by observer.nuclei.spin_isospin.pull_per_pair (the SU(4) mean with a share of the day's
                         spin split), x_d = the deuteron's pull / kappa

Walkers of several kinds on a region, each at its own place (runs 2359, 2360):

    region(R2)                      the raster's points with |x|^2 <= R2 (the origin included)
    walkers(sites, kinds)           the states (one place each, no two alike) and the walk T of the nucleons and of the
                                    electrons; an electron cannot merge with anything: its hop onto a nucleon is a swap
                                    (the seesaw), onto another electron it is blocked; returns also the free walk's floor
    pool(kind)                      the roots a walker of each kind may carry, from observer.nuclei.seesaws: 'p' protons, 'n'
                                    neutrons, 'h' places, 'e' electrons (opposite a proton) and right electrons
                                    (opposite a place)
    day_force(sites, states, roots, mu)   the day's count of a configuration: sum of |V|^2 plus, over pairs,
                                    2 [cc K_mu0 + aa K_mu1 + rest K_mu2](x - y) (observer.nuclei.day_split.pair_parts, spread)
    binding(sites, kinds, kappa, mass_ratio, mu)   the greatest, over distinct root choices, of
                                    sum |V|^2 + kappa e1 (n_N + r n_e) - lowest(kappa T_N + r kappa T_e + D)

Wigner's limit: with a force the same in every spin-isospin channel, these curves are exact for that force; the
spin-isospin state is taken frozen at its static best (observer.nuclei.seesaws), its pull per pair the same for every pair.

Put in, for the walkers: kappa and the electron's mass ratio r (arguments), the kernels' mu (arguments, no default:
mu = 1/2 was a floated idea of 8 Dec). Put in: the walk's scale kappa = 3/(2m) (prescribed by the walk's slow limit, CRY-090) and the one strength x_d = 54 w /
kappa, an argument; nothing measured selects it here. One nucleon a holon; the ball R2 is numerics.
"""
from __future__ import annotations

import itertools
from functools import lru_cache

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla

from physics.cache import disk_cache, freeze, tick_cache

BORROWED_LAWS: tuple[str, ...] = ("law_the_thread",)   # the lowest level of the walk, as for observer.atoms.recoil

NB = [(1, 1, 0), (1, -1, 0), (-1, 1, 0), (-1, -1, 0), (1, 0, 1), (1, 0, -1), (-1, 0, 1), (-1, 0, -1),
      (0, 1, 1), (0, 1, -1), (0, -1, 1), (0, -1, -1)]


def ball(R2: int) -> list[tuple[int, int, int]]:
    m = int(np.sqrt(R2)) + 1
    return [p for p in itertools.product(range(-m, m + 1), repeat=3) if sum(p) % 2 == 0 and 0 < sum(x * x for x in p) <= R2]


@lru_cache(maxsize=8)
def hamiltonian(A: int, R2: int) -> tuple[sp.csr_matrix, np.ndarray]:
    pts = ball(R2)
    ix = {p: i for i, p in enumerate(pts)}
    # the A - 1 nucleons besides the one at the origin are alike and the ground state is positive (Perron-Frobenius), so
    # it is the same on every ordering of them: keep one ordering (sorted), the orbits all of size (A - 1)! (13 Dec)
    states = list(itertools.combinations(range(len(pts)), A - 1))
    code = {s: k for k, s in enumerate(states)}
    n = len(states)
    rows: list[int] = []
    cols: list[int] = []
    pull = np.zeros(n)
    for k, s in enumerate(states):
        rel = [pts[i] for i in s]
        allp = [(0, 0, 0)] + rel
        pull[k] = sum(1 for a, b in itertools.combinations(allp, 2) if sum((a[q] - b[q]) ** 2 for q in range(3)) == 2)
        occ = set(rel)
        for d in NB:
            for i in range(A - 1):
                t = (rel[i][0] + d[0], rel[i][1] + d[1], rel[i][2] + d[2])
                if t in ix and t not in occ:
                    rows.append(k)
                    cols.append(code[tuple(sorted(s[:i] + (ix[t],) + s[i + 1:]))])
            sh = [(r[0] - d[0], r[1] - d[1], r[2] - d[2]) for r in rel]
            if all(t in ix for t in sh):
                rows.append(k)
                cols.append(code[tuple(sorted(ix[t] for t in sh))])
    T = sp.identity(n, format="csr") * A - sp.csr_matrix((np.full(len(rows), 1 / len(NB)), (rows, cols)), shape=(n, n))
    return T.tocsr(), freeze(pull)


@disk_cache(maxsize=32)
def ground(A: int, x: float, R2: int) -> tuple[float, np.ndarray]:
    """(B / kappa, the ground state's amplitudes over the states of hamiltonian(A, R2))"""
    T, P = hamiltonian(A, R2)
    H = T - x * sp.diags(P)
    if H.shape[0] <= 400:
        w, v = np.linalg.eigh(H.toarray())
        return -float(w[0]), freeze(v[:, 0])
    w, v = sla.eigsh(H, k=1, which="SA", tol=1e-10)
    return -float(w[0]), freeze(v[:, 0])


def gain(A: int, x: float, R2: int) -> float:
    return ground(A, x, R2)[0]


@disk_cache(maxsize=8)
def inverse_distances(A: int, R2: int) -> np.ndarray:
    """for each state of hamiltonian(A, R2): 1/|r_ij| (units of u) for every pair (i < j), nucleon 0 at the origin"""
    pts = ball(R2)
    states = list(itertools.combinations(range(len(pts)), A - 1))
    out = np.zeros((len(states), A * (A - 1) // 2))
    for k, st in enumerate(states):
        allp = [(0, 0, 0)] + [pts[i] for i in st]
        out[k] = [1 / np.sqrt(sum((a[q] - b[q]) ** 2 for q in range(3))) for a, b in itertools.combinations(allp, 2)]
    return freeze(out)


def mean_inverse_distance(A: int, x: float, R2: int) -> float:
    """<1/|r_ij|> in the ground state, the same for every pair (the state is symmetric), units of 1/u"""
    _, v = ground(A, x, R2)
    return float((v ** 2) @ inverse_distances(A, R2).mean(axis=1))


def light_per_unit(alpha: float, rest_energy_over_kappa: float) -> float:
    """the light between two protons one raster unit apart, in units of kappa: e^2/(u kappa) = alpha sqrt(2 m c^2/(3 kappa)),
    from kappa = 3 hbar^2/(2 m u^2) (the walk's slow limit on the raster)"""
    return alpha * np.sqrt(2 * rest_energy_over_kappa / 3)


@disk_cache
def threshold(R2: int = 98, lo: float = 0.6, hi: float = 0.8) -> float:
    for _ in range(40):
        mid = (lo + hi) / 2
        if gain(2, mid, R2) > 0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


def light_nuclei(x_d: float, R2: tuple[int, int, int] = (98, 32, 8), pull=None) -> dict[str, float]:
    """bindings in units of kappa; pull(A, Z) -> pull per pair (default observer.nuclei.spin_isospin.pull_per_pair).
    put in: nucleon_spin_split (through the default pull)"""
    if pull is None:
        from physics.observer.nuclei import spin_isospin
        pull = spin_isospin.pull_per_pair
    per = {A: pull(A, Z) for A, Z in ((2, 1), (3, 1), (4, 2))}
    return {name: gain(A, x_d * per[A] / per[2], r2) for name, A, r2 in
            (("deuteron", 2, R2[0]), ("triton", 3, R2[1]), ("helium-4", 4, R2[2]))}


# ---------------------------------------------------------------- walkers of several kinds (runs 2359, 2360)

def region(R2: int) -> list[tuple[int, int, int]]:
    m = int(np.sqrt(R2)) + 1
    return [p for p in itertools.product(range(-m, m + 1), repeat=3) if sum(p) % 2 == 0 and sum(x * x for x in p) <= R2]


def walkers(sites: list, kinds: str) -> tuple[np.ndarray, dict[str, sp.csr_matrix], float]:
    idx = {s: i for i, s in enumerate(sites)}
    nbr = [[idx.get((s[0] + d[0], s[1] + d[1], s[2] + d[2]), -1) for d in NB] for s in sites]
    states = list(itertools.permutations(range(len(sites)), len(kinds)))
    code = {st: i for i, st in enumerate(states)}
    moves: dict[str, tuple[list[int], list[int]]] = {"N": ([], []), "e": ([], [])}
    for a, st in enumerate(states):
        occupant = {x: i for i, x in enumerate(st)}
        for i, x in enumerate(st):
            group = "e" if kinds[i] == "e" else "N"
            for y in nbr[x]:
                if y < 0:
                    continue
                j = occupant.get(y)
                if j is None:
                    new = st[:i] + (y,) + st[i + 1:]
                elif (kinds[i] == "e") != (kinds[j] == "e"):          # the electron and the nucleon swap places
                    lst = list(st)
                    lst[i], lst[j] = y, x
                    new = tuple(lst)
                else:
                    continue
                moves[group][0].append(a)
                moves[group][1].append(code[new])
    n = len(states)
    T = {}
    for g, (rows, cols) in moves.items():
        count = sum((k == "e") == (g == "e") for k in kinds)
        T[g] = sp.identity(n, format="csr") * count - sp.csr_matrix((np.full(len(rows), 1 / len(NB)), (rows, cols)), shape=(n, n))
    hop = np.zeros((len(sites), len(sites)))
    for i, ys in enumerate(nbr):
        for y in ys:
            if y >= 0:
                hop[i, y] = 1
    return np.array(states), T, 1 - np.linalg.eigvalsh(hop).max() / len(NB)


def pool(kind: str) -> list[tuple[int, ...]]:
    from physics.observer.nuclei import seesaws
    from physics.observer.nuclei import slots
    ks = seesaws.all_slots()
    return {"p": [seesaws.proton(k) for k in ks], "n": [seesaws.neutron(k) for k in ks], "h": list(slots.places()),
            "e": [seesaws.electron(k) for k in ks] + [seesaws.opposite(h) for h in slots.places()]}[kind]


def _own(r) -> int:
    from physics.observer.nuclei import day_split
    return sum(x * x for x in day_split.day(r))


@tick_cache()
def _pair_parts(a, b):
    from physics.observer.nuclei import day_split
    return day_split.pair_parts(a, b)


def day_force(sites: list, states: np.ndarray, roots: list, mu: tuple[float, float, float]) -> np.ndarray:
    from physics.observer.nuclei import day_split
    S = np.array(sites)
    D = np.full(len(states), float(sum(_own(r) for r in roots)))
    for i, j in itertools.combinations(range(len(roots)), 2):
        cc, aa, rest = _pair_parts(roots[i], roots[j])
        dif = S[states[:, i]] - S[states[:, j]]
        uniq, inv = np.unique(dif, axis=0, return_inverse=True)
        w = np.array([2 * (cc * day_split.spread(mu[0], tuple(u)) + aa * day_split.spread(mu[1], tuple(u))
                           + rest * day_split.spread(mu[2], tuple(u))) for u in uniq])
        D += w[inv.ravel()]
    return D


def root_choices(kinds: str) -> list[list]:
    """the distinct ways to give each walker a root of its kind (no root twice), up to reordering of alike walkers"""
    groups: dict[str, list[int]] = {}
    for i, k in enumerate(kinds):
        groups.setdefault(k, []).append(i)
    seen: dict = {}
    for combo in itertools.product(*[itertools.combinations(pool(k), len(ix)) for k, ix in groups.items()]):
        roots = [None] * len(kinds)
        for (k, ix), chosen in zip(groups.items(), combo):
            for i, r in zip(ix, chosen):
                roots[i] = r
        best = None
        for perm in itertools.product(*[itertools.permutations(ix) for ix in groups.values()]):
            order = [None] * len(kinds)
            for ix, pm in zip(groups.values(), perm):
                for a, b in zip(ix, pm):
                    order[a] = b
            key = tuple(tuple(np.round(_pair_parts(roots[order[a]], roots[order[b]]), 6))
                        for a, b in itertools.combinations(range(len(kinds)), 2))
            best = key if best is None or key < best else best
        seen.setdefault(best, roots)
    return list(seen.values())


@disk_cache
def _binding_cached(sites_t: tuple[tuple[int, ...], ...], kinds: str, kappa: float, mass_ratio: float,
                    mu: tuple[float, float, float]) -> float:
    sites = list(sites_t)
    states, T, e1 = walkers(sites, kinds)
    ne = kinds.count("e")
    best = -np.inf
    for roots in root_choices(kinds):
        D = day_force(sites, states, roots, mu)
        if kappa == 0:
            low = D.min()
        else:
            H = kappa * T["N"] + mass_ratio * kappa * T["e"] + sp.diags(D)
            low = np.linalg.eigvalsh(H.toarray())[0] if H.shape[0] <= 400 else sla.eigsh(H, k=1, which="SA", tol=1e-8)[0][0]
        best = max(best, sum(_own(r) for r in roots) + kappa * e1 * (len(kinds) - ne + mass_ratio * ne) - low)
    return float(best)


def binding(sites: list, kinds: str, kappa: float, mass_ratio: float, mu: tuple[float, float, float]) -> float:
    sites_t = tuple(tuple(int(c) for c in p) for p in sites)
    return _binding_cached(sites_t, str(kinds), float(kappa), float(mass_ratio),
                           (float(mu[0]), float(mu[1]), float(mu[2])))


# ---------------------------------------------------------------- two nucleons at zero energy (run 2370)

@disk_cache
def scattering_length(x: float, R2: int = 900, window: tuple[float, float] = (0.35, 0.7)) -> float:
    """the scattering length a (units of u) of two nucleons pulled by x on neighbouring places: the zero-energy solution of
    2 (1 - Hop/12) psi - x [neighbours] psi = 0 (no two on one place), psi = 1 beyond the ball |r|^2 <= R2, fitted to
    A + B/r on the shell window x R; a = -B/A"""
    pts = ball(R2)
    ix = {p: i for i, p in enumerate(pts)}
    rows, cols, vals = [], [], []
    rhs = np.zeros(len(pts))
    for i, p in enumerate(pts):
        r2 = sum(c * c for c in p)
        rows.append(i); cols.append(i); vals.append(2.0 - (x if r2 == 2 else 0.0))
        for d in NB:
            q = (p[0] + d[0], p[1] + d[1], p[2] + d[2])
            if q == (0, 0, 0):
                continue
            if q in ix:
                rows.append(i); cols.append(ix[q]); vals.append(-2.0 / len(NB))
            else:
                rhs[i] += 2.0 / len(NB)
    psi = sla.spsolve(sp.csr_matrix((vals, (rows, cols)), shape=(len(pts), len(pts))), rhs)
    r = np.sqrt([sum(c * c for c in p) for p in pts])
    R = np.sqrt(R2)
    sel = (r > window[0] * R) & (r < window[1] * R)
    A, B = np.linalg.lstsq(np.vstack([np.ones(sel.sum()), 1 / r[sel]]).T, psi[sel], rcond=None)[0]
    return float(-B / A)


def rms_distance(A: int, x: float, R2: int) -> float:
    """sqrt <|r_ij|^2> over pairs in the ground state, units of u"""
    _, v = ground(A, x, R2)
    return float(np.sqrt((v ** 2) @ (1 / inverse_distances(A, R2) ** 2).mean(axis=1)))


def nucleon_rest_energy() -> float:
    """m_N c^2 in MeV: the mean of the proton's and the neutron's rest energy (CODATA 2022; the PDG prints the same
    two values). The one source of the nucleon's energy for the walk's scale (labels' dials, observer.nuclei.nucleon_views)."""
    from physics.data import codata
    return (codata.value("proton mass energy equivalent in MeV")[0]
            + codata.value("neutron mass energy equivalent in MeV")[0]) / 2


def walk_scale(rest_energy: float, per: int | None = None) -> tuple[float, float]:
    """(kappa, u / (hbar/(m c))): the walk's scale is a day's share of the rest energy, kappa = m c^2/ℸ (CRY-NEW-174),
    and the raster's unit follows from kappa = 3 hbar^2/(2 m u^2): u = sqrt(3 ℸ/2) hbar/(m c) = 3 sqrt5 hbar/(m c)
    (modem.modulation.tick_laws.walk_scale). per: the divisor, ℸ unless given (run 2371 used 24, u = 6 hbar/(m c), as a count
    match; kept for its test)"""
    from physics.modem.modulation import tick_laws
    return tick_laws.walk_scale(rest_energy, per)
