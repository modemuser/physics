"""The levels of an atom or ion, Z = 1 to 36: the configurations one electron away from the ground and the levels of each
(run 2746).

  configuration_levels(z, cfg)   [(2S+1 L, J, E)] of one configuration, lowest first, E in E_h on the configuration's
                                 own Hartree-Fock energy: the repulsion of the electrons in its open subshells and each
                                 electron's spin-orbit coupling zeta_a l.s diagonalized together on the open subshells'
                                 modes, every determinant of the configuration (any number of open subshells);
  ground_level(z, charge)        (2S+1 L, J) of the lowest level over observer.atoms.valence's configuration (the ion's less the
                                 outermost electron) and every configuration one electron away from it: the package's
                                 own energies choose the ground configuration (lowest_level says where they move it);
  first_excited_by_multiplicity(z)   {2S+1: (2S+1 L, J, cm^-1)}: the lowest level of each multiplicity outside the ground
                                 term, over the same configurations;
  ground_intervals(z)            the ground term's fine-structure intervals, cm^-1, its levels in the order of energy;
  first_ionization(z)            observer.atoms.many_electron.first_ionization, eV, kept per atom.

How a level's energy is put together. The Hartree-Fock field of a configuration (observer.atoms.field.hartree_fock, its open
subshells filled one spin first) has the energy E_HF of the average over the determinants with those spins. The
repulsion inside the open subshells, with the Slater-Condon integrals

    R^k(ab; cd) = int int P_a(1) P_c(1) r_<^k / r_>^(k+1) P_b(2) P_d(2),
    <a m1, b m2 | 1/r12 | c m3, d m4> = sum_k c^k(l_a m1, l_c m3) c^k(l_d m4, l_b m2) R^k(ab; cd)

(c^k the Gaunt factor, observer.atoms.field.correlation.gaunt), and sum_a zeta_a l_a.s_a (zeta_a as in observer.atoms.spin_orbit, the
package's Dirac reduced by Foldy and Wouthuysen in the atom's own field) are diagonalized on the configuration's
determinants; the closed subshells add the same to every determinant. A level is then

    E = E_HF + e - <H>_ref,

e its eigenvalue and <H>_ref the mean of H's diagonal over the determinants of the field's spins. The fermion sign of the
modes (a swap of two electrons is -1, observer.quantum.fermions) is the sign of a determinant's spin-orbitals in their order;
tests/observer/atoms/test_nist_pins.py's guard checks that one open subshell gives observer.atoms.spin_orbit's levels exactly.

Standard physics used: Coulomb's 1/r (its multipoles), the central field, the fermion sign; the one-body spin-orbit
term of the package's Dirac. Not here: the two-body Breit-Pauli terms, correlation beyond one configuration (each
level is one configuration's), relativity in the field, the configurations' mixing.
"""
from __future__ import annotations

import functools
import hashlib
import itertools
import math
import pathlib
from fractions import Fraction
from typing import Any, Callable

import numpy as np

from physics import config
from physics.observer import si
from physics import cache as _cache

BORROWED_LAWS: tuple[str, ...] = ("law_coulomb_1_over_r", "law_pauli_antisymmetry")

LETTERS = "SPDFGHIKLMNOQRTUV"                            # L = 0, 1, 2, ..: the spectroscopists' letters (no J)
SPDF = "spdfg"
CM = si.convert(1, "E_h", "cm^-1")                        # one E_h in cm^-1

Config = tuple[tuple[str, int], ...]


# ------------------------------------------------------------------------------------------------ kept per atom

# The modules the levels import, directly or inside a function, down to the field and the modes (a change in one of them
# recomputes the levels; a change elsewhere in the package does not).
_SOURCES = ("observer/atoms/levels.py", "observer/atoms/valence.py", "observer/atoms/many_electron.py", "observer/atoms/spin_orbit.py", "observer/atoms/correlated.py",
            "observer/atoms/atom.py", "observer/atoms/on_the_net.py", "observer/atoms/field", "observer/atoms/walkers", "observer/quantum/fermions.py", "observer/quantum/walk.py",
            "observer/light/exchange.py", "data/codata.py", "math/alphabet.py", "observer/si.py", "math/units.py", "cache.py", "frozen.py", "math/counts.py")
# (not data/nist.py: the levels read no measured value; observer.atoms.valence reads NIST's table only for its measured readings)
# and the values of the settings they read (not config.py's text, which other runs change for settings of their own)
_SETTINGS = ("alpha_em", "coulomb_attraction", "ecg_basis", "electric_coupling", "entropic_constraint", "eps", "fk_alpha",
             "fk_dtau", "fk_sign_source", "g", "gravity_base_field", "mass_angle", "mass_ratio_mp_me", "net_levels_k",
             "net_potential", "place_order", "shell_drop", "thread_krylov")


def _code(src: str) -> bytes:
    """A module's code without its comments and docstrings (ast.dump): what the levels compute does not change when
    only their words do."""
    import ast
    tree = ast.parse(src)
    for node in ast.walk(tree):
        body = getattr(node, "body", None)
        if isinstance(body, list) and body and isinstance(body[0], ast.Expr) \
                and isinstance(body[0].value, ast.Constant) and isinstance(body[0].value.value, str):
            node.body = body[1:] or [ast.Pass()]
    return ast.dump(tree).encode()


@functools.lru_cache(maxsize=None)
def _sources_hash() -> str:
    """SHA-256 of the code of _SOURCES and the settings' values: the levels are kept on disk under it, so another run's
    change elsewhere in the package does not recompute them (physics.cache keys on the whole package)."""
    root = pathlib.Path(__file__).resolve().parents[2]
    h = hashlib.sha256()
    for s in _SOURCES:
        p = root / s
        for f in sorted(p.rglob("*.py")) if p.is_dir() else [p]:
            if "__pycache__" in f.parts or not f.exists():
                continue
            h.update(f.relative_to(root).as_posix().encode() + b"\0" + _code(f.read_text()) + b"\0")
    for k in _SETTINGS:
        try:
            h.update(f"{k}={config.get(k)!r}\0".encode())
        except KeyError:
            h.update(f"{k}=-\0".encode())
    return h.hexdigest()[:_cache._HASH_SIZE]


def kept(fn: Callable[..., Any]) -> Callable[..., Any]:
    """physics.cache.disk_cache, kept under the hash of the levels' own sources (_sources_hash), not the whole package's."""
    mem: dict[Any, Any] = {}
    qual = f"{fn.__module__}.{fn.__qualname__}"

    @functools.wraps(fn)
    def wrapper(*args: Any) -> Any:
        if not _cache._is_default_state():
            return _cache.freeze(fn(*args))
        if args in mem:
            return mem[args]
        key = _cache._disk_key(qual, args) if _cache._disk_enabled() else None
        path = _cache._cache_dir().parent / ("levels-" + _sources_hash()) / f"{key}.pkl" if key else None
        if path is not None:
            ok, val = _cache._read_disk(path)
            if ok:
                mem[args] = val
                return val
        val = _cache.freeze(fn(*args))
        mem[args] = val
        if path is not None:
            _cache._write_disk(path, val)
        return val
    return wrapper


# ------------------------------------------------------------------------------------------------ configurations

def _l(o: str) -> int:
    return SPDF.index(o[-1])


def _full(o: str) -> int:
    return 2 * (2 * _l(o) + 1)


def _outer(cfg: dict[str, int]) -> str:
    return max((o for o, k in cfg.items() if k), key=lambda o: (int(o[:-1]), _l(o)))


def freeze_config(cfg: dict[str, int]) -> Config:
    return tuple(sorted((o, k) for o, k in cfg.items() if k))


def j_text(J: Fraction) -> str:
    return str(J.numerator) if J.denominator == 1 else f"{J.numerator}/{J.denominator}"


def built(z: int, charge: int = 0) -> Config:
    """The ground configuration: observer.atoms.valence's for the neutral atom; the ion's loses the outermost electron (highest n,
    then highest l), as observer.atoms.many_electron.first_ionization takes it."""
    from physics.observer.atoms import valence
    cfg = dict(valence.built_configuration(z))
    for _ in range(charge):
        cfg[_outer(cfg)] -= 1
    return freeze_config(cfg)


def neighbours(cfg: Config) -> list[Config]:
    """The configurations one electron away: from an open subshell, an occupied subshell of the outermost n or the d
    below it, to an open subshell or an empty s, p or d of the outermost n, the next n, or the d below."""
    c = dict(cfg)
    n_out = int(_outer(c)[:-1])
    src = [o for o, k in c.items() if k and (k < _full(o) or int(o[:-1]) == n_out or o == f"{n_out - 1}d")]
    dst = [f"{n}{SPDF[l]}" for n in (n_out, n_out + 1) for l in range(min(n, 3))] + ([f"{n_out - 1}d"] if n_out >= 4 else [])
    out: list[Config] = []
    for a in src:
        for b in dst:
            if a == b or c.get(b, 0) >= _full(b):
                continue
            new = dict(c)
            new[a] -= 1
            new[b] = new.get(b, 0) + 1
            f = freeze_config(new)
            if f not in out and f != cfg:
                out.append(f)
    return out


# ------------------------------------------------------------------------------------------------ the levels of a configuration

def _orbitals(cfg: Config) -> list[tuple[int, int, int]]:
    """The open subshells' spin-orbitals (subshell index, m, spin 0 up 1 down), in their order."""
    open_ = [o for o, k in cfg if 0 < k < _full(o)]
    return [(a, m, s) for a, o in enumerate(open_) for m in range(-_l(o), _l(o) + 1) for s in (0, 1)]


def _sign(det: int, p: int) -> int:
    """(-1)^(number of occupied spin-orbitals before p): the fermion sign of moving a mode past those in front of it."""
    return -1 if bin(det & ((1 << p) - 1)).count("1") % 2 else 1


def _annihilate(det: int, p: int) -> tuple[int, int]:
    if not det >> p & 1:
        return 0, 0
    return _sign(det, p), det & ~(1 << p)


def _create(det: int, p: int) -> tuple[int, int]:
    if det >> p & 1:
        return 0, 0
    return _sign(det, p), det | (1 << p)


def _determinants(cfg: Config, orb: list[tuple[int, int, int]]) -> list[int]:
    open_ = [(o, k) for o, k in cfg if 0 < k < _full(o)]
    per = [[i for i, (a, _, _) in enumerate(orb) if a == idx] for idx in range(len(open_))]
    dets = []
    for choice in itertools.product(*(itertools.combinations(per[i], k) for i, (_, k) in enumerate(open_))):
        dets.append(sum(1 << p for grp in choice for p in grp))
    return dets


@functools.lru_cache(maxsize=None)
def _gaunt(l: int, m: int, k: int, lp: int, mp: int) -> float:
    from physics.observer.atoms.field.correlation import gaunt
    return float(gaunt(l, m, k, lp, mp))


def _field(z: int, cfg: Config) -> dict[str, Any]:
    from physics.observer.atoms.field import hartree_fock as X
    return X.solve(z, X.hund(dict(cfg)))


def _radial(st: dict[str, Any], o: str) -> np.ndarray:
    """P_nl on the grid: the spin-up channel's (the field fills each open subshell's up spin first)."""
    n, l = int(o[:-1]), _l(o)
    return st["coef"][(l, 0)][:, n - l - 1] @ st["basis"].l(l)["chi"]


def _zeta(z: int, st: dict[str, Any], P: np.ndarray) -> float:
    """zeta = 2 s alpha^2 int P^2 (Z - N_others(r))/r^3 dr (observer.atoms.spin_orbit.zeta, on this configuration's field)."""
    from physics.observer.atoms.spin_orbit import foldy_wouthuysen
    b = st["basis"]
    rho = sum(q * Q * Q for _, _, q, Q in st["orbitals"])
    inside = lambda f: np.cumsum(f * b.w) - 0.5 * f * b.w
    others = inside(rho) - inside(P * P)
    alpha = float(config.get("alpha_em"))
    s = foldy_wouthuysen()["spin_orbit"]
    return float(2 * s * alpha * alpha * np.sum(P * P * (z - others) / b.r ** 3 * b.w))


@kept
def configuration_levels(z: int, cfg: Config) -> tuple[tuple[str, str, float], ...]:
    """[(2S+1 L, J, E in E_h)] of the configuration's levels, lowest first (module docstring); () where the
    configuration's field does not settle (observer.atoms.field.hartree_fock raises), so that is kept too."""
    from physics.observer.atoms.field import hartree_fock as X
    try:
        st = _field(z, cfg)
    except RuntimeError:
        return ()
    open_ = [o for o, k in cfg if 0 < k < _full(o)]
    if not open_:
        return (("1S", "0", float(st["E"])),)
    b = st["basis"]
    P = [_radial(st, o) for o in open_]
    ls = [_l(o) for o in open_]
    orb = _orbitals(cfg)
    dets = _determinants(cfg, orb)
    index = {d: i for i, d in enumerate(dets)}
    N = len(dets)

    R: dict[tuple[int, int, int, int, int], float] = {}

    def rk(k: int, a: int, bb: int, c: int, d: int) -> float:
        key = (k, a, bb, c, d)
        if key not in R:
            R[key] = float(np.sum(P[a] * P[c] * X._yk(b, P[bb] * P[d], k) * b.w))
        return R[key]

    def two(p: int, q: int, r: int, t: int) -> float:
        """<pq|1/r12|rt>"""
        (a, m1, s1), (bb, m2, s2), (c, m3, s3), (d, m4, s4) = orb[p], orb[q], orb[r], orb[t]
        if s1 != s3 or s2 != s4 or m1 + m2 != m3 + m4:
            return 0.0
        tot = 0.0
        for k in range(0, 2 * max(ls) + 1):
            g = _gaunt(ls[a], m1, k, ls[c], m3) * _gaunt(ls[d], m4, k, ls[bb], m2)
            if g:
                tot += g * rk(k, a, bb, c, d)
        return tot

    H = np.zeros((N, N))
    by_sub = [[i for i, (a, _, _) in enumerate(orb) if a == x] for x in range(len(open_))]
    for j, det in enumerate(dets):
        occ = [p for p in range(len(orb)) if det >> p & 1]
        for r, t in itertools.permutations(occ, 2):
            s_r, d1 = _annihilate(det, r)
            s_t, d2 = _annihilate(d1, t)
            for ab in {(orb[r][0], orb[t][0]), (orb[t][0], orb[r][0])}:
                for p in by_sub[ab[0]]:
                    if orb[p][2] != orb[r][2]:
                        continue
                    for q in by_sub[ab[1]]:
                        if orb[q][2] != orb[t][2] or orb[p][1] + orb[q][1] != orb[r][1] + orb[t][1]:
                            continue
                        v = two(p, q, r, t)
                        if not v:
                            continue
                        s_q, d3 = _create(d2, q)
                        if not s_q:
                            continue
                        s_p, d4 = _create(d3, p)
                        if not s_p:
                            continue
                        H[index[d4], j] += 0.5 * v * s_r * s_t * s_q * s_p

    def one(matrix: Callable[[tuple[int, int, int], tuple[int, int, int]], float]) -> np.ndarray:
        """a one-body operator sum_pq <p|o|q> a+_p a_q on the determinants (p, q in one subshell)"""
        O = np.zeros((N, N))
        for j, det in enumerate(dets):
            for q in range(len(orb)):
                s_q, d1 = _annihilate(det, q)
                if not s_q:
                    continue
                for p in by_sub[orb[q][0]]:
                    v = matrix(orb[p], orb[q])
                    if not v:
                        continue
                    s_p, d2 = _create(d1, p)
                    if s_p:
                        O[index[d2], j] += v * s_q * s_p
        return O

    def lplus(x: tuple[int, int, int], y: tuple[int, int, int]) -> float:
        l = ls[y[0]]
        return math.sqrt(l * (l + 1) - y[1] * (y[1] + 1)) if x[1] == y[1] + 1 and x[2] == y[2] else 0.0

    def splus(x: tuple[int, int, int], y: tuple[int, int, int]) -> float:
        return 1.0 if x[1] == y[1] and x[2] == 0 and y[2] == 1 else 0.0

    def lz(x: tuple[int, int, int], y: tuple[int, int, int]) -> float:
        return float(x[1]) if x == y else 0.0

    def sz(x: tuple[int, int, int], y: tuple[int, int, int]) -> float:
        return (0.5 if x[2] == 0 else -0.5) if x == y else 0.0

    Lp, Sp, Lz, Sz = one(lplus), one(splus), one(lz), one(sz)
    zetas = [_zeta(z, st, Pa) for Pa in P]

    def ls_op(x: tuple[int, int, int], y: tuple[int, int, int]) -> float:
        """zeta_a l.s = zeta_a (l_z s_z + (l_+ s_- + l_- s_+)/2) on one subshell"""
        if x[0] != y[0]:
            return 0.0
        l, (_, m1, s1), (_, m2, s2) = ls[x[0]], x, y
        if (m1, s1) == (m2, s2):
            return zetas[x[0]] * m1 * (0.5 if s1 == 0 else -0.5)
        if m1 == m2 + 1 and s1 == 1 and s2 == 0:                       # l_+ s_-
            return zetas[x[0]] * 0.5 * math.sqrt(l * (l + 1) - m2 * (m2 + 1))
        if m1 == m2 - 1 and s1 == 0 and s2 == 1:                       # l_- s_+
            return zetas[x[0]] * 0.5 * math.sqrt(l * (l + 1) - m1 * (m1 + 1))
        return 0.0

    Htot = H + one(ls_op)
    Htot = (Htot + Htot.T) / 2
    Jp = Lp + Sp
    Jz = Lz + Sz
    J2 = Jp.T @ Jp + Jz @ Jz + Jz
    L2 = Lp.T @ Lp + Lz @ Lz + Lz
    S2 = Sp.T @ Sp + Sz @ Sz + Sz

    up, down = zip(*(X.hund(dict(cfg))[o] for o in open_))
    ref = [i for i, d in enumerate(dets)
           if all(sum(1 for p in by_sub[x] if d >> p & 1 and orb[p][2] == 0) == up[x] for x in range(len(open_)))]
    shift = float(st["E"]) - float(np.mean(np.diag(Htot)[ref]))

    e, v = np.linalg.eigh(Htot)
    odd = sum(k for o, k in cfg if 0 < k < _full(o)) % 2                # half-whole S and J for an odd count of electrons
    out: list[tuple[str, str, float]] = []
    i = 0
    while i < N:
        x = v[:, i]
        J = _quantum(float(x @ J2 @ x), odd)
        S = _quantum(float(x @ S2 @ x), odd)                          # S and L: the nearest, where spin-orbit mixes terms
        L = _quantum(float(x @ L2 @ x), 0)
        out.append((f"{int(2 * S) + 1}{LETTERS[int(L)]}", j_text(J), float(e[i]) + shift))
        i += int(2 * J + 1)
    return tuple(out)


def _quantum(x2: float, odd: int) -> Fraction:
    """x from x(x + 1) = x2: the nearest half-whole number (odd = 1) or whole number (odd = 0)."""
    x = (-1 + math.sqrt(1 + 4 * max(x2, 0.0))) / 2
    return Fraction(2 * math.floor(x - odd / 2 + 0.5) + odd, 2)


# ------------------------------------------------------------------------------------------------ the targets' quantities

def _candidates(z: int, charge: int = 0) -> list[Config]:
    """The ground configuration (observer.atoms.valence's) and its neighbours whose field settles."""
    return [c for c in [built(z, charge)] + neighbours(built(z, charge)) if configuration_levels(z, c)]


def _ground(z: int, charge: int = 0) -> tuple[Config, str, str, float]:
    """(configuration, 2S+1 L, J, E in E_h) of the lowest level over the candidates: the package's own energies choose
    the ground configuration (observer.atoms.valence's is the screened field's reading, kept as the first candidate)."""
    best: tuple[Config, str, str, float] | None = None
    for c in _candidates(z, charge):
        t, j, e = configuration_levels(z, c)[0]
        if best is None or e < best[3]:
            best = (c, t, j, e)
    assert best is not None
    return best


def ground_level(z: int, charge: int = 0) -> tuple[str, str]:
    """(2S+1 L, J) of the ground level: the lowest level over the ground configuration and its neighbours."""
    _, t, j, _ = _ground(z, charge)
    return t, j


def ground_intervals(z: int) -> tuple[float, ...]:
    """The ground term's intervals, cm^-1: E_1 - E_0, E_2 - E_1, .. of its levels in the order of energy."""
    cfg, t0, _, _ = _ground(z)
    e = [E for t, _, E in configuration_levels(z, cfg) if t == t0]
    return tuple((b - a) * CM for a, b in zip(e, e[1:]))


def first_excited_by_multiplicity(z: int) -> dict[int, tuple[str, str, float]]:
    """{2S+1: (2S+1 L, J, cm^-1 above the ground level)}: the lowest level of each multiplicity outside the ground term,
    over the ground configuration and its neighbours."""
    g, t0, _, e0 = _ground(z)
    cands = []
    for c in _candidates(z):
        cands += [(t, j, e) for t, j, e in configuration_levels(z, c) if not (c == g and t == t0)]
    out: dict[int, tuple[str, str, float]] = {}
    for t, j, e in sorted(cands, key=lambda r: r[2]):
        out.setdefault(int(t[:-1]), (t, j, (e - e0) * CM))
    return dict(sorted(out.items()))


def lowest_level(z: int, charge: int = 0) -> tuple[Config, str, str, float]:
    """(configuration, 2S+1 L, J, cm^-1 relative to the lowest level of observer.atoms.valence's configuration) of the ground
    level: where the package's own energies move the ground configuration away from observer.atoms.valence's (Cr, Cu)."""
    c, t, j, e = _ground(z, charge)
    return c, t, j, (e - configuration_levels(z, built(z, charge))[0][2]) * CM


@kept
def first_ionization(z: int) -> float:
    """observer.atoms.many_electron.first_ionization(z), eV, kept under the atoms' own sources."""
    from physics.observer.atoms import many_electron
    return float(many_electron.first_ionization(z))
