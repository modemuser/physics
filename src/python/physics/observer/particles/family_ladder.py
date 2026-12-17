"""The family ladder (run 2604): the place set aside and the tick's hand, tested for three family values.

A family (convention C1, particles.in_family, observer.particles.mixing): ring place k0 = 0 is set aside; family j is Q(j), u^c(j),
e^c(j) on place j and d^c({0, j}), L({0, j}) on the pair; the families are j = 1, 2, 3, and {0, 4} is the set-aside
pair. A mass joins a doublet a to a right-handed singlet b of the same charge: L with e, Q(-1/3) with d, Q(2/3) with u
(masses.mass_tables); the package's law is the lifted day of the standing doublets, whose block on the families is
mixing.family_matrix (rows: family i's right-handed root; columns: family j's doublet).

1. What a mass couples. Each root through the modem: its pieces on the screen and the window (the two planes of the
   carrier of five, modem.translation.families_from_the_side), written a + b phi, and its seesaw (E, u) = (E_even + E_odd,
   (E_even - E_odd)/E) (modem.translation.momentum.seesaw). The places along the tick (which cycles 0 -> 1 -> 2 -> 3 -> 4): forward
   steps from 0, forward steps to 4, steps on the ring from 0 either way.

2. The hand. The tick runs one way; the directed number of two roots is

       h(a, b) = <a, w b> - <b, w a>                       (h(b, a) = -h(a, b); w^-1 would give -h)

   The lifted tick S E_a = eta(a) E_(w a) (modem.screen.feynman) carries signs; along an open walk a -> w^n a the sign
   prod_t eta(w^t a) changes under a change of the lift's gauge, eta'(a) = eta(a) chi(a) chi(w a) with chi a character
   of the root lattice (chi(a) = prod_i c_i^(a_i), c_i = +-1; S' = chi S chi, again a lift), by chi(a) chi(w^n a); a
   closed walk (the day) keeps its sign.

3. One value per family. The families' table M has zero diagonal, entries +-ENTRY and the cycle invariant
   M12 M23 M31 / (M13 M32 M21) = -1. For a 3 x 3 table with zero diagonal and entries a, b, c on the three pairs of
   families, equal in size on both entries of a pair and with cycle invariant -1, M is antisymmetric up to signs of
   rows and columns, and

       det(x - M M^T) = x (x - a^2 - b^2 - c^2)^2                                  (masses (r, r, 0))

   so every undirected weighting keeps two equal masses and one massless; a weighting by roots, F M G with F, G
   diagonal, keeps det = det F det M det G = 0, the lightest massless. Only a weight on the entries that differs on
   the two entries of a pair can lift both; the hand is such a number.

4. The colours: every invariant is computed per colour and compared.

Nothing is put in beyond the package's labels, the tick and its lift, the standing doublets (masses.standing_higgs)
and convention C1. Measured masses come from data.pdg (through mass_law_guesses.measured_masses).
"""
from __future__ import annotations

import math
from collections.abc import Mapping
from fractions import Fraction
from functools import lru_cache
from typing import Callable, Sequence

import numpy as np

from physics.cache import freeze
import sympy as sp

from physics.math import kind as P
from physics.math.e8 import INDEX, ROOTS, Root, act, inner
from physics.machine.tick import DAY, tick_matrix
from physics.modem.translation import families_from_the_side as FS
from physics.modem.translation import momentum as Mm
from physics.observer.particles import composites as C
from physics.modem.screen import feynman as F
from physics.observer.particles import mass_law_guesses as MLG
from physics.observer.particles import mixing as X
from physics.observer import dictionary

K0 = X.K0
FAMILIES = X.FAMILIES
COLOURS = X.COLOURS
SECTORS: dict[str, tuple[str, str]] = {"leptons": ("L", "e^c"), "down": ("Q", "d^c"), "up": ("Q", "u^c")}  # (doublet, singlet)
X_ = sp.Symbol("x")
HAND_WEIGHTS = sp.symbols("w_m w_0 w_p")      # the weights of the hand -1, 0, +1


# ---- the roots --------------------------------------------------------------------------------------------------------

def colours(sector: str) -> tuple:
    return (None,) if sector == "leptons" else COLOURS


def _col(sector: str, colour: int | None) -> int | None:
    return None if sector == "leptons" else (COLOURS[0] if colour is None else colour)


def doublet(sector: str, j: int, colour: int | None = None) -> P.Particle:
    """Family j's doublet root of the sector's charge (mixing.doublet_root)."""
    return X.doublet_root(sector, j, _col(sector, colour))[0]


def right(sector: str, j: int, colour: int | None = None) -> P.Particle:
    """Family j's right-handed singlet root: e, d or u (mixing.right_roots)."""
    return X.right_roots(sector, j, _col(sector, colour))


def singlet(sector: str, j: int, colour: int | None = None) -> P.Particle:
    """Family j's left-handed singlet: e^c, d^c or u^c (the conjugate of the right-handed root)."""
    return right(sector, j, colour).conjugate()


@lru_cache(maxsize=1)
def _one_place() -> frozenset[str]:
    return frozenset(n for s in SECTORS for n, p in ((SECTORS[s][0], doublet(s, FAMILIES[0])),
                                                      (SECTORS[s][1], singlet(s, FAMILIES[0]))) if len(p.places) == 1)


def __getattr__(name: str):
    if name == "ENTRY":
        return X.ENTRY
    if name == "ONE_PLACE":
        return _one_place()
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


# ---- 1. the places and the shares -------------------------------------------------------------------------------------

def cycle() -> tuple[int, ...]:
    return FS.place_cycle()


def set_aside() -> tuple[int, ...]:
    return tuple(k for k in cycle() if k not in FAMILIES)


def forward_distance(j: int) -> int:
    """Ticks from the set-aside place K0 to j, the way the tick runs."""
    c = cycle()
    return (c.index(j) - c.index(K0)) % len(c)


def backward_distance(j: int) -> int:
    """Ticks from j to the other set-aside place, the way the tick runs (the mirror of forward_distance)."""
    c = cycle()
    (other,) = [k for k in set_aside() if k != K0]
    return (c.index(other) - c.index(j)) % len(c)


def ring_distance(j: int) -> int:
    n = forward_distance(j)
    return min(n, len(cycle()) - n)


@lru_cache(maxsize=None)
def root_invariants(root: Root) -> Mapping:
    """screen, window: |P v|^2 on the two planes of five as (a, b), a + b phi; E = E_even + E_odd and u of the seesaw."""
    pn = FS.piece_norms(root)
    h = Mm.seesaw(root)
    return freeze({"screen": FS.in_phi(pn[FS.SCREEN]), "window": FS.in_phi(pn[FS.WINDOW]), "E": h.B, "u": h.u})


def sector_invariants(sector: str, colour: int | None = None) -> dict[int, dict[str, dict]]:
    return {j: {"doublet": root_invariants(doublet(sector, j, colour).root),
                "singlet": root_invariants(singlet(sector, j, colour).root)} for j in FAMILIES}


def partition(values: dict[int, object]) -> tuple[tuple[int, ...], ...]:
    """The families grouped by equal values, each group sorted, groups by their first family."""
    groups: dict[object, list[int]] = {}
    for j, v in values.items():
        groups.setdefault(v, []).append(j)
    return tuple(sorted(tuple(sorted(g)) for g in groups.values()))


def splits(sector: str, colour: int | None = None) -> dict[tuple[str, str], tuple[tuple[int, ...], ...]]:
    inv = sector_invariants(sector, colour)
    return {(role, key): partition({j: inv[j][role][key] for j in FAMILIES})
            for role in ("doublet", "singlet") for key in ("screen", "window", "E", "u")}


def own_pair_sides(sector: str, j: int, colour: int | None = None) -> tuple[int, int]:
    """(E_e, E_o) of the family's own doublet and right-handed root fused into one vector (composites' whole rule);
    the holon's mass law reads m^2 = 4 E_e E_o."""
    return C.sides(C.vsum((doublet(sector, j, colour).root, right(sector, j, colour).root)))


# ---- 2. the hand ------------------------------------------------------------------------------------------------------

@lru_cache(maxsize=1)
def _w() -> np.ndarray:
    return freeze(np.array(tick_matrix(), dtype=np.int64))


def hand(a: Sequence[int], b: Sequence[int]) -> int:
    """h(a, b) = <a, w b> - <b, w a>."""
    w = _w()
    wa = tuple(int(v) for v in w @ np.array(a))
    wb = tuple(int(v) for v in w @ np.array(b))
    return inner(tuple(a), wb) - inner(tuple(b), wa)


def own_pair_hand(sector: str, j: int, colour: int | None = None) -> int:
    return hand(doublet(sector, j, colour).root, right(sector, j, colour).root)


def table_hands(sector: str, colour: int | None = None) -> dict[tuple[int, int], int]:
    """(i, j) -> h(family j's doublet, family i's right-handed root), i != j: the hand on each entry of the table."""
    return {(i, j): hand(doublet(sector, j, colour).root, right(sector, i, colour).root)
            for i in FAMILIES for j in FAMILIES if i != j}


def _eta(eta: Sequence[int] | None) -> Sequence[int]:
    return F.tick_signs(DAY) if eta is None else eta


def path_sign(root: Root, n: int, eta: Sequence[int] | None = None) -> int:
    """prod_{t < n} eta(w^t a): the sign the lifted tick puts on E_a over n ticks."""
    e, perm = _eta(eta), F.tick_perm()
    i, s = INDEX[tuple(root)], 1
    for _ in range(n):
        s *= e[i]
        i = int(perm[i])
    return s


def day_sign(root: Root, eta: Sequence[int] | None = None) -> int:
    return path_sign(root, DAY, eta)


@lru_cache(maxsize=1)
def walk_power() -> int:
    """The least p with w^p moving every root's places one step along the cycle and keeping its force weight."""
    perm, c = F.tick_perm(), cycle()
    step = {k: c[(c.index(k) + 1) % len(c)] for k in c}
    idx = np.arange(len(ROOTS))
    for p in range(1, DAY + 1):
        idx = perm[idx]
        ok = True
        for r, i in zip(ROOTS, idx):
            a, b = P.particle(r), P.particle(ROOTS[int(i)])
            if a.places and (a.force != b.force or set(b.places) != {step[k] for k in a.places}):
                ok = False
                break
        if ok:
            return p
    raise ValueError("no power of the tick steps the ring alone")


def walk_root(name: str) -> P.Particle:
    """The first left-handed root of the name on the set-aside place K0."""
    return next(p for p in P.all_particles() if dictionary.name(p) == name and p.hand == 1 and p.places == (K0,))


def walk_sign(name: str, j: int, eta: Sequence[int] | None = None) -> int:
    """The lifted tick's sign along the walk from the name's root at K0 to place j: w^(p d), d = forward_distance(j)."""
    return path_sign(walk_root(name).root, walk_power() * forward_distance(j), eta)


def character(c: Sequence[int]) -> Callable[[Root], int]:
    """chi(a) = prod_i c_i^(a_i), c_i = +-1 on the simple roots."""
    return lambda a: int(np.prod([ci if ai % 2 else 1 for ci, ai in zip(c, a)]))


def lift_in_gauge(c: Sequence[int]) -> tuple[int, ...]:
    """eta'(a) = eta(a) chi(a) chi(w a): the lift conjugated by the character."""
    chi, eta, perm = character(c), F.tick_signs(DAY), F.tick_perm()
    return tuple(int(eta[i] * chi(r) * chi(ROOTS[int(perm[i])])) for i, r in enumerate(ROOTS))


def is_lift(eta: Sequence[int]) -> bool:
    """The rules of an automorphism (feynman): eta(a + b) = eta(a) eta(b) eps(w a, w b) eps(a, b) whenever a + b is a
    root, eta(-a) = eta(a) eps(a, -a) eps(w a, -w a)."""
    w = tick_matrix()
    img = {r: act(w, r) for r in ROOTS}
    e = {r: eta[i] for i, r in enumerate(ROOTS)}
    for a in ROOTS:
        na = -Root(a)
        if e[na] != e[a] * F.eps(a, na) * F.eps(img[a], img[na]):
            return False
        for b in ROOTS:
            s = Root(a) + b
            if s in e and e[s] != e[a] * e[b] * F.eps(img[a], img[b]) * F.eps(a, b):
                return False
    return True


# ---- 3. one value per family ------------------------------------------------------------------------------------------

def family_table(sector: str, colour: int | None = None) -> sp.Matrix:
    """The package's law on the families: mixing.family_matrix, whole numbers."""
    M = X.family_matrix(sector, colour=_col(sector, colour) if sector != "leptons" else COLOURS[0])
    return sp.Matrix([[int(round(float(v))) for v in row] for row in M])


def cycle_invariant(M: sp.Matrix) -> Fraction:
    return Fraction(int(M[0, 1] * M[1, 2] * M[2, 0]), int(M[0, 2] * M[2, 1] * M[1, 0]))


def mass_polynomial(M: sp.Matrix) -> sp.Expr:
    """det(x - M M^T): its roots are the masses squared."""
    return sp.expand((M * M.T).charpoly(X_).as_expr())


def _pair_weighted(M: sp.Matrix) -> tuple[sp.Matrix, sp.Expr]:
    n = M.shape[0]
    w = {(i, j): sp.Symbol(f"w{min(i, j)}{max(i, j)}") for i in range(n) for j in range(n) if i != j}
    Mw = sp.Matrix(n, n, lambda i, j: M[i, j] * w[(i, j)] if i != j else M[i, j])
    r2 = sum((Mw[i, j] ** 2 for i in range(n) for j in range(n)), sp.Integer(0)) / 2
    return Mw, r2


def pair_weighting_keeps_the_pair(M: sp.Matrix) -> bool:
    """Weights w_ij = w_ji (symbols): det(x - M' M'^T) = x (x - r^2)^2, r^2 half the sum of the squared entries."""
    Mw, r2 = _pair_weighted(M)
    return sp.expand(mass_polynomial(Mw) - X_ * (X_ - r2) ** 2) == 0


def root_weighting_keeps_the_zero(M: sp.Matrix) -> bool:
    """det(F M G) = 0 for any diagonal F, G (symbols): a weighting by roots keeps a massless state."""
    n = M.shape[0]
    Fm = sp.diag(*sp.symbols(f"f0:{n}"))
    Gm = sp.diag(*sp.symbols(f"g0:{n}"))
    return sp.expand((Fm * M * Gm).det()) == 0


def screen_weighted_masses_squared(sector: str, colour: int | None = None) -> tuple[sp.Expr, ...]:
    """The table with each column (family j's doublet) weighted by its screen share: the masses squared, ascending."""
    a = [root_invariants(doublet(sector, j, colour).root)["screen"] for j in FAMILIES]
    phi = FS.golden()
    g = sp.diag(*[sp.Rational(x.numerator, x.denominator) + sp.Rational(y.numerator, y.denominator) * phi for x, y in a])
    M = family_table(sector, colour) * g
    ev = [sp.nsimplify(sp.simplify(v)) for v, m in (M.T * M).eigenvals().items() for _ in range(m)]
    return tuple(sorted(ev, key=lambda v: float(v)))


def hand_weighted_determinant(sector: str, colour: int | None = None) -> sp.Expr:
    """det of the table with each entry (i, j) times w(h(i, j)), w(-1), w(0), w(+1) the symbols HAND_WEIGHTS."""
    M, h = family_table(sector, colour), table_hands(sector, colour)
    w = dict(zip((-1, 0, 1), HAND_WEIGHTS))
    n = len(FAMILIES)
    Mw = sp.Matrix(n, n, lambda i, j: M[i, j] * w[h[(FAMILIES[i], FAMILIES[j])]] if i != j else M[i, j])
    return sp.expand(Mw.det())


def hand_weights_of_the_day() -> set[int]:
    """The weights the day gives the table on the ticks that carry it (mixing.tick_profile): one value."""
    return {k for s in SECTORS for k in X.tick_profile(s) if k}


def family_labels() -> dict[int, tuple[tuple[Fraction, Fraction], tuple[Fraction, Fraction]]]:
    """j -> (screen share of the family weight lambda_j, screen share of the lepton pair root L({0, j})), as (a, b)."""
    lam = FS.family_weights()
    return {j: (FS.in_phi(FS.piece_norms(lam[j])[FS.SCREEN]), root_invariants(doublet("leptons", j).root)["screen"])
            for j in FAMILIES}


def package_masses(sector: str, colour: int | None = None) -> tuple[float, ...]:
    """The masses of the package's law on the families, ascending."""
    M = np.array(family_table(sector, colour).tolist(), dtype=float)
    return tuple(float(v) for v in np.sort(np.linalg.svd(M, compute_uv=False)))


def measured_log_steps(sector: str) -> tuple[float, float]:
    """(ln m_2/m_1, ln m_3/m_2) of the sector's measured masses (leptons pole, quarks at one scale), ascending."""
    meas = MLG.measured_masses()
    m = sorted(meas[pid] for pid in MLG.FAMILY[sector])
    return math.log(m[1] / m[0]), math.log(m[2] / m[1])


# ---- the hand in time: the day's corners in time order (observer.particles.mixing_broken, run 2585) -----------------------------

def time_ordered(sector: str, reading: str, turn_index: int = 0) -> tuple[tuple[float, ...], tuple[int, ...]]:
    """The families' table of the corners of the standing doublets taken in time order, the later corner acting last
    (mixing_broken.history_tables, standing set H, the families' own singlets, turn mixing_broken.turns()[turn_index]):
    (masses ascending over the heaviest, the family with the largest share in each mass state, ascending)."""
    from physics.observer.particles import mixing_broken as B
    key = (B.STANDING_SETS[0], reading, B.turns()[turn_index], FAMILIES, B.PARTNERS[0])
    Mu, Md = B.history_tables(*key)
    s, U = X.left_basis(Mu if sector == "up" else Md)
    top = s[-1] if s[-1] else 1
    return tuple(float(v / top) for v in s), tuple(FAMILIES[int(np.argmax(np.abs(U[:, k]) ** 2))] for k in range(len(s)))
