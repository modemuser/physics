"""Light and bodies by one rule: how often their chronons meet (run 2728; the modem's since run 2743).

The rule is the adopted definition (BOT-092, MAT-077): light is a pair of chronons far apart that meet only where it is
sent out and where it is taken in, along the way one chronon that meets nothing; a body is chronons that keep meeting,
and the more rarely they meet the lighter it is. Read on the raster's own hop, with nothing acted at a meeting (a meeting
is only read: two chronons at one place on the four links):

    x_i(t + 1) = x_i(t) + g(w^t a_i) n_(t mod 4),     g(a) = <w a, theta>,                       (the hop, raster.HOP)
    they meet at tick t   <=>   x_i(t) = x_j(t),
    a body    the relative drift over a period is nought, D60(a_i) = D60(a_j): they keep meeting, nu = meetings a tick;
    light     the relative drift is not nought: after the tick they were sent out on, they never meet again, nu = 0.

Reading the rest energy as a frequency, m c^2 = h nu (de Broglie 1924, Compton's frequency), a body's mass is how often
its chronons meet, and light, whose halves meet nothing along the way, is massless.

Two readings ride on the rule where they fit (the owner, 16 Dec: readings go into the code and are tested against the
textbooks, tests/machine/test_light_lead.py):
  (a) the light a pair (a, -a) makes is the W pair travelling apart with the Cartan direction carried: two halves
      L(H, e), polarisation H = +-a, moving as e u2 in the tick's frame (u2 the period-2 clock, w u2 = -u2), e = sign(a)
      the raster's own sign (modem.stack.signs); the meeting `meet` is its own inverse (two such lights meeting give the
      pair back), keeps the weight sum (nought), the polarisation sum and the move;
  (b) a state's frequency is the turn the one shared i makes on it a tick: the tick's eigenvalues e^(2 pi i nu) on the
      Cartan, nu in {0, 1/2, 1/3, 1/5, 2/5} (frequencies); a light on +-u2 turns at nu = 1/2.
  (d) the energy form the mathematics forces: the only quadratic form on the Cartan kept by W(E8) is the Killing form
      <v, v> (invariant_forms_dimension), and the clock weights that give the light u2 the energy of every root are
      all equal (balancing_weights): energy(v) = <v, v>, 2 on every root.

What is put in: nothing new. The sign e is the raster's (the package's positive system, run 2722); the tests show no
target reads it. The ledger of everything put in, borrowed or hidden that touches light is LEDGER.

Finding two chronons at one place is the modem's (the owner, 16 Dec: the machine only ticks); the free hop, the null
movers, the energy form and the frequencies are the machine's (modem.screen.photon), read here.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Any, Callable, Sequence

import numpy as np
from numpy.typing import NDArray

from physics.math import e8
from physics.math.counts import DAY, RANK, ROOT_COUNT
from physics.modem.screen import raster as E
from physics.modem.screen.photon import PERIOD, energy, mean_frequency, moves_null, places
from physics.modem.screen import meetings as M


# ================================================================================================ the one rule (c)


def meeting_ticks(roots: Sequence[int], ticks: int = PERIOD, start: int = 0) -> list[int]:
    """The ticks 1..ticks after which some two of the chronons are at one place."""
    x = places(roots, ticks, start)[1:]                                  # (ticks, n, 4)
    n = x.shape[1]
    met = np.zeros(ticks, dtype=bool)
    for i in range(n - 1):
        met |= (x[:, i + 1:, :] == x[:, i:i + 1, :]).all(axis=2).any(axis=1)
    return [int(t) + 1 for t in np.flatnonzero(met)]


def _meeting_ticks_by_rows(roots: Sequence[int], ticks: int = PERIOD, start: int = 0) -> list[int]:
    """meeting_ticks, tick by tick as sets of places (the reference)."""
    x = places(roots, ticks, start)
    out = []
    for t in range(1, ticks + 1):
        rows = {tuple(v) for v in x[t].tolist()}
        if len(rows) < len(roots):
            out.append(t)
    return out


def keeps_meeting(roots: Sequence[int], start: int = 0) -> bool:
    """A body: every two of the chronons have one drift over a period (D60), so they meet again every period."""
    d = E.D60[start % 4][np.array(roots, dtype=np.int64)]
    return bool((d == d[0]).all())


def meeting_frequency(roots: Sequence[int], start: int = 0) -> Fraction:
    """nu: the share of the ticks of a period after which some two of the chronons are at one place; nought for light
    (they part and never meet again)."""
    if not keeps_meeting(roots, start):
        return Fraction(0)
    return Fraction(len(meeting_ticks(roots, PERIOD, start)), PERIOD)


def is_light(roots: Sequence[int], periods: int = 4, start: int = 0) -> bool:
    """Light (BOT-092): two chronons sent out from one place that never meet again (checked over `periods` periods),
    each travelling without ticking (moves_null)."""
    return (len(roots) == 2 and not keeps_meeting(roots, start) and not meeting_ticks(roots, periods * PERIOD, start)
            and all(moves_null(int(a), start) for a in roots))


def kind_of(roots: Sequence[int], start: int = 0) -> str:
    """The one rule: 'light' (two halves that part, meet nothing along the way and do not tick), 'body' (chronons that keep
    meeting), else 'apart' (chronons that part and tick: not one thing)."""
    if keeps_meeting(roots, start):
        return 'body'
    return 'light' if is_light(roots, start=start) else 'apart'


def rest_energy(roots: Sequence[int], h: Fraction = Fraction(1)) -> Fraction:
    """m c^2 = h nu read on the rule: the body's meeting frequency times h (one h for all)."""
    return h * meeting_frequency(roots)


# ================================================================================================ reading (a): the lights


@dataclass(frozen=True)
class Light:
    """A light's half: polarisation `pol` (a direction in the Cartan, simple-root coordinates) riding on the move
    mover * u2, kept in the frame of tick 0 (its root at tick t is w^t (mover u2) = (-1)^t mover u2)."""
    pol: tuple[int, ...]
    mover: int


def sign(a0: int) -> int:
    """The raster's sign of a root (index, frame of tick 0): sgn Q, the positive system on the neutral roots (signs)."""
    return int(E._SIGN[a0])


def _index(v: Sequence[int]) -> int | None:
    i = e8.INDEX.get(tuple(int(x) for x in v))
    return None if i is None else int(i)


def meet(s1: Any, s2: Any, t: int = 0, sign: Callable[[int], int] = sign) -> tuple[Any, Any]:
    """Two halves meeting at tick t. Two opposite roots (a, -a) become two lights, L(a, e) and L(-a, -e) with e the sign
    of a in the frame of tick 0; the two lights the meeting makes (opposite polarisations on a root, opposite moves,
    the first's move its root's sign) become the roots again; anything else passes."""
    if isinstance(s1, M.State) and isinstance(s2, M.State) and s1.kind == s2.kind == 'root':
        if all(x == -y for x, y in zip(s1.v, s2.v)):
            a = _index(s1.v)
            assert a is not None
            e = sign(int(E.at_tick_zero(a, t)))
            return Light(s1.v, e), Light(s2.v, -e)
        return s1, s2
    if isinstance(s1, Light) and isinstance(s2, Light):
        a = _index(s1.pol)
        if (a is not None and all(x == -y for x, y in zip(s1.pol, s2.pol)) and s1.mover == -s2.mover
                and s1.mover == sign(int(E.at_tick_zero(a, t)))):
            return M.State('root', s1.pol), M.State('root', s2.pol)
    return s1, s2


def act(g: NDArray[Any], s: Any) -> Any:
    """An element of W(E8) on a state: on a root (meetings.act), on a light's polarisation; the move is in the frame of
    tick 0, so it is kept by the tick (w u2 = -u2 is the turn of the frame) and by c0 (c0 u2 = u2)."""
    if isinstance(s, Light):
        return Light(tuple(int(x) for x in np.asarray(g, dtype=np.int64) @ np.array(s.pol, dtype=np.int64)), s.mover)
    return M.act(g, s)


def conjugate(s: Any) -> Any:
    """C = -1: a root to its opposite; a light's polarisation and move both negated."""
    if isinstance(s, Light):
        return Light(tuple(-x for x in s.pol), -s.mover)
    return M.conjugate_state(s)


def weight(s: Any) -> tuple[int, ...]:
    """The weight: a root's own, nought for a light (its move is how it hops, not what it is)."""
    return (0,) * RANK if isinstance(s, Light) else M.weight(s)


def weight_sum(*ss: Any) -> tuple[int, ...]:
    return tuple(int(x) for x in np.sum([weight(s) for s in ss], axis=0))


def charge(s: Any) -> Any:
    return M.form(weight(s), M.charge_vector())


def shown_root(L: Light, t: int) -> int:
    """The root the light's half shows at tick t: w^t (mover u2)."""
    return int(E.TICK_POW[t % DAY][E.U2POS if L.mover > 0 else E.U2NEG])


def light_sigma(L: Light, t: int) -> int:
    return int(E.SIGMA[shown_root(L, t)])


def light_move(L: Light, t: int, ticks: int) -> NDArray[np.int64]:
    """The light's move on the four links over `ticks` ticks from tick t: the hops of its shown root."""
    return places([shown_root(L, t)], ticks, t)[-1, 0]


def transverse(L: Light) -> bool:
    """The polarisation orthogonal to the move: <pol, u2> = 0."""
    return M.form(L.pol, tuple(int(v) for v in E.U2)) == 0


def _lights_all(mover: int) -> list[Light]:
    out = []
    for a in range(ROOT_COUNT):
        for L in meet(M.root_state(a), M.root_state(int(E.NEG[a]))):
            if isinstance(L, Light) and L.mover == mover:
                out.append(L)
    return out


def polarisation_rank(mover: int) -> int:
    """The dimension the polarisations of the lights with one move span."""
    return int(np.linalg.matrix_rank(np.array([L.pol for L in _lights_all(mover)], dtype=np.float64)))


def transverse_polarisation_rank(mover: int) -> int:
    pols = [L.pol for L in _lights_all(mover) if transverse(L)]
    return int(np.linalg.matrix_rank(np.array(pols, dtype=np.float64)))


def amplitude_rank() -> int:
    """The meeting read linearly on amplitudes: E_a (x) E_-a -> (a (x) e u2) (x) (-a (x) -e u2), over the 240 ordered
    opposite pairs (the light's state the tensor of its polarisation and its move)."""
    u2 = E.U2.astype(np.float64)
    rows = []
    for a in range(ROOT_COUNT):
        L1, L2 = meet(M.root_state(a), M.root_state(int(E.NEG[a])))
        v1 = np.kron(np.array(L1.pol, dtype=np.float64), L1.mover * u2)
        v2 = np.kron(np.array(L2.pol, dtype=np.float64), L2.mover * u2)
        rows.append(np.kron(v1, v2))
    return int(np.linalg.matrix_rank(np.array(rows)))


# ================================================================================================ reading (d): the energy


def light_energy(L: Light) -> Fraction:
    """A light's energy in the forced form: its polarisation's, which is its move's (both are roots, <v, v> = 2)."""
    e = energy(L.pol)
    assert e == energy(E.U2) or _index(L.pol) is None
    return e


def _nullspace(rows: list[list[Fraction]], n: int) -> list[list[Fraction]]:
    """An exact basis of the null space (Gauss-Jordan on Fractions)."""
    A = [list(r) for r in rows]
    piv: list[int] = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, len(A)) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        A[r] = [x / A[r][c] for x in A[r]]
        for i in range(len(A)):
            if i != r and A[i][c] != 0:
                A[i] = [x - A[i][c] * y for x, y in zip(A[i], A[r])]
        piv.append(c)
        r += 1
    out = []
    for f in (c for c in range(n) if c not in piv):
        v = [Fraction(0)] * n
        v[f] = Fraction(1)
        for i, c in enumerate(piv):
            v[c] = -A[i][f]
        out.append(v)
    return out


def balancing_weights() -> tuple[dict[int, Fraction], ...]:
    """The clock weights k_d with sum_d k_d |P_d a|^2 = sum_d k_d |P_d u2|^2 for every root a (the light u2 carries the
    energy of any root), as a basis scaled to k_1 = 1."""
    pu = M.clock_parts(E.U2POS)
    rows = [[Fraction(M.clock_parts(a)[d] - pu[d]) for d in M.CLOCKS] for a in range(ROOT_COUNT)]
    out = []
    for v in _nullspace(rows, len(M.CLOCKS)):
        k = next(x for x in v if x != 0)
        out.append({d: x / k for d, x in zip(M.CLOCKS, v)})
    return tuple(out)


def light_energies_kev() -> set[float]:
    """The energies of the lights the found meeting makes, from every opposite pair at every phase of the day, in the
    forced form read in keV with one electron root as m_e c^2 (PDG S003, physics.data): what the found light gives the
    measured tables (run 2731)."""
    from physics.data import pdg
    m_e_kev = pdg.mass("S003").value * 1000
    unit = energy(E.R[M.electron_roots()[0]])
    out = set()
    for a in range(ROOT_COUNT):
        for t in range(DAY):
            for L in meet(M.root_state(a), M.root_state(int(E.NEG[a])), t):
                out.add(float(light_energy(L) / unit) * m_e_kev)
    return out


# ================================================================================================ reading (b): frequency


def light_frequency(L: Light) -> Fraction:
    """The light's frequency: the turn of its move a tick (u2 alone: 1/2)."""
    return mean_frequency(E.U2)


# ================================================================================================ the ledger of light


@dataclass(frozen=True)
class Entry:
    """One thing put in, borrowed or hidden that touches light: where it lives ('config', 'raster', 'chronons', 'modem',
    'light', 'labels'), what it does, which modules and tests read it, which light target it serves."""
    name: str
    where: str
    kind: str
    value: str
    does: str
    read_by: tuple[str, ...]
    serves: str


LEDGER: tuple[Entry, ...] = (
    Entry('chronons_meeting', 'config', 'put in', "'annihilate'",
          "the chronons' meeting: exact opposites leave together ('annihilate'), or fuse, reflect, recoil (opposites radiate "
          "as two lights)", ('modem.screen.chronons', 'observer.universe'), "pair annihilation and light reflected (Dirac; Compton)"),
    Entry('link_order', 'config', 'put in', "'forward then mirror'",
          "which of the four null links a tick's bit is laid on (0 1 2 3 1 0 3 2)", ('modem.screen.places', 'modem.modem'),
          "light's straight null path; nothing faster than light"),
    Entry('modem_placement', 'config', 'put in', "'theta'", "where the modem places a body it sends",
          ('modem.modem',), "where a light starts"),
    Entry('alpha_em', 'config', 'put in', '1/137.036 (CODATA)', "the fine-structure constant: light's coupling to charge",
          ('observer.light.coupling', 'observer.atoms.hydrogen', 'observer.atoms.transitions', 'observer.scoreboard'), "the strength of light's coupling"),
    Entry('alpha_reading', 'config', 'interpretation', "'modem at M_Z'", "the holon's 1/128 at the hinge read as alpha at M_Z",
          ('modem.translation.screening',), "light's coupling running to 1/137"),
    Entry('fk_alpha', 'config', 'put in', '1/4', "the walkers' coupling strength (Feynman-Kac)", ('observer.atoms.walkers',),
          "Coulomb's law from exchanged light"),
    Entry('law_electric_charges', 'config', 'found', 'V = alpha q1 q2 G', "like repel, unlike attract, from the rank-1 "
          "exchange on the links (observer.light.exchange)", ('observer.light.exchange',), "Coulomb's sign"),
    Entry('photon_screen', 'config', 'interpretation', "single null link", "the photon read as one null link of E12",
          ('observer.matter.thermo.information',), "the photon's phases"),
    Entry('one_i', 'config', 'put in', 'True', "one i for all walkers (CRY-857)", ('observer.quantum.singlet',),
          "the frequency reading (b): the turn of the one shared i"),
    Entry('lamb_form_factor_slope', 'config', 'put in', '11/24', "the electron meeting its own light (Bethe's bracket)",
          ('observer.atoms.lamb',), "the Lamb shift"),
    Entry('law_baryon_to_photon', 'config', 'borrowed', 'eta_B formula', "photons per baryon from Planck's Omega_b h^2",
          ('observer.cosmos',), "the photon density of the black body"),
    Entry('raster meet', 'raster', 'put in', "False | True | 'light' | 'fuse' | 'pass'",
          "the raster's meeting of two chronons alone on a pixel: turning (True), annihilation in one event with a hidden "
          "root ('light'), two become one ('fuse'), passing the bit ('pass'); set by the caller", ('modem.screen.raster',),
          "annihilation, light absorbed, binding"),
    Entry('raster hidden root', 'raster', 'hidden choice', '-sign(a) u2 (modem.stack.signs)',
          "under 'light' a matter chronon starts with the light -sgn u2 hidden, shown when a = -b and hidden a = -hidden b "
          "meet on a tick light hops on", ('modem.screen.raster', 'modem.stack.signs'), "e e+ -> two lights (one pair of 120)"),
    Entry('chronons radiate', 'chronons', 'put in', "meeting 'reflect' or 'recoil'",
          "two opposites radiate: both go on unchanged as two lights, headings e_j and P e_j from the modem",
          ('modem.screen.chronons', 'modem.screen.places'), "e e+ -> 2 gamma back to back"),
    Entry('modem merge', 'modem', 'put in', 'places at one point merge',
          "two places landing on one point merge and hand the chronons a MeetFrame", ('modem.screen.places',), "every meeting"),
    Entry('light package', 'light', 'borrowed', 'fock, coupling, kernel, exchange, views',
          "light as a pair of a root with its opposite meeting through [E_a, E_-a] = H_a (light/__init__); Fock's "
          "hydrogen, the walk's kernel, the exchange on the links, alpha guides", ('observer.light.fock', 'observer.light.kernel',
          'observer.light.exchange', 'observer.light.coupling', 'observer.light.views'), "Coulomb, hydrogen, alpha"),
)


# The ledger's entries the found rules make unneeded (run 2731), each with why; they are gone from LEDGER and config.


RETIRED: dict[str, str] = {
    "KIND 'light'": "the raster carries no names (KIND is gone); the observer names roots through physics.observer.dictionary "
                    "(root_name, root_label; rule 22b): +-u2 are the W pair; light is the reading of two W in opposite "
                    "phase (tests/machine/test_found_meetings.py)",
    'light speed': "light's speed is not read off +-u2 by name: the one rule finds that only +-u2 travel without "
                   "ticking (null_movers), and the found meeting's lights move null on the raster "
                   "(test_target_dirac_on_the_raster_two_lights_back_to_back_at_511_kev)",
}
