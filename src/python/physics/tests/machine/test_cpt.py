"""CPT on the raster (run 2718): the targets first, then what the raster does.

The targets (established, rule 22):
    Lueders 1954, Pauli 1955, Jost 1957: every local, Lorentz-invariant theory is invariant under CPT, the product of
    charge conjugation (every charge negated), parity and time reversal; Jost: CPT is the strong reflection x -> -x
    taken with C. Stueckelberg 1941, Feynman 1949: an antiparticle is the particle running backwards in time.

On the raster (modem.screen.raster) a chronon is (x, alpha) at tick t, x its place on the four links, and one tick is
    (x, alpha, t)  ->  (x + g(alpha) e_(t mod 4),  w alpha,  t + 1),        g(alpha) = <w alpha, theta>.
Stated on the raster, the brief's target: stepping back n ticks is charge conjugation C (every root to its opposite,
hidden ones too) and parity P (places through the centre, the links' directions with them), n ticks forward, then
C and P undone:
    unstep^n  =  (CP)^-1 step^n (CP).
What the raster does instead (computed by hand, then by the tests below): C and P each negate every hop, so CP commutes
with the step (an exact symmetry, not a reversal). A reversal Theta must carry w to w^-1 and the links' order
t mod 4 to its reverse:
    Theta: (x, alpha, t) -> (M x, c alpha, -t),     c w c = w^-1,   w c theta = -eps theta,   (M x)_(3-j) = eps x_j,
and of the sixty inverters of the tick (section reversing-the-turn) only c = +-c0 meet the hop's condition. The
reversal holds for the free
hop, for the turning meeting and for annihilation to light (with the meeting at the boundary of the tick); it fails for
passing the bit and for fusion. Neither of the two reverses every charge on all 240 roots: c0 conjugates every name and
keeps T3; -c0 keeps every name and negates T3 alone (the weak partner).

Run:  PYTHONPATH=src/python python src/python/physics/tests/machine/test_cpt.py
"""
from __future__ import annotations

import sys
from fractions import Fraction as F
from typing import Any, Callable

import numpy as np

from physics.observer import dictionary
from physics.math import alphabet, e8, kind as P
from physics.data import pdg
from physics.modem.screen import raster as E
from physics.machine import tick
from physics.modem import projection
from physics.modem.demodulation import two_pairs as TP
from physics.observer.nuclei import seesaws as S
from physics.observer.quantum import walk as W
from physics.tests.targets import expected_failure, run_module
from physics.modem.screen import raster_meetings as MP

N = 24                                                     # ticks forward, then back


def _seen(p: MP.Raster) -> tuple[Any, ...]:
    """What the raster shows: every chronon's pixel and root, its hidden root and whether it is on."""
    return (p.pixels().tolist(), p.root.tolist(), None if p.hid is None else p.hid.tolist(),
            None if p.on is None else p.on.tolist())


def _electron_and_positron() -> MP.Raster:
    """one electron and one positron on one pixel, meet = 'light' (annihilation in one event)"""
    p = MP.Raster(32, 'ii')
    p.meet = 'light'
    e = E.roots_of('e', (0,))[0]
    p.add([(16, 16), (16, 16)], [e, int(E.NEG[e])])
    return p


def _gas(meet: bool | str, n: int = 400, seed: int = 5) -> Callable[[], MP.Raster]:
    def make() -> MP.Raster:
        p = MP.Raster(32, 'ii')
        p.meet = meet
        p.add_gas(n, seed=seed)
        return p
    return make


def _hydrogen() -> MP.Raster:
    """the proton root and the electron root of two slots sharing one index, on one pixel, meet = 'fuse': the first
    such placement that fuses at the first tick (test_raster: 12 of 60 do)"""
    sl = S.all_slots()
    for k in sl:
        for l in sl:
            if len(k & l) != 1:
                continue
            p = MP.Raster(64, 'ii')
            p.meet = 'fuse'
            p.add([(32, 32), (32, 32)], [e8.INDEX[tuple(S.proton(k))], e8.INDEX[tuple(S.electron(l))]])
            q = MP.Raster(64, 'ii')
            q.meet = 'fuse'
            q.add(p.origin, p.root)
            q.step()
            if q.on is not None and not bool(q.on.all()):
                return p
    raise AssertionError('no hydrogen fuses at the first tick')


BRIEF_RASTERS: dict[str, Callable[[], MP.Raster]] = {
    'an electron and a positron': _electron_and_positron,
    'a fusing gas': _gas('fuse', 1500, 3),
    'hydrogen at its first tick': _hydrogen,
}
REVERSED_RASTERS: dict[str, Callable[[], MP.Raster]] = {
    'an electron and a positron': _electron_and_positron,
    'a free gas': _gas(False),
    'a turning gas': _gas(True),
    'a gas annihilating to light': _gas('light', 3000),
}
ALL_RASTERS: dict[str, Callable[[], MP.Raster]] = {**BRIEF_RASTERS, **REVERSED_RASTERS, 'a gas passing the bit': _gas('pass')}


def _forward(make: Callable[[], MP.Raster], n: int = N) -> MP.Raster:
    p = make()
    p.step(n)
    return p


def _back(p: MP.Raster, n: int = N) -> MP.Raster:
    q = E.copy_raster(p)
    q.unstep(n)
    return q


def _cp(p: MP.Raster) -> MP.Raster:
    return MP.conjugate(E.invert(p))


def _runs_back_under(theta: Callable[[MP.Raster], MP.Raster], p: MP.Raster, n: int = N) -> bool:
    """theta(unstep^n S) == step^n theta(S): theta carries the run back into a run forward"""
    q = theta(p)
    q.step(n)
    return _seen(theta(_back(p, n))) == _seen(q)


# ------------------------------------------------------------------------------------------------ the targets

@expected_failure("C and P (through the centre) each negate every hop, g(-alpha) = -g(alpha) and x -> -x, so CP "
                  "commutes with the step (test_cp_is_a_symmetry_of_every_meeting): it is a symmetry, not a reversal. "
                  "Running back needs the tick inverted, w -> c w c = w^-1, and the links' order reversed, "
                  "j -> 3 - j (test_the_rasters_own_reversal). As on the fixed-order walk (QUA-143: CP exact, "
                  "textbook CPT broken by the order)")
def test_target_running_back_is_cp_running_forward() -> None:
    """The target (Lueders, Pauli; Feynman and Stueckelberg's reading), as the brief states it on the raster: for an
    electron and a positron, a fusing gas and hydrogen at its first tick, unstep^n S = (CP)^-1 step^n (CP) S on what
    the raster shows (roots, places, hidden roots, on and off)."""
    for name, make in BRIEF_RASTERS.items():
        p = _forward(make)
        q = _cp(p)
        q.step(N)
        assert _seen(_back(p)) == _seen(_cp(q)), name


@expected_failure("the hop fixes the reversal up to sign: c = +-c0 (test_only_two_inverters_meet_the_hop). c0 "
                  "conjugates every name and negates Y and the hand but keeps T3, so on the 114 roots of the weak "
                  "doublets Q is not negated (an electron of L runs back as an antineutrino); -c0 keeps every name "
                  "and negates T3 alone. The class of section reversing-the-turn that negates every charge, "
                  "(c b = -b, k even), does not "
                  "meet the hop")
def test_target_running_back_is_the_antiparticle_on_every_root() -> None:
    """The target (Feynman, Stueckelberg; CPT with C negating every charge): a reversal of the raster whose root map
    is particle to antiparticle on all 240 roots, Q, T3 and Y negated."""
    found = False
    for sign in (1, -1):
        p = _forward(_gas(False))
        if not _runs_back_under(lambda x: MP.reverse(x, sign), p):
            continue
        m = E.REVERSE_ROOT[sign]
        found = found or all(
            (a := P.particle(e8.ROOTS[i])).charge == -(b := P.particle(e8.ROOTS[int(m[i])])).charge
            and a.T3 == -b.T3 and a.Y == -b.Y for i in range(240))
    assert found


@expected_failure("fusion is not an involution: two become one going forward and one becomes two only going back "
                  "(raster._unfuse, from memory), so no reversal carries a wake into a step forward; passing the bit "
                  "reads the bit just hopped, <alpha, theta>, and turns in theta, which the reversal carries to the "
                  "bit about to hop and to w^-1 theta")
def test_target_every_meeting_runs_back() -> None:
    """The target (Lueders, Pauli: CPT holds for every local interaction): the raster's reversal carries the run back
    into a run forward for every meeting rule: the fusing gas, hydrogen at its first tick and a gas passing the bit,
    as it does for the free hop, the turning meeting and annihilation to light."""
    for name in ('a fusing gas', 'hydrogen at its first tick', 'a gas passing the bit'):
        p = _forward(ALL_RASTERS[name])
        for sign in (1, -1):
            assert _runs_back_under(lambda x: MP.reverse(x, sign), p), (name, sign)


# ------------------------------------------------------------------------------------------------ what the raster does

def test_the_rasters_own_reversal() -> None:
    """Theta (raster.reverse): roots by +-c0, links (M x)_(3-j) = eps x_j, t -> -t, the meeting at the boundary of the
    tick. For both signs, on an electron and a positron, a free gas, a turning gas and a gas annihilating to light:
    Theta(unstep^n S) = step^n Theta(S), and Theta is an involution."""
    for name, make in REVERSED_RASTERS.items():
        p = _forward(make)
        for sign in (1, -1):
            assert _runs_back_under(lambda x: MP.reverse(x, sign), p), (name, sign)
            assert _seen(MP.reverse(MP.reverse(p, sign), sign)) == _seen(p), (name, sign)


def test_the_electron_runs_back_as_the_positron() -> None:
    """On the electron (ring place 0) and its opposite the reversal's root map is C itself, c0 e = -e: an electron
    and a positron run back are the positron and the electron run forward, with the links' order reversed (j -> 3-j:
    space turned by a half turn about one axis, lattice time kept) in place of parity. Something happens: they meet."""
    e = E.roots_of('e', (0,))[0]
    m = E.REVERSE_ROOT[1]
    assert int(m[e]) == int(E.NEG[e]) and int(m[E.NEG[e]]) == e
    p = _electron_and_positron()
    met = 0
    for _ in range(N):
        p.step()
        met += p.met[0]
    assert met == 1 and _runs_back_under(lambda x: MP.reverse(x, 1), p)


def test_only_two_inverters_meet_the_hop() -> None:
    """The sixty inverters c (c w c = w^-1; section reversing-the-turn) are +-c0 w^k, all distinct involutions in W(E8);
    the hop maps
    exactly only if w c theta = +-theta, and exactly two of the sixty meet it: c0 (w c0 theta = -theta, det +1)
    and -c0."""
    w = tick.tick_matrix()
    th = np.array(e8.THETA, dtype=np.int64)
    inv = E.inverters()
    eye = np.eye(8, dtype=np.int64)
    assert len({m.tobytes() for m in inv}) == 60
    assert all((m @ m == eye).all() and (m @ w @ m @ w == eye).all() for m in inv)
    assert all(sorted(e8.INDEX[e8.act(m, r)] for r in e8.ROOTS) == list(range(240)) for m in inv)
    meet = [m for m in inv if (w @ m @ th == th).all() or (w @ m @ th == -th).all()]
    c0 = E.INVERTER
    assert len(meet) == 2 and {m.tobytes() for m in meet} == {c0.tobytes(), (-c0).tobytes()}
    assert (w @ c0 @ th == -th).all() and round(float(np.linalg.det(c0.astype(float)))) == 1


# ------------------------------------------------------------------------------------------------ guards

def test_c_and_p_are_involutions_and_keep_the_counts() -> None:
    """C, P and the reversal are involutions on what the raster shows, and keep the count and the hidden count."""
    for name, make in ALL_RASTERS.items():
        p = _forward(make)
        hidden = 0 if p.on is None else int((~p.on).sum())
        for f in (MP.conjugate, E.invert, lambda x: MP.reverse(x, 1), lambda x: MP.reverse(x, -1)):
            q = f(p)
            assert len(q.root) == len(p.root) and (0 if q.on is None else int((~q.on).sum())) == hidden, name
            if f in (MP.conjugate, E.invert):
                assert _seen(f(q)) == _seen(p), name


def _root_sum(p: MP.Raster) -> np.ndarray:
    on = np.ones(len(p.root), dtype=bool) if p.on is None else p.on
    return E.R[E.at_tick_zero_arr(p.root[on], p.t)].sum(0)


def test_what_c_p_and_the_reversal_do_to_the_sums() -> None:
    """C negates the visible root sum (charge, day sum, drift with it) and keeps the links; P keeps the roots and
    negates the links' sum (lattice time and space); the reversal carries the root sum (read at tick 0) by c,
    and the links' sum by M."""
    for name, make in ALL_RASTERS.items():
        p = _forward(make)
        r, links = _root_sum(p), p.c.sum(0)
        assert (_root_sum(MP.conjugate(p)) == -r).all() and (MP.conjugate(p).c.sum(0) == links).all(), name
        assert (_root_sum(E.invert(p)) == r).all() and (E.invert(p).c.sum(0) == -links).all(), name
        if p.meet in (False, 'fuse'):                                  # no meeting at the boundary to account for
            for sign in (1, -1):
                q = MP.reverse(p, sign)
                assert (_root_sum(q) == (sign * E.INVERTER) @ r).all(), name
                assert (q.c.sum(0) == sign * links[::-1]).all(), name


def test_cp_is_a_symmetry_of_every_meeting() -> None:
    """CP (every root to its opposite, every place through the centre, the four links inverted) commutes with the
    step for every meeting rule: the antiparticle with its displacement (T; x) inverted runs as the particle does,
    its lattice time T running backwards while the ticks run forwards. C alone and P alone do not."""
    for name, make in ALL_RASTERS.items():
        p = _forward(make, 7)
        q = E.copy_raster(p)
        q.step(N)
        x = _cp(p)
        x.step(N)
        assert _seen(_cp(q)) == _seen(x), name
    p = _forward(_gas(False), 7)
    q = E.copy_raster(p)
    q.step(N)
    for f in (MP.conjugate, E.invert):
        x = f(p)
        x.step(N)
        assert _seen(f(q)) != _seen(x)


def test_the_labels_of_the_two_reversals() -> None:
    """-c0 keeps every name, Y and the hand and negates T3 on all 240 roots (section reversing-the-turn's class that
    negates T3 alone);
    c0 = C (-c0) conjugates every name, negates Y and the hand and keeps T3 (the class that keeps T3)."""
    for i, r in enumerate(e8.ROOTS):
        a = P.particle(r)
        b = P.particle(e8.ROOTS[int(E.REVERSE_ROOT[-1][i])])
        c = P.particle(e8.ROOTS[int(E.REVERSE_ROOT[1][i])])
        assert dictionary.name(b) == dictionary.name(a) and b.Y == a.Y and b.hand == a.hand and b.T3 == -a.T3
        assert dictionary.name(c) == dictionary.CONJUGATE.get(dictionary.name(a), dictionary.name(a)) and c.Y == -a.Y and c.hand == -a.hand and c.T3 == a.T3


# ------------------------------------------------------------------------------------------------ the half turn (Jost)
# Jost 1957 (Streater and Wightman, PCT, Spin and Statistics, and All That, ch. 4): in imaginary time the total
# inversion x -> -x of four dimensions has determinant +1 and is a rotation by pi in two planes; real boosts cannot
# reach it (it reverses the direction of time), the complex boost at rapidity i pi does. The modem's projection
# (modem.projection: u = sin theta = tanh phi, cos theta cosh phi = 1) covers theta in (-pi/2, pi/2); the half turn
# theta -> theta + pi leaves the chart: u -> -u and phi -> i pi - phi.

def _boost(phi: complex) -> np.ndarray:
    return np.array([[np.cosh(phi), np.sinh(phi)], [np.sinh(phi), np.cosh(phi)]], dtype=complex)


def _turn(a: int, b: int, angle: float) -> np.ndarray:
    m = np.eye(4)
    m[a, a] = m[b, b] = np.cos(angle)
    m[a, b], m[b, a] = -np.sin(angle), np.sin(angle)
    return m


def test_the_total_inversion_is_a_half_turn_in_two_planes() -> None:
    """Established (Jost): -1 on four dimensions has determinant +1 and is the half turn in the planes (tau, x) and
    (y, z); its time entry is -1, so no real boost or rotation reaches it; the boost at rapidity i pi is -1 on (t, x)."""
    minus = -np.eye(4)
    assert round(float(np.linalg.det(minus))) == 1
    assert np.allclose(_turn(0, 1, alphabet.half_turn()) @ _turn(2, 3, alphabet.half_turn()), minus)
    assert minus[0, 0] < 0
    assert np.allclose(_boost(1j * alphabet.half_turn()), -np.eye(2))


def test_the_half_turn_leaves_the_projection_as_i_pi() -> None:
    """The projection at theta + pi: sin gives -u; cos theta cosh phi = 1 needs phi' = i pi - phi (tanh phi' = -u,
    cosh phi' = -cosh phi); the half turn is its own conjugate, e^(-i pi) = e^(i pi), so conjugating the shared i
    (CRY-857) changes nothing the projection reads."""
    for u in (F(1, 3), F(-2, 5), F(7, 15)):
        th, ph = projection.theta_of_u(float(u)), projection.phi_of_u(float(u))
        ph2 = 1j * alphabet.half_turn() - ph
        assert abs(np.sin(th + alphabet.half_turn()) + float(u)) < 1e-12 and abs(np.tanh(ph2) + float(u)) < 1e-12
        assert abs(np.cos(th + alphabet.half_turn()) * np.cosh(ph2) - 1) < 1e-12
    assert abs(np.exp(-1j * alphabet.half_turn()) - np.exp(1j * alphabet.half_turn())) < 1e-15


@expected_failure("the projection of the half turn is the reversal's reading on the sides pair only: the reversal "
                  "carries the day's bits to g_t(c a) = -eps g_(1-t)(a), so odd and even ticks change places and "
                  "u_s -> -u_s on all 240 roots (test_the_reversal_reads_as_the_half_turn_on_the_sides), but which "
                  "ticks carry a bit is kept, so the ticks pair keeps u (= -u only on the 52 roots with u = 0)")
def test_target_cpt_is_the_projection_of_the_half_turn() -> None:
    """The target (Jost's form in the model's terms): CPT on the measured side is the projection of the half turn on
    the machine side. For every root a and both of the raster's reversals c = +-c0 (CPT up to the exact symmetry CP,
    which keeps both readings), the projection's reading of c a is the reading at theta(a) + pi, u -> sin(theta + pi)
    = -u, on both of a root's pairs (modem.demodulation.two_pairs: the ticks (E, Q) and the sides (E_o, E_e))."""
    for sign in (1, -1):
        m = sign * E.INVERTER
        for r in e8.ROOTS:
            ca = e8.act(m, r)
            assert TP.side_u(ca) == -TP.side_u(r) and TP.tick_u(ca) == -TP.tick_u(r)


def test_the_reversal_reads_as_the_half_turn_on_the_sides() -> None:
    """On the sides pair the half turn is the reversal's reading: u_s(c a) = -u_s(a) = sin(theta_s(a) + pi) on all
    240 roots, for c = +-c0; C keeps u_s (u_s goes with Y T3, run 2452), so CPT = CP Theta reads the same."""
    for sign in (1, -1):
        m = sign * E.INVERTER
        for r in e8.ROOTS:
            us = TP.side_u(r)
            assert TP.side_u(e8.act(m, r)) == -us
            assert abs(np.sin(projection.theta_of_u(float(us)) + alphabet.half_turn()) - float(TP.side_u(e8.act(m, r)))) < 1e-12
            assert TP.side_u(e8.neg(r)) == us


# ------------------------------------------------------------------------------------------------ BOT-368: one arrow
# Established, read from physics.data.pdg (the PDG's summary tables): CPT exact (|m(K0) - m(K0bar)|/m, (m(e+) -
# m(e-))/m, the pbar/p charge-to-mass ratio); P maximal (the muon's xi P_mu, V - A gives 1; Wu 1957 and Goldhaber
# 1958 first showed it); T broken as much as CP (the kaon's A_T against 4 Re(epsilon), CPLEAR; BaBar 2012 in B
# mesons). The hunch (BOT-368): one arrow gives the hand and the matter sign.

def test_target_a_particle_and_its_antiparticle_run_alike() -> None:
    """The target (CPT: equal masses of particle and antiparticle, to the PDG's bounds): on the raster a lone -a runs
    the path of a lone a inverted, at every tick, on all 240 roots, so whatever the screen reads from the run (a
    mass included) is the same: the relative difference is 0, below |m(K0) - m(K0bar)|/m, (m(e+) - m(e-))/m and
    within the pbar/p charge-to-mass ratio's error."""
    worst = 0.0
    for i in range(240):
        a, b = MP.Raster(64, 'ii'), MP.Raster(64, 'ii')
        a.add([(0, 0)], [i])
        b.add([(0, 0)], [int(E.NEG[i])])
        for _ in range(60):
            a.step()
            b.step()
            assert (b.c == -a.c).all()
        ta, tb = abs(int(a.c.sum())), abs(int(b.c.sum()))         # the lattice time each has run
        worst = max(worst, abs(ta - tb) / max(ta, 1))
    for pid in ('S011DMM', 'S003DM'):
        assert pdg.value(pid).is_limit and worst <= pdg.value(pid).value
    cm = pdg.value('S016CMR')
    assert cm.error_negative is not None and abs(1 + worst - cm.value) <= 2 * cm.error_negative


def test_target_parity_is_broken_maximally() -> None:
    """The target (Wu 1957, Goldhaber 1958; the PDG's xi P_mu, pdg.value('S004XI'); V - A gives 1): the weak force
    acts on one hand only. In the labels the left-handed L and Q carry weak isospin on every root, the right-handed
    e, u and d on none, so xi = 1, within two standard errors (2 sigma) of the PDG's value (1.25 sigma from 1)."""
    left = [P.particle(r) for r in e8.ROOTS if dictionary.name(P.particle(r)) in ('L', 'Q')]
    right = [P.particle(r) for r in e8.ROOTS if dictionary.name(P.particle(r)) in ('e', 'u', 'd')]
    assert all(p.T3 != 0 and p.hand == 1 for p in left) and all(p.T3 == 0 and p.hand == -1 for p in right)
    xi = F(len(left) - sum(1 for p in right if p.T3 != 0), len(left))
    m = pdg.value('S004XI')
    assert m.error_negative is not None and m.error_positive is not None
    # tolerance: 2 sigma (PDG S004XI is 1.0009 -0.0007, 1.25 sigma from V-A's 1)
    assert m.value - 2 * m.error_negative <= float(xi) <= m.value + 2 * m.error_positive


@expected_failure("CP is exact for every meeting rule (test_cp_is_a_symmetry_of_every_meeting) while the reversal "
                  "fails for fusion and for passing the bit (test_target_every_meeting_runs_back): on those the raster "
                  "breaks T and keeps CP, so it breaks CPT, where nature breaks T exactly as much as CP")
def test_target_t_is_broken_as_much_as_cp() -> None:
    """The target (CPLEAR's A_T = 4 Re(epsilon) in K0 - K0bar mixing, the PDG's 'S011AT' against 4 x 'S011REP';
    BaBar 2012): T is broken exactly where CP is. On the raster, for every meeting rule: CP is a symmetry exactly when
    the reversal is."""
    at, eps = pdg.value('S011AT'), pdg.value('S011REP')
    assert at.error_positive is not None and abs(at.value - 4 * eps.value) <= at.error_positive   # the target holds
    for name, make in ALL_RASTERS.items():
        p = _forward(make, 7)
        q = E.copy_raster(p)
        q.step(N)
        x = _cp(p)
        x.step(N)
        cp = _seen(_cp(q)) == _seen(x)
        t = _runs_back_under(lambda y: MP.reverse(y, 1), _forward(make))
        assert cp == t, name


def _reversed_order(q: Any) -> np.ndarray:
    return W._exp_sigma(0, float(q[0])) @ W._exp_sigma(1, float(q[1])) @ W._exp_sigma(2, float(q[2]))


def test_on_the_walk_the_arrow_is_the_hand() -> None:
    """BOT-368 on the Weyl step (observer.quantum.walk.weyl_step, turns in the fixed order x, y, z): the step with its turns
    in the reverse order is the step undone at the opposite momentum, W_rev(q) = W(-q)^-1 (QUA-138's form), so its
    law is the mirror's, cos E_rev(q) = cos E(-q) = ccc + sss: reversing the arrow is parity, and equally time
    reversal (sigma_y K at -q gives W(-q) = W_rev(q)^-1); their product PT, sigma_y K at the same q, keeps the step,
    sigma_y W(q)* sigma_y = W(q). The arrow is not C times P: the step has no C of its own (one hand only)."""
    sy = W.pauli()[1]
    rng = np.random.default_rng(7)
    for q in rng.uniform(-3, 3, (12, 3)):
        w, wm, wr = W.weyl_step(q), W.weyl_step(-q), _reversed_order(q)
        assert np.abs(wr - np.linalg.inv(wm)).max() < 1e-12
        assert abs(np.trace(wr).real / 2 - W.weyl_cos_E(-q)) < 1e-12
        assert np.abs(sy @ w.conj() @ sy - w).max() < 1e-12
        assert np.abs(sy @ wm.conj() @ sy - np.linalg.inv(wr)).max() < 1e-12


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
