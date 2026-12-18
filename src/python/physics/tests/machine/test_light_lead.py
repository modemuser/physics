"""The light lead: what makes photons (run 2728).

The owner, 16 Dec: "We should remove the put-ins for the screen and see what happens. Will it just break? Do we need to
put in one thing? ... take this light lead very seriously ... So what needs to happen to turn the red things green?"
And (rule 22b): "Polarization riding on the W ... I call it a reading. And readings go into our code and are tested
against the real chronons, against textbooks. The same energy as frequency. E = h nu is a law that we're given. It needs
to go into the tests."

Run 2725 (tests/modem/screen/test_photon.py) found the meeting K (a, -a) -> (Z(H_a), Z(-H_a)): neutral, an involution, CPT
whole from W(E8) alone; but its lights hop as the electron would (time only), not at light's speed. Here two readings
are code (modem.screen.photon) and tested against the textbook laws:

    (a) light = a Cartan polarisation riding on the W's move:  (a, -a) -> (L(a, +e), L(-a, -e)),  e = sign(a) (the
        raster's own sign, modem.stack.signs), L(H, e) = polarisation H, moving as e u2 in the tick's frame;
    (b) a light's energy is its frequency: the turn the one shared i makes a tick on the light's state (E = h nu);
    (c) light as two halves far apart (BOT-092, adopted): wavelength the separation of the halves, energy its inverse;
    (d) the energy form the mathematics forces: the W(E8)-invariant form on the Cartan (the Killing form).

The targets (established; rule 22), each with its source:
    1. Planck 1900 and Einstein 1905: E = h nu for every light, with one h.
    2. Planck 1900: lights of every energy (the black body needs light at every frequency).
    3. The photon is massless: E = |p| c, null (proper time nought along its path), at light's speed.
    4. The photon has two polarisations, transverse to its motion (Maxwell 1865; Wigner 1939's little group).
    5. The photon is neutral and its own antiparticle up to C (C = -1).
    6. Dirac 1930: e- e+ at rest -> two lights back to back, each with m_e c^2 = 511 keV (PDG m_e, physics.data).
    7. Breit and Wheeler 1934 (seen by STAR 2021, PRL 127, 052302): two lights make the pair back.
    8. Wigner 1931: the meeting is unitary on the amplitudes.
    9. Lueders 1954, Pauli 1955: CPT whole (the meeting kept by Theta, c0 on the roots, and by C).
   10. Free light keeps its energy in flight (Einstein 1905: E = h nu, nu fixed in vacuum), for reading (c).

The knock-out (the owner's "remove the put-ins ... and see what happens"): `knocked_out(what)` removes the meeting of the
raster ('raster': Raster._meeting and _unfuse do nothing), of the chronons ('chronons': chronons_meetings.meet_two meets nothing) and of the
modem ('modem': Places.step merges no two places), or all three ('all'), by patching the classes in this process; the
package's files are not edited. `python -m physics.tests.machine.test_light_lead --knock raster physics.tests.machine.
test_raster` runs a test module with a knock-out; test_knock_sweeps.test_knock_out_table (level 2; pins in
test_knock_sweeps_pins) runs every module that builds a raster, a
chronons or the modem's places with each knock-out and compares with the same modules unpatched.

Run:  PYTHONPATH=src/python python -m physics.tests.machine.test_light_lead
"""
from __future__ import annotations

import contextlib
import importlib
import inspect
import os
import signal
import subprocess
import sys
import textwrap
import time
from fractions import Fraction as F
from typing import Any, Iterator

import numpy as np

from physics import config
from physics.math.counts import DAY, ROOT_COUNT
from physics.data import pdg
from physics.modem.screen import meetings as M
from physics.modem.screen import meeting_rule as P
from physics.modem.screen import raster as E
from physics.tests.targets import expected_failure, run_module
from physics.modem.screen import raster_meetings as MP
from physics.modem.screen import photon as P0

SLOW: list[str] = []
U2 = tuple(int(v) for v in E.R[E.U2POS])


def _pairs() -> list[int]:
    """One root of each of the 120 opposite pairs."""
    return list(M.mirrors())


def _lights(a: int, t: int = 0) -> tuple[Any, Any]:
    return P.meet(M.root_state(a), M.root_state(int(E.NEG[a])), t)


# ------------------------------------------------------------------------------------------------ the one rule: targets
def _hadron(name: str) -> list[int]:
    from physics.math import e8
    from physics.observer.particles import composites as CP
    return [int(e8.INDEX[p.root]) for p in CP.quark_roots(name)]


def test_target_light_is_massless_because_its_halves_meet_nothing() -> None:
    """The photon is massless (E = |p| c), and by BOT-092 because its two halves meet nothing along the way. By the one
    rule (modem.screen.meeting_rule.kind_of): the halves of every light the meeting makes, the W pair travelling apart, are light:
    sent from one place they never meet again (four periods), each travels without ticking (T = 0 a period) and moves;
    their meeting frequency, and so their rest energy h nu, is nought."""
    for a in range(ROOT_COUNT):
        L1, L2 = _lights(a)
        halves = [P.shown_root(L1, 0), P.shown_root(L2, 0)]
        assert P.kind_of(halves) == 'light'
        assert P.meeting_frequency(halves) == 0 == P.rest_energy(halves)


def test_target_one_rule_gives_light_and_bodies_of_more_than_one_mass() -> None:
    """BOT-092 and MAT-077 as one rule, against de Broglie 1924 (a body's rest energy is a frequency, m c^2 = h nu) and
    the massless photon: the same function gives light (nu = 0) and bodies, chronons that keep meeting, with more than
    one rest energy h nu (nu = meetings a tick, lighter when they meet more rarely)."""
    assert P.kind_of([E.U2POS, E.U2NEG]) == 'light'
    nus = {P.meeting_frequency([a, b]) for a in range(0, ROOT_COUNT, 3) for b in range(ROOT_COUNT)
           if a < b and P.kind_of([a, b]) == 'body'}
    assert len(nus) > 1 and min(nus) > 0


@expected_failure("under the free hop the proton's three quark roots (observer.particles.composites: u, u, d) part: their drifts "
                  "over a period differ, so they meet only where they were sent out; by the rule the proton is not a "
                  "body (of the package's hadrons only Delta++ and Omega- keep meeting, both at nu = 1/4)")
def test_target_de_broglie_the_proton_is_a_body_with_a_rest_frequency() -> None:
    """de Broglie 1924 (Compton's frequency): the proton at rest has the rest energy m_p c^2 = h nu_p, nu_p > 0. By the
    one rule its chronons (the package's quark roots) keep meeting, nu_p the meetings a tick."""
    assert P.kind_of(_hadron('p')) == 'body' and P.meeting_frequency(_hadron('p')) > 0


@expected_failure("of the package's hadrons only Delta++ and Omega- keep meeting under the free hop, both at nu = 1/4, "
                  "against m(Omega-)/m(Delta++) = 1.36; the proton, neutron, pions, kaons and the rest part (nu = 0)")
def test_target_de_broglie_rest_energies_of_the_hadrons_are_their_frequencies() -> None:
    """de Broglie 1924: m c^2 = h nu with one h. The package's hadrons (observer.particles.composites.RATIOS against the proton)
    keep meeting at frequencies in the ratios of their PDG masses, within composites.MATCH_TOL; heavier bodies meet more
    often (lighter when they meet more rarely)."""
    from physics.observer.particles import composites as CP
    nu_p = P.meeting_frequency(_hadron('p'))
    m_p = pdg.mass(CP.HADRONS['p'][2]).value
    for name in CP.RATIOS:
        r = float(P.meeting_frequency(_hadron(name)) / nu_p) if nu_p else 0.0
        assert abs(r - pdg.mass(CP.HADRONS[name][2]).value / m_p) <= CP.MATCH_TOL * pdg.mass(CP.HADRONS[name][2]).value / m_p
    bodies = [n for n in CP.HADRONS if P.kind_of(_hadron(n)) == 'body']
    masses = {n: pdg.mass(CP.HADRONS[n][2]).value for n in bodies}
    for x in bodies:
        for y in bodies:
            if masses[x] < masses[y]:
                assert P.meeting_frequency(_hadron(x)) < P.meeting_frequency(_hadron(y))


# ------------------------------------------------------------------------------------------------ the light targets
def test_target_planck_einstein_e_equals_h_nu_with_one_h() -> None:
    """Planck 1900, Einstein 1905: E = h nu for every light, with one h. Every light the meeting makes, from every one of
    the 120 opposite pairs at every phase of the day: its energy (the forced form, reading d) over its frequency (the
    turn of its state a tick, reading b) is one number."""
    hs = set()
    for a in range(ROOT_COUNT):
        for t in (0, 1, 7):
            for L in _lights(a, t):
                hs.add(P.light_energy(L) / P.light_frequency(L))
    assert len(hs) == 1


@expected_failure("the meeting's lights all ride on +-u2, whose state turns half a turn a tick (nu = 1/2, the period-2 "
                  "clock alone), and the forced form gives every root the energy 2: one frequency, one energy for every "
                  "light, where Planck's black body needs lights of every frequency")
def test_target_planck_lights_of_every_energy() -> None:
    """Planck 1900: light comes at every frequency (the black body's spectrum is continuous), so the lights the
    meeting makes carry more than one frequency, and more than one energy."""
    nus = {P.light_frequency(L) for a in range(ROOT_COUNT) for L in _lights(a)}
    es = {P.light_energy(L) for a in range(ROOT_COUNT) for L in _lights(a)}
    assert len(nus) > 1 and len(es) > 1


def test_target_the_photon_is_massless_null_at_light_speed() -> None:
    """The photon is massless: E = |p| c, null, at light's speed. Every light the meeting makes moves as +-u2: |sigma| = 2
    (the raster's fastest), with proper time nought along its path (T = links forward minus back = 0, null for E12's
    form) and space moved; E/|p| is one number for every light."""
    ratios = set()
    for a in range(ROOT_COUNT):
        for t in range(4):
            for L in _lights(a, t):
                assert abs(P.light_sigma(L, t)) == 2
                T, x = P0.lifted(P.light_move(L, t, 4))
                assert T == 0 and (x != 0).any()
                ratios.add(P.light_energy(L) / F(int(x @ x), 4))
    assert len(ratios) == 1


@expected_failure("the polarisation is the pair's own root H_a: transverse to the move u2 only for the 63 pairs at rest "
                  "on the raster (sigma 0); for the 56 pairs with sigma +-1 <H_a, u2> = +-1 is along the move; and the "
                  "transverse polarisations of lights with one move span 7 directions of the Cartan, not 2")
def test_target_two_polarisations_transverse_to_the_motion() -> None:
    """Maxwell 1865, Wigner 1939: a photon has two polarisations, both transverse to its motion. Every light's
    polarisation is orthogonal to its move (u2 in the Cartan), and the polarisations of the lights moving one way span
    two directions."""
    for a in range(ROOT_COUNT):
        for L in _lights(a):
            assert P.transverse(L)
    assert P.polarisation_rank(+1) == 2


def test_target_the_photon_is_neutral_and_its_own_antiparticle_up_to_c() -> None:
    """The photon is neutral and C = -1: each light the meeting makes has charge nought (its weight is the zero weight;
    the move is not its charge), and C L = -L (the polarisation and the move both negated) is the pair's other light."""
    for a in range(ROOT_COUNT):
        L1, L2 = _lights(a)
        assert P.charge(L1) == P.charge(L2) == 0
        assert P.conjugate(L1) == L2 and P.conjugate(L2) == L1


def test_target_dirac_two_lights_back_to_back_at_511_kev_each() -> None:
    """Dirac 1930 (para-positronium, the 511 keV line): an electron and a positron at rest go to two lights, back to back
    at light's speed, each with the electron's energy m_e c^2 (PDG, physics.data; S003). Every one of the five electron
    roots at every phase of the day: the two lights move opposite (the total move nought), at |sigma| = 2, and each
    carries, in the forced form, the energy of one electron; read in keV with the electron as m_e c^2, 511 keV."""
    m_e_kev = pdg.mass("S003").value * 1000
    for e in M.electron_roots():
        for t in range(DAY):
            a = int(E.TICK_POW[t][e])
            L1, L2 = _lights(a, t)
            assert isinstance(L1, P.Light) and isinstance(L2, P.Light)
            m1, m2 = P.light_move(L1, t, 4), P.light_move(L2, t, 4)
            assert (m1 == -m2).all() and m1.any()
            for L in (L1, L2):
                assert abs(P.light_sigma(L, t)) == 2
                kev = float(P.light_energy(L) / P.energy(E.R[a])) * m_e_kev
                assert abs(kev - m_e_kev) < 1e-9 and abs(kev - 511) < 0.01


def test_target_breit_wheeler_two_lights_make_the_pair_back() -> None:
    """Breit and Wheeler 1934 (STAR 2021): two lights make the pair. The two lights the meeting makes, meeting again, give
    the pair back, for every opposite pair at every phase (the meeting is its own inverse on every state)."""
    for a in range(ROOT_COUNT):
        for t in (0, 3, 15):
            s = (M.root_state(a), M.root_state(int(E.NEG[a])))
            assert P.meet(*P.meet(*s, t), t) == s


@expected_failure("read linearly on the amplitudes, E_a (x) E_-a goes to (a (x) e u2) (x) (-a (x) -e u2) = (a (x) u2) "
                  "(x) (a (x) u2): the 240 images span 36 dimensions (Sym^2 of the Cartan, u2 fixed), so 240 ordered "
                  "pairs cannot run back linearly; on lattice-vector states the meeting is a bijection")
def test_target_the_meeting_is_unitary_on_the_amplitudes() -> None:
    """Wigner 1931: a meeting is unitary, so read linearly on the amplitudes it is injective on the 240 ordered opposite
    pairs it acts on."""
    assert P.amplitude_rank() == ROOT_COUNT


@expected_failure("Theta (c0 on the roots) keeps u2, so it keeps the light's move, but the raster's sign is not kept by "
                  "c0: sign(c0 a) != sign(a) on 148 of the 240 roots, where c0 K(a, -a) and K(c0 a, -c0 a) ride on "
                  "opposite moves; and no odd sign at all is kept by c0, which negates 8 roots (e0 among them). C holds")
def test_target_cpt_whole() -> None:
    """Lueders 1954, Pauli 1955: CPT whole. The meeting commutes with C (C = -1 on polarisation and move) and is kept
    by Theta (c0 on the polarisation, c0 u2 = u2 on the move)."""
    c0 = E.INVERTER
    for a in range(ROOT_COUNT):
        n = int(E.NEG[a])
        L1, L2 = _lights(a)
        assert P.meet(P.conjugate(M.root_state(a)), P.conjugate(M.root_state(n))) == (P.conjugate(L1), P.conjugate(L2))
        assert P.meet(P.act(c0, M.root_state(a)), P.act(c0, M.root_state(n))) == (P.act(c0, L1), P.act(c0, L2))


@expected_failure("reading (c): the two halves of a W pair sent from one pixel fly apart at twice light's speed, their "
                  "separation grows by one link's space part every two ticks, so the energy read as the inverse "
                  "separation falls as 1/t: not kept in flight")
def test_target_free_light_keeps_its_energy_in_flight_two_halves() -> None:
    """Einstein 1905: in vacuum a light's frequency, and so its energy, does not change in flight. Reading (c): the light
    is its two halves far apart (BOT-092), its wavelength their separation, its energy the inverse; the halves of a W
    pair (u2, -u2) sent from one pixel keep one separation."""
    seps = P0.halves_separation(12)
    assert len(set(seps[1:])) == 1


# ------------------------------------------------------------------------------------------------ guards (rule 21)
def test_light_speed_comes_from_the_hop_alone() -> None:
    """The raster named +-u2 'light' (KIND, gone since run 2731); the one rule finds them without a name: of the 240 roots only +-u2
    travel without ticking (T = 0 over a period, space moved); 26 roots do not move at all over a period, the rest tick."""
    assert P0.null_movers() == sorted([E.U2POS, E.U2NEG])
    assert sum(1 for a in range(ROOT_COUNT) if not E.D60[0][a].any()) == 26


def test_the_hop_closes_in_one_period_so_places_are_read_off_one_period() -> None:
    """The structure the fast places reads: after PERIOD = 60 ticks every root is back (w^30 = 1) on the same link
    (60 = 0 mod 4), so x(60 k + s) = k D60 + x(s). The period table equals the tick-by-tick hop for every root, every
    start mod 4, over four periods and a part."""
    roots = list(range(ROOT_COUNT))
    for start in range(5):
        assert np.array_equal(P0.places(roots, 4 * P0.PERIOD + 7, start), P0._places_stepwise(roots, 4 * P0.PERIOD + 7, start))
    assert np.array_equal(P0.places([5, 5, 17], 0, 2), P0._places_stepwise([5, 5, 17], 0, 2))


def test_the_meeting_ticks_by_pairs_are_the_ticks_by_rows() -> None:
    """meeting_ticks compares the chronons two by two over all ticks at once; it equals the tick-by-tick count of distinct
    places, for every pair from a spread of roots (light, bodies, apart), three and four chronons, over four periods."""
    for a in range(0, ROOT_COUNT, 7):
        for b in range(0, ROOT_COUNT, 5):
            assert P.meeting_ticks([a, b], 4 * P0.PERIOD, a % 4) == P._meeting_ticks_by_rows([a, b], 4 * P0.PERIOD, a % 4)
    for rs in ([E.U2POS, E.U2NEG], _hadron('p'), [0, 0, 1], [3, 50, 50, 200], [7]):
        assert P.meeting_ticks(rs, 2 * P0.PERIOD) == P._meeting_ticks_by_rows(rs, 2 * P0.PERIOD)


def test_the_bodies_of_the_rule() -> None:
    """Computed (run 2728): 2037 of the 28,680 root pairs keep meeting (one drift a period), at ten frequencies from 1/60
    to 1/5 a tick; an electron and a positron sent from one place part in time (drift +-(3, 3, 3, 3)), ticking: 'apart'."""
    from collections import Counter
    nus: Counter[F] = Counter()
    for a in range(ROOT_COUNT):
        for b in range(a + 1, ROOT_COUNT):
            if P.keeps_meeting([a, b]):
                nus[P.meeting_frequency([a, b])] += 1
    assert sum(nus.values()) == 2037 and len(nus) == 10 and (min(nus), max(nus)) == (F(1, 60), F(1, 5))
    e = M.electron_roots()[0]
    assert P.kind_of([e, int(E.NEG[e])]) == 'apart' and tuple(E.D60[0][e]) == (3, 3, 3, 3)


def test_the_forced_energy_form_is_the_killing_form() -> None:
    """Reading (d): the quadratic forms on the Cartan kept by every element of W(E8) are one line (the reflection
    representation is irreducible): the Killing form, |v|^2 = <v, v>. Weighted by clocks, sum_d k_d |P_d a|^2 gives
    the light u2 the energy of every root a only when k_1 = k_2 = k_3 = k_5: the same form, forced again. The package's
    weights by turns a day (1, 15, 10, 6) give the electron 6 and the light 30; the forced form gives both 2, and on the
    electron 6 k_1 + 4 k_5 = 10 k_2 (the balance of run 2725) holds."""
    assert P0.invariant_forms_dimension() == 1
    assert P.balancing_weights() == ({1: 1, 2: 1, 3: 1, 5: 1},)
    e = M.electron_roots()[0]
    assert (M.energy(e, M.TURNS), M.energy(E.U2POS, M.TURNS)) == (6, 30)
    assert P.energy(E.R[e]) == P.energy(E.R[E.U2POS]) == 2
    assert M.clock_parts(e) == {1: F(6, 5), 2: 0, 3: 0, 5: F(4, 5)}


def test_the_frequencies_of_the_tick() -> None:
    """Reading (b): the tick's eigenvalues on the Cartan are e^(2 pi i nu) with nu = 0 (the steady clock), 1/2 (the
    period-2 clock, u2's line), 1/3 (period 3) and 1/5, 2/5 (period 5): u2 turns at 1/2 a tick alone; the electron's
    state at 0 (weight 6/5) and 1/5, 2/5 (weights adding to 4/5), so read as E = h nu with the lights' h the electron
    would carry less than a light (the frequency, unlike the forced form, does not balance the pair against its lights)."""
    assert P0.frequencies(E.R[E.U2POS]) == {F(1, 2): 2}
    e = M.electron_roots()[0]
    fe = P0.frequencies(E.R[e])
    assert fe[F(0)] == F(6, 5) and sum(fe.values()) == 2 and set(fe) <= {F(0), F(1, 5), F(2, 5)}
    assert P.mean_frequency(E.R[e]) < F(1, 2) == P.mean_frequency(E.R[E.U2POS])


def test_the_targets_do_not_see_the_sign() -> None:
    """Reading (a) needs one sign a pair (which of the two lights rides on +u2): the raster's own, modem.stack.signs (sgn Q, the
    positive system on the neutral roots). With every sign flipped the lights of every pair are the same two lights
    exchanged with their moves: the meeting at the flipped sign is the meeting followed by the exchange of the two
    moves; no target above reads which one rides on +u2."""
    for a in range(ROOT_COUNT):
        n = int(E.NEG[a])
        L1, L2 = _lights(a)
        F1, F2 = P.meet(M.root_state(a), M.root_state(n), sign=lambda r: -P.sign(r))
        assert (F1.pol, F2.pol) == (L1.pol, L2.pol) and (F1.mover, F2.mover) == (L2.mover, L1.mover)
        assert P.light_energy(F1) == P.light_energy(L1) and P.light_frequency(F1) == P.light_frequency(L1)


def test_the_electron_lights_are_transverse() -> None:
    """For a pair at rest on the raster (sigma 0: the electron, 63 pairs in all) the polarisation is orthogonal to the
    move: <H_a, u2> = sigma(a) = 0. The five electron roots' polarisations span 5 directions of the Cartan."""
    rest = [a for a in _pairs() if int(E.SIGMA[a]) == 0]
    assert len(rest) == 63
    for a in rest:
        assert all(P.transverse(L) for L in _lights(a))
    assert P.polarisation_rank(+1) == 8 and P.transverse_polarisation_rank(+1) == 7
    assert int(np.linalg.matrix_rank(E.R[list(M.electron_roots())].astype(float))) == 5


def test_the_sums_are_kept_and_the_meeting_is_an_involution() -> None:
    """Weight sum (0), polarisation sum (0) and move sum (0) kept on every opposite pair; everything else passes; the
    meeting done twice is undone on every state it meets."""
    for a in range(ROOT_COUNT):
        n = int(E.NEG[a])
        L1, L2 = _lights(a)
        assert P.weight_sum(L1, L2) == (0,) * 8
        assert all(x + y == 0 for x, y in zip(L1.pol, L2.pol)) and L1.mover + L2.mover == 0
        b = int(E.REFL[a][(a * 7) % ROOT_COUNT])
        s = (M.root_state(a), M.root_state(b))
        if b != n:
            assert P.meet(*s) == s
        assert P.meet(L1, L1) == (L1, L1)


def test_the_two_halves_fly_apart() -> None:
    """Reading (c) on the raster: u2 and -u2 sent from one pixel never meet again; each moves half a pixel a tick in the
    links' space, null (T = 0 over four ticks), so their separation grows: 0, then by one link's space part (sqrt 3 / 2
    ... read on the four links, |x|^2 grows as t^2)."""
    seps = P0.halves_separation(12)
    assert seps[0] == 0 and seps[4] < seps[8] < seps[12]


def test_the_meeting_keeps_the_tick() -> None:
    """Reading (a) in the tick's frame: the meeting at tick t + 1 of w a is w (the meeting at tick t of a) (the move is
    kept in the frame of tick 0, as the raster keeps its hidden roots), so it is the same at every phase."""
    for a in range(0, ROOT_COUNT, 3):
        wa = int(E.TICK_PERM[a])
        for t in (0, 5):
            L1, L2 = _lights(a, t)
            W1, W2 = _lights(wa, t + 1)
            assert (W1, W2) == (P.act(E._w, L1), P.act(E._w, L2))


# ------------------------------------------------------------------------------------------------ the ledger
def test_the_ledger_of_light_names_what_exists() -> None:
    """Every Setting the ledger names is in config, and every module it names imports; the ledger holds the meeting
    put-ins (chronons_meeting, link_order, modem_placement), the raster's meeting modes and its hidden root and the light
    package; the naming 'light' on +-u2 and light's speed, retired by run 2731, are in photon.RETIRED, not the ledger."""
    names = {x.name for x in P.LEDGER}
    for x in P.LEDGER:
        if x.where == 'config':
            assert x.name in config.DEFAULTS, x.name
        for mod in x.read_by:
            importlib.import_module('physics.' + mod.rsplit('.', 1)[0] if mod.count('.') > 1 else 'physics.' + mod)
    for must in ('chronons_meeting', 'link_order', 'modem_placement', 'alpha_em', 'raster meet', 'raster hidden root',
                 'light package', 'photon_screen'):
        assert must in names, must
    for gone in ("KIND 'light'", 'light speed'):
        assert gone in P.RETIRED and gone not in names, gone


# ------------------------------------------------------------------------------------------------ the knock-out
def _patch(what: str) -> list[tuple[Any, str, Any]]:
    """The patches of a knock-out, as (owner, attribute, new); applied by knocked_out, undone after."""
    from physics.modem.screen import places as PL, chronon_meetings as WM
    out: list[tuple[Any, str, Any]] = []
    if what in ('raster', 'all'):
        def no_meeting(self: Any, log: bool = False) -> None:
            self.met = (0, 0, 0)
        def no_unfuse(self: Any) -> None:
            self.met = (0, 0, 0)
        out += [(MP.Raster, '_meeting', no_meeting), (MP.Raster, '_unfuse', no_unfuse), (MP.BothWaysRaster, '_meeting', no_meeting)]
    if what in ('chronons', 'all'):
        out += [(WM, 'meet_two', lambda chronons, cs: None)]
    if what in ('modem', 'all'):
        src = textwrap.dedent(inspect.getsource(PL.Places.step))
        assert src.count('if len(ps) < 2:') == 1
        ns: dict[str, Any] = dict(vars(PL))
        exec(src.replace('if len(ps) < 2:', 'if True:'), ns)
        out += [(PL.Places, 'step', ns['step'])]
    return out


@contextlib.contextmanager
def knocked_out(what: str) -> Iterator[None]:
    """Within the block the meeting named is removed ('raster', 'chronons', 'modem' or 'all'); the classes are restored after."""
    patches = _patch(what)
    old = [(o, k, o.__dict__[k]) for o, k, _ in patches]
    try:
        for o, k, v in patches:
            setattr(o, k, v)
        yield
    finally:
        for o, k, v in old:
            setattr(o, k, v)


def knock_out(what: str) -> None:
    """Remove a meeting for the rest of this process (for a subprocess that then runs a test module)."""
    for o, k, v in _patch(what):
        setattr(o, k, v)


def raster_counts(meet: Any, ticks: int = 60, n: int = 600, L: int = 24) -> dict[str, int]:
    """A gas of n chronons on an L x L raster under one meeting mode: chronons shown and hidden at the end, meetings that
    changed something (summed over the ticks), lights shown (+-u2) at the start and at the end."""
    cls = MP.BothWaysRaster if meet in ('fuse_both', 'pass_both') else MP.Raster
    p = cls(L, 'ii')
    p.add_gas(n, seed=3)
    p.meet = meet
    l0 = MP.lights(p)
    met = 0
    for _ in range(ticks):
        p.step()
        met += p.met[0] + p.met[1]
    shown = int(p.on.sum()) if p.on is not None else n
    return {'shown': shown, 'hidden': n - shown, 'met': met, 'lights at start': l0, 'lights at end': MP.lights(p)}


def test_knocked_out_the_raster_meets_nothing() -> None:
    """With the raster's meeting knocked out, every mode ('light', 'fuse', 'pass', True) on a gas of 600 chronons for 60
    ticks: nothing meets, nothing is hidden, the lights shown stay those at the start (the dots-only hop)."""
    for meet in ('light', 'fuse', 'pass', True):
        with knocked_out('raster'):
            c = raster_counts(meet)
        assert c['met'] == 0 and c['hidden'] == 0 and c['lights at end'] == c['lights at start'], (meet, c)
    on = raster_counts('fuse')
    assert on['met'] > 0 and on['hidden'] > 0


def run_knocked(module: str, what: str = '') -> dict[str, str]:
    """Run one test module in a subprocess, with a knock-out or none: {test: 'ok' | 'xfail' | 'FAIL'}; the disk cache is
    off, so nothing computed with the meetings on is read back."""
    env = dict(os.environ, PHYSICS_NO_DISK_CACHE='1')
    env['PYTHONPATH'] = os.pathsep.join(p for p in (os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(
        os.path.abspath(__file__))))), env.get('PYTHONPATH', '')) if p)
    args = [sys.executable, '-m', 'physics.tests.machine.test_light_lead', '--knock', what or 'none', 'physics.tests.' + module]
    return run_child(args, env, module, what or 'none')


CHILD_TIMEOUT = 600  # number: seconds; a sweep's child (one test module, cold) took at most about 110 s alone: five times that. A child past it has hung


def run_child(args: list[str], env: dict[str, str], module: str, what: str,
              timeout: float | None = None) -> dict[str, str]:
    """One child of a sweep (run_knocked's, test_found_meetings.run_module_with's): its marks, and one flushed line
    `child <module> <what> <seconds> s` as it ends. A child still running after `timeout` seconds (CHILD_TIMEOUT) is
    killed with everything it started, not waited on, and is one FAIL whose name says which child it was
    ('<timeout:module:what:600s>'); check_knock_out_table and test_found_meetings.check_sweep refuse a table holding
    one."""
    limit = CHILD_TIMEOUT if timeout is None else timeout
    t0 = time.monotonic()
    proc = subprocess.Popen(args, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                            start_new_session=True)
    try:
        out, _ = proc.communicate(timeout=limit)
    except subprocess.TimeoutExpired:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        proc.communicate()
        print(f"child {module} {what} TIMEOUT after {limit:g} s: killed, a FAIL", flush=True)
        return {f"{TIMED_OUT}{module}:{what}:{limit:g}s>": 'FAIL'}
    print(f"child {module} {what} {time.monotonic() - t0:.1f} s", flush=True)
    return marks(out)


TIMED_OUT = '<timeout:'


def timed_out(rows: Any) -> list[str]:
    """The rows of a sweep's table that name a child stopped at its timeout."""
    if isinstance(rows, dict):
        return [r for v in rows.values() for r in timed_out(v)]
    return [r for r in rows if r.startswith(TIMED_OUT)]


def marks(stdout: str) -> dict[str, str]:
    """run_module's lines to {test: mark}; a FAIL whose traceback is TargetReached (an expected failure whose target is
    now reached) is 'reached'."""
    out: dict[str, str] = {}
    last = ''
    for line in stdout.splitlines():
        parts = line.split()
        if len(parts) >= 2 and parts[0] in ('ok', 'xfail', 'FAIL'):
            out[parts[1]] = parts[0]
            last = parts[1]
        elif last and 'TargetReached' in line and out.get(last) == 'FAIL':
            out[last] = 'reached'
    if not out:
        out['<module>'] = 'FAIL'
    return out


def knock_out_table(whats: tuple[str, ...] = ('raster', 'chronons', 'modem', 'all'),
                    modules: tuple[str, ...] | None = None) -> dict[str, dict[str, list[str]]]:
    """For each knock-out, module by module: the tests that turn red (ok or xfail before, FAIL after) and those whose
    expected failure passes with the meeting removed ('reached'), as 'test: before -> after'. The modules are
    test_knock_sweeps.KNOCK_MODULES unless given."""
    if modules is None:
        from physics.tests.machine.test_knock_sweeps import KNOCK_MODULES as modules
    table: dict[str, dict[str, list[str]]] = {w: {} for w in whats}
    for mod in modules:
        base = run_knocked(mod)
        for w in whats:
            after = run_knocked(mod, w)
            table[w][mod] = [f"{k}: {base.get(k)} -> {v}" for k, v in after.items() if v in ('FAIL', 'reached')
                             and base.get(k) != v]
    return table


def check_knock_out_table(table: dict[str, dict[str, list[str]]]) -> None:
    """What the table claims: knocking out all three meetings turns some test red (the meetings are load-bearing) and
    each knock-out leaves some module wholly green. No child was stopped at its timeout."""
    assert not timed_out(table), timed_out(table)
    assert any(table['all'].values()), table['all']
    for w, mods in table.items():
        assert any(not r for r in mods.values()), w


def test_light_carries_a_bit_every_tick_so_its_own_clock_stands_still() -> None:
    """Target (every textbook of relativity): along light's path no proper time passes, d tau = 0. On the raster: light's
    own word (+-u2) has a bit on every tick, E = 0 empty ticks and Q = 30 (alpha = 0, omega = 1), so its clock
    N = alpha/omega = 0 stands still; and it is the only pair of roots with alpha = 0. (The owner's question, 16 Dec:
    light at frequency 1/2 and alpha = omega = 1/2? The halves are the place's: alpha = omega = 1/2 is a flat place,
    U = 0, where light's local speed N/psi^2 is 1, tests/laws/test_laws.py; light's own chronon sits at alpha = 0.)"""
    from physics.math import alphabet
    from physics.math.e8 import ROOTS
    from physics.modem.demodulation import two_pairs
    for i in (E.U2POS, E.U2NEG):
        a, w = two_pairs.tick_shares(ROOTS[i])
        assert (a, w) == (F(0), F(1)), (i, a, w)
        assert alphabet.alpha(*two_pairs.ticks(ROOTS[i])) / alphabet.omega(*two_pairs.ticks(ROOTS[i])) == 0
    still = {i for i, r in enumerate(ROOTS) if two_pairs.tick_shares(r)[0] == 0}
    assert still == {E.U2POS, E.U2NEG}, sorted(still)

def test_light_s_halves_are_the_w_plus_and_w_minus_in_opposite_phase() -> None:
    """The owner's reading, 16 Dec ("it's those two W's ticking opposite each other"): the tick turns the W+ into the
    W- (w u2 = -u2, CRY-1635), so one chronon on u2 is W+ and W- on alternate ticks, a bit on every tick; the two
    halves of light are that chronon and its partner one tick out of phase: each word is the other shifted by one
    tick, and at every tick their bits are opposite, so the pair carries charge 0 (CHARGE +-1 cancel) at every tick."""
    from physics.modem.screen import meetings
    up, dn = E.U2POS, E.U2NEG
    assert np.array_equal(E.R[E.TICK_PERM[up]], -E.R[up])
    w_up = np.array(meetings.word_of_vector(E.R[up]))
    w_dn = np.array(meetings.word_of_vector(E.R[dn]))
    assert np.all(w_up != 0) and np.all(w_dn != 0)                # a bit on every tick, each half
    assert np.array_equal(w_dn, np.roll(w_up, 1)) or np.array_equal(w_dn, np.roll(w_up, -1))
    assert np.array_equal(w_up + w_dn, np.zeros_like(w_up))       # opposite at every tick
    assert E.CHARGE[up] + E.CHARGE[dn] == 0


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    if len(sys.argv) >= 4 and sys.argv[1] == '--knock':
        if sys.argv[2] != 'none':
            knock_out(sys.argv[2])
        mod = importlib.import_module(sys.argv[3])
        sys.exit(mod.main() if hasattr(mod, 'main') else run_module(vars(mod)))
    sys.exit(main())
