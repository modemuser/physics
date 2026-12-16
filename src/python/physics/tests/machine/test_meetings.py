"""Meetings from the holon: annihilation, pair creation, binding (run 2724).

The owner, 16 Dec: the meeting rules (annihilation, fusion, the modem's merge) are put in, and they are the wrong put-ins;
the math should give the meeting. Two chronons pass through one holon (one E8, one pixel) on one tick: their roots
(a, b) go to (a', b'). A meeting the math gives must be
    (i)   built from W(E8) and the tick alone (no table, no listing order);
    (ii)  its own inverse, or reversed by the plate's Theta (c0 M c0 = M^-1; CPT whole, C = -1 being central);
    (iii) a' + b' = a + b (so the charge, the day sum and the move on the four links, all linear in the root, are kept);
    (iv)  local: it reads the two roots and the tick's phase only.
The candidates (machine.meetings): M_h (a, b) = (h a, h b) where h (a + b) = a + b, else (a, b), for h a single mirror
s_v (passing, run 2719), two commuting mirrors s_p s_q, a power of the tick w^k, or c0 c' with c' one of those
involutions (reversed by Theta by construction).

The targets (established, rule 22), each with its source:
    1. Dirac 1930; para-positronium's two-photon decay; the 511 keV line: an electron and a positron at rest annihilate
       into two lights back to back, the total momentum (0) kept; each light carries one electron's energy.
    2. Breit and Wheeler 1934; STAR 2021 (PRL 127, 052302): two lights make an electron-positron pair, the same vertex
       run the other way.
    3. Chadwick and Goldhaber 1934 (the deuteron's photodisintegration), the hydrogen atom's ionisation: a bound pair
       holds alone and splits when a light is absorbed, never one-way.
    4. The model's test: exactly one meeting with (i) to (iv) does 1 to 3.
    5. The owner's guess: the modem's merge of places is fusion's mechanism.
Momentum (the package's measure): a chronon's move on the four links over sixty ticks, machine.plate.D60, the sum of
its hops; linear in the root, so the move of a pair is the move of a + b.

Run:  PYTHONPATH=src/python python src/python/physics/tests/machine/test_meetings.py
"""
from __future__ import annotations

import sys
from fractions import Fraction as F

import numpy as np

from functools import lru_cache
from typing import Any

from physics import e8
from physics.counts import DAY
from physics.e8 import Root
from physics.machine import meetings as M, plate as E, reflect
from physics.machine.world import World
from physics.modem import links as L
from physics.modem.places import Places
from physics.nuclei import seesaws as S
from physics.tests.targets import expected_failure, run_module


@lru_cache(maxsize=1)
def hydrogens() -> list[tuple[int, int]]:
    """(proton, electron) root indices of two slots sharing one index (nuclei.seesaws; test_cpt's hydrogen): 60."""
    sl = S.all_slots()
    return [(int(e8.INDEX[tuple(S.proton(k))]), int(e8.INDEX[tuple(S.electron(l))]))
            for k in sl for l in sl if len(k & l) == 1]


# ------------------------------------------------------------------------------------------------ the targets

@expected_failure("pigeonhole: a meeting with (ii) is a bijection of ordered root pairs and with (iii) of the opposite "
                  "pairs (a, -a) among themselves; the light states are two, (u2, -u2) and (-u2, u2), so at most one "
                  "unordered opposite pair goes to the light pair; the electron's five roots (one ring of five) are "
                  "five pairs, so at most one fifth of the electron-positron meetings annihilate; every candidate "
                  "reaches 0 or 1 of 5")
def test_target_every_electron_positron_pair_at_rest_annihilates_into_two_lights() -> None:
    """Dirac 1930 (para-positronium, the 511 keV line): some meeting with (i) to (iv) sends every electron-positron
    pair at rest, (e, -e) for each of the five roots the package names e (at every phase: the tick carries a chronon's
    root round the electron's ring of five), to the light pair (u2, -u2), back to back: the total move kept (0), the
    two lights' moves opposite."""
    es = M.electron_roots()
    assert all(int(E.SIGMA[e]) == 0 for e in es)                                 # at rest
    found = []
    for m in M.admissible():
        if all(M.pair(m, e, int(E.NEG[e])) in M.LIGHT_STATES for e in es):
            found.append(m)
    assert found
    for m in found:
        for e in es:
            a, b = M.pair(m, e, int(E.NEG[e]))
            for p in range(4):
                assert (M.move(a, p) + M.move(b, p) == M.move(e, p) + M.move(int(E.NEG[e]), p)).all()
                assert (M.move(a, p) == -M.move(b, p)).all() and M.move(a, p).any()


@expected_failure("the package's energy of a chronon (machine.reflect.sides, E = E_even + E_odd, the day's squared "
                  "bits) is 30 on light's roots and 6 on each of the electron's: two lights carry 60 where the pair "
                  "brought 12, whatever the meeting")
def test_target_each_light_carries_the_energy_of_one_electron() -> None:
    """The 511 keV line (para-positronium's two-photon decay at rest): each of the two lights carries the energy of one
    electron at rest, E(light) = E(e), so the pair's energy is kept by the annihilation."""
    el = sum(reflect.sides(Root(e8.ROOTS[E.U2POS])))
    for e in M.electron_roots():
        assert sum(reflect.sides(Root(e8.ROOTS[e]))) == el


def test_target_two_lights_make_an_electron_pair_and_it_annihilates_back() -> None:
    """Breit and Wheeler 1934; STAR 2021 (PRL 127, 052302): two lights meeting head on make an electron-positron pair,
    the vertex of annihilation run the other way: some meeting with (i) to (iv) sends (u2, -u2) to (e, -e) with e a
    root the package names e, and sends that (e, -e), meeting again, back to the light pair.

    REACHED (run 2724; the expected-failure mark written first said no candidate could, by Theta's argument for
    involutions; it raised TargetReached and was removed): 24 meetings reversed by Theta, h = +-c0 c' with c' = s_p s_q
    and c' u2 = +-e0, e0 the one root named e that c0 negates ('e 0' at tick 0), run the cycle
        (u2, -u2) -> (+-e0, -+e0) -> (-u2, u2) -> (-+e0, +-e0) -> (u2, -u2),
    M^4 = 1 on it, not an involution. Not forced: see test_what_two_lights_make."""
    es = set(M.electron_roots()) | {int(E.NEG[e]) for e in M.electron_roots()}
    ok = []
    for m in M.admissible():
        a, b = M.pair(m, E.U2POS, E.U2NEG)
        if a in es and M.pair(m, a, b) in M.LIGHT_STATES:
            ok.append(m)
    assert ok


@expected_failure("'fuse' (machine.plate): a fused pair never splits going forward, a light on its pixel or not; "
                  "'fuse_both' (run 2719): hydrogen splits at its second tick with no light given; a pair map reads "
                  "two roots: a light on the pixel makes three, and three on a pixel meet nothing, so no light is "
                  "absorbed; with (iii) a pair alone keeps a + b, so it cannot be given energy; under every candidate with "
                  "CPT whole hydrogen parts by its third tick")
def test_target_a_bound_pair_holds_alone_and_splits_when_a_light_is_absorbed() -> None:
    """Chadwick and Goldhaber 1934 (the deuteron's photodisintegration), the hydrogen atom's ionisation: binding is not
    one-way. A bound pair (hydrogen: the proton and the electron on one pixel) left alone stays together for a day;
    when a light lands on its pixel it is absorbed (one light fewer shown) and the two part. Tested on the plate's
    'fuse' and 'fuse_both' and on every candidate with CPT whole."""
    assert M.fusion_binds_and_splits('fuse', hydrogens())
    assert M.fusion_binds_and_splits('fuse_both', hydrogens())
    assert any(M.binds_and_splits(m, hydrogens()) for m in M.admissible())


@expected_failure("no candidate does all three: annihilation of every electron pair is out of reach by pigeonhole "
                  "(at most one opposite pair goes to the light pair); the 24 that make an electron pair from two "
                  "lights and annihilate it back reach one electron root of five; no candidate holds hydrogen alone "
                  "past its third tick, so none binds")
def test_target_exactly_one_meeting_does_all_three() -> None:
    """The model's test: among the meetings with (i) to (iv) and CPT whole, exactly one does targets 1 to 3; it is the
    meeting the math gives (machine.meetings.the_meeting)."""
    m = M.the_meeting(hydrogens())
    assert m is not None


# ------------------------------------------------------------------------------------------------ guards (rule 21)

def test_every_candidate_keeps_the_sum_and_so_the_move() -> None:
    """(iii) by construction: h (a + b) = a + b where M_h acts; so the charge, the day sum and the move on the links,
    linear in the root, are kept: move(a') + move(b') = move(a) + move(b) (plate.D60, all four starting links). Checked
    on every ordered pair for one candidate of each family, and on the opposite pairs and the light pair for all."""
    fams = {}
    for m in M.candidates():
        fams.setdefault(m.family, m)
    assert set(fams) == {'mirror', 'two mirrors', 'tick power', 'reversed'}
    for m in fams.values():
        assert M.keeps_sum(m), m.name
    for m in M.candidates():
        for a in (E.U2POS, *M.electron_roots()):
            x, y = M.pair(m, a, int(E.NEG[a]))
            assert (E.R[x] + E.R[y] == 0).all(), m.name
    assert all((M.move(a, p) + M.move(int(E.NEG[a]), p) == 0).all() for a in range(240) for p in range(4))


def test_the_move_is_linear_and_light_moves_back_to_back() -> None:
    """The package's momentum: the move over sixty ticks is linear in the root, D60 a = (f(a) (1, 1, 1, 1) + sigma(a) d),
    f the day sum's part (time), sigma = <a, u2> the space part: at rest = sigma 0; light (sigma +-2) moves
    (-15, 15, -15, 15) and (15, -15, 15, -15) from link 0: back to back."""
    for p in range(4):
        d = M.move(E.U2POS, p)
        assert (d == -M.move(E.U2NEG, p)).all() and d.any()
    for a in range(240):
        mv = M.move(a, 0)
        s = int(E.SIGMA[a])
        sp = mv - mv.mean()
        assert (2 * sp == s * M.move(E.U2POS, 0)).all() if s else (sp == 0).all()


def test_involutions_and_reversals() -> None:
    """(ii): the mirror and two-mirror meetings are involutions (h^2 = 1); the tick powers and c0 c' are reversed by
    Theta, c0 M c0 = M^-1 (c0 w^k c0 = w^-k; c0 (c0 c') c0 = c' c0 = (c0 c')^-1); every candidate is a bijection.
    Checked on every ordered pair for a sample of each family."""
    for m in M.sample_candidates():
        assert M.is_bijection(m), m.name
        if m.family in ('mirror', 'two mirrors'):
            assert M.is_involution(m), m.name
        else:
            assert M.reversed_by_theta(m), m.name


def test_pigeonhole_at_most_one_pair_goes_to_light() -> None:
    """Every candidate sends exactly one unordered opposite pair to the light pair (h^-1 u2: its own when h u2 = +-u2),
    and so at most one of the electron's five; the number of candidates that annihilate one electron root, by family."""
    count = {}
    for m in M.candidates():
        pre = M.light_preimages(m)
        assert len(pre) == 1
        n = sum(1 for e in M.electron_roots() if M.pair(m, e, int(E.NEG[e])) in M.LIGHT_STATES)
        assert n <= 1
        count[m.family] = count.get(m.family, 0) + n
    assert count == {'mirror': 0, 'two mirrors': 60, 'tick power': 0, 'reversed': 120}


def test_theta_kept_involutions_make_only_c0_fixed_pairs() -> None:
    """c0 u2 = u2. An involution M kept by c0 and by C sends (u2, -u2) to (a, -a) with c0 a = a. The c0-fixed roots
    are light, a gluon root, and roots of the rings 23 and 14 (8 roots), and none is named e; the Theta-kept two-mirror
    meetings (52) make light (40), a gluon pair (4), ring 23 (4), ring 14 (4); the Theta-kept mirrors (8) keep light."""
    c0 = E.REVERSE_ROOT[1]
    assert int(c0[E.U2POS]) == E.U2POS
    fixed = sorted({E.KIND[a] for a in range(240) if int(c0[a]) == a})
    assert fixed == ['gluon', 'light', 'ring 14', 'ring 23']
    assert not any(int(c0[e]) == e for e in M.electron_roots())
    kept = [m for m in M.candidates() if m.family in ('mirror', 'two mirrors') and M.kept_by_theta(m)]
    made = {}
    for m in kept:
        a, _ = M.pair(m, E.U2POS, E.U2NEG)
        assert int(c0[a]) == a
        made[(m.family, E.KIND[a])] = made.get((m.family, E.KIND[a]), 0) + 1
    assert made == {('mirror', 'light'): 8, ('two mirrors', 'light'): 40, ('two mirrors', 'gluon'): 4,
                    ('two mirrors', 'ring 23'): 4, ('two mirrors', 'ring 14'): 4}


def test_what_two_lights_make() -> None:
    """The pairs that two lights make and that annihilate back into two lights, over every candidate with CPT whole
    (machine.meetings.admissible: 8 mirrors, 52 two-mirror meetings, 29 tick powers, 7802 c0 c'): under the
    Theta-kept involutions only c0-fixed pairs (gluon, rings 23 and 14; light itself); under the reversed family the
    c0-fixed ones (cycle of two) and the c0-negated ones (cycle of four): e 0, u 0, d 14, d 23 (each with its
    conjugate). So the electron is one of seven partners the reversal allows, and 24 candidates (12 c' for each sign of
    c0) make it, alike on the four states of the cycle and different on the other pairs: choices left, put-ins by
    rule 2 (which partner, which c')."""
    c0 = E.REVERSE_ROOT[1]
    assert sorted({E.KIND[a] for a in range(240) if int(c0[a]) == int(E.NEG[a])}) == \
        ['d 14', 'd 23', 'd^c 14', 'd^c 23', 'e 0', 'e^c 0', 'u 0', 'u^c 0']
    made: dict[str, int] = {}
    for m in M.admissible():
        a, b = M.pair(m, E.U2POS, E.U2NEG)
        if (a, b) not in M.LIGHT_STATES and M.pair(m, a, b) in M.LIGHT_STATES:
            k = E.KIND[a].replace('^c', '')
            made[k] = made.get(k, 0) + 1
    assert made == {'gluon': 28, 'ring 23': 28, 'ring 14': 28, 'e 0': 24, 'u 0': 24, 'd 14': 24, 'd 23': 24}
    es = set(M.electron_roots()) | {int(E.NEG[e]) for e in M.electron_roots()}
    cyc = set()
    for m in M.admissible():
        a, b = M.pair(m, E.U2POS, E.U2NEG)
        if a in es and M.pair(m, a, b) in M.LIGHT_STATES:
            x = M.pair(m, a, b)
            y = M.pair(m, *x)
            cyc.add((E.KIND[a], x, E.KIND[y[0]], M.pair(m, *y)))
            assert M.reversed_by_theta(m) and not M.is_involution(m)
    assert cyc == {('e 0', (E.U2NEG, E.U2POS), 'e^c 0', (E.U2POS, E.U2NEG)),
                   ('e^c 0', (E.U2NEG, E.U2POS), 'e 0', (E.U2POS, E.U2NEG))}


def test_one_mirror_never_reaches_light_from_rest() -> None:
    """sigma(s_v a) = sigma(a) - <a, v> sigma(v): from a resting root (sigma 0) one mirror reaches sigma 0 or +-1, never
    +-2 (CRY-1824: never in one); two lights under one mirror stay light or become a pair with sigma = 2 - <u2, v>^2 =
    1, moving; never at rest."""
    for m in M.candidates():
        if m.family != 'mirror':
            continue
        for e in range(240):
            if int(E.SIGMA[e]) == 0:
                a, _ = M.pair(m, e, int(E.NEG[e]))
                assert abs(int(E.SIGMA[a])) <= 1
        a, _ = M.pair(m, E.U2POS, E.U2NEG)
        assert abs(int(E.SIGMA[a])) in (1, 2)


def test_no_candidate_holds_hydrogen() -> None:
    """Hydrogen (the 60 proton-electron placements of nuclei.seesaws) on one pixel: 12 share a pixel after the first hop
    (the meeting comes after the hop, so the other 48 part before any meeting can act); under every candidate with
    CPT whole none stays past its third tick."""
    assert len(hydrogens()) == 60
    first = [(p, e) for p, e in hydrogens() if M.together_ticks(None, p, e, 1) == 1]
    assert len(first) == 12
    longest = max(M.together_ticks(m, p, e) for m in M.admissible() for p, e in first)
    assert longest == 3


def test_the_hidden_root_is_what_carries_the_annihilation() -> None:
    """For comparison: the plate's put-in 'light' (a second, hidden root a chronon) sends every electron-positron pair
    at rest to two lights, back to back; the hidden root holds what the light pair has no room for (63 resting pairs,
    one light pair)."""
    for e in M.electron_roots():
        p = E.Plate(32, 'ii')
        p.meet = 'light'
        p.add([(16, 16), (16, 16)], [e, int(E.NEG[e])])
        p.step()
        assert sorted(int(abs(s)) for s in E.SIGMA[p.root]) == [2, 2]
        assert int(E.SIGMA[p.root[0]]) == -int(E.SIGMA[p.root[1]])
    assert len([a for a in range(240) if int(E.SIGMA[a]) == 0]) // 2 == 63


def test_the_merge_is_fusion() -> None:
    """Target 5, the owner's guess: the modem's merge of places and fusion are one mechanism. A merged place moves by the
    summed bit of its members; a fused chronon by the bit of a + b; the bit is linear, so the two move alike tick for
    tick: both are Pi (a, b) = (a + b, nothing), the annihilation (a + b = 0) the same map again. Pi is not injective:
    two pairs with one sum merge into places with one future, so neither the merge nor fusion has a reversal from
    the state (the run back reads the history)."""
    paths = merged_paths()
    assert paths['merge'] == paths['fuse']
    assert paths['merge'] == paths['sum']
    assert paths['other pair'] == paths['merge']
    assert paths['roots'][0] != paths['roots'][1]


# ------------------------------------------------------------------------------------------------ the view across machine and modem
def _decompositions(s: int) -> list[tuple[int, int]]:
    """The pairs (a, b) of roots with a + b = s and <a, b> = -1 (a before b in the roots' order)."""
    return [(a, int(E.REFL[a, s])) for a in range(len(E.R))
            if int(E.PROD[a, s]) == 1 and a < int(E.REFL[a, s])]


def merged_paths(ticks: int = DAY) -> dict[str, Any]:
    """The path on the four links of a merged place (modem.places, world meeting 'annihilate': the two are not
    opposite, so nothing happens in the world and the places merge), of the same place when the world fuses the two
    (world meeting 'fuse': one takes a + b, the other ends), and of one place with the root a + b, from the tick of the
    merge on; and of a second pair with the same sum merging at the same point: Pi (a, b) = (a + b, nothing) four ways.
    'roots' holds the two pairs (which differ) and their sum; 'pairs' their starting points."""
    s = next(int(i) for i in np.nonzero(E.PURE > 0)[0] if abs(int(E.SIGMA[i])) != 2 and len(_decompositions(int(i))) >= 2)
    (a, b), (a2, b2) = _decompositions(s)[:2]
    j = L.link(0)

    def e(k: int) -> tuple[int, int, int, int]:
        return tuple(int(i == j) * k for i in range(4))           # type: ignore[return-value]

    def run(meeting: str, pairs: list[tuple[int, int]]) -> tuple[list[tuple[int, ...]], list[tuple[int, ...]]]:
        pl = Places(world=World(meeting=meeting))
        starts = []
        g0 = int(E.HOP[a])                                   # every pair merges where (a, b) does
        for x, y in pairs:
            for r in (x, y):
                at = e(g0 - int(E.HOP[r]))
                starts.append(at)
                pl.add([tuple(int(v) for v in E.R[r])], at=at)
        pl.step(1 + ticks)
        assert all(p.merged_into == 0 for p in pl.places[1:]), 'the places did not merge at the first tick'
        return [tuple(int(v) for v in c) for c in pl.places[0].path[1:]], starts

    merge, starts = run('annihilate', [(a, b)])
    fuse, _ = run('fuse', [(a, b)])
    other, starts2 = run('annihilate', [(a2, b2)])
    one = Places(world=World(meeting='annihilate'))
    one.add([tuple(int(v) for v in E.R[s])], at=e(int(E.HOP[a]) - int(E.HOP[s])))
    one.step(1 + ticks)
    total = [tuple(int(v) for v in c) for c in one.places[0].path[1:]]
    return {'merge': merge, 'fuse': fuse, 'sum': total, 'other pair': other, 'pairs': (starts, starts2),
            'roots': ((a, b), (a2, b2), s)}


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
