"""The meeting is demodulation, and demodulation rewrites the machine (run 2781, ONE-498).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that
   asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

The owner, 17 Dec: "meetings have a rule, but the rule is just demodulation, and thus a rewriting of the machine." No
meeting table: where two chronons v1, v2 meet, the modem reads their joined day back into roots,

    modulation     g_t(v) = <w^t v, theta>, t = 0..29         (modem.readout.bits; linear in v)
    joined day     G = g(v1) + g(v2) = g(v1 + v2)
    demodulation   D(G) = { {r_1 .. r_k} roots : sum_i g(r_i) = G }
    rewrite        the machine's state after the meeting is a set read back (the modem sets it; the machine only ticks)

The readout is a 30 x 8 matrix of rank 8 with a minor of determinant 1, so g is injective on the lattice and a day
in its image has a whole preimage: sum_i r_i = v1 + v2 is forced by the demodulation, not put in. The day reads the sum
only, so it does not fix k; the forced energy <v, v> (2 on every root, modem.screen.photon.energy) kept gives
2k = 4, k = 2 (config meeting_by_demodulation = 'energy kept'; 'any count' gives k = 0..3).

The targets (each also run with the machine closed, nothing rewritten, where the rewrite is what reaches it):
  T1  conservation (charge, colour, T3, Y in the dictionary's labels) over all 240 x 240 meetings;
  T2  Dirac 1930: e- e+ at rest go to two lights, never one; 511 keV each (PDG S003), back to back;
      para-positronium's two-photon branch is about one (QED; the four-photon branch is about 1e-6);
  T3  positronium: para (C = +1) to an even number of lights, ortho (C = -1) to an odd number, three; the lifetimes'
      ratio tau_o/tau_p = lambda_p/lambda_o (Al-Ramadhan and Gidley 1994; Vallery, Zitzewitz and Gidley 2003);
  T4  the old meeting rules (meeting_rules 'found', chronons_meeting 'annihilate', 'fuse', 'reflect', 'recoil'):
      which of their outcomes demodulation gives, and where it differs;
      Wigner 1931 / Lueders-Pauli: a meeting run back gives what went in (one outcome for the reversed meeting);
  T5  Bell: CHSH at Tsirelson's 2 sqrt2 with the machine closed and with the rewrite;
  T6  closed against rewritten, per target.

Run: python -m physics.tests.modem.demodulation.test_meeting_by_demodulation
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

import numpy as np

from physics import config
from physics.data import published
from physics.math import e8
from physics.math import kind as particles
from physics.machine import chronon
from physics.machine.tick import DAY
from physics.modem.demodulation import meeting as D
from physics.modem.screen import meetings as M
from physics.modem.screen import photon
from physics.modem.screen import raster as E
from physics.modem.screen import reflect
from physics.tests.targets import expected_failure, run_module

ROOTS = e8.ROOTS
N = len(ROOTS)


def _labels(r: tuple[int, ...]) -> tuple[Fraction, ...]:
    """Q, T3, Y and the two colour charges T3_c = (f0 - f1)/2, Y_c = (f0 + f1 - 2 f2)/3 (the dictionary's; the raw
    SU(5) slots carry an overall shift and are not charges)."""
    p = particles.particle(e8.Root(r))
    f = p.force
    return p.charge, p.T3, p.Y, Fraction(f[0] - f[1], 2), Fraction(f[0] + f[1] - 2 * f[2], 3)


def _label_sum(rs) -> tuple:
    return tuple(sum(x) for x in zip(*(_labels(tuple(r)) for r in rs)))


def _electron() -> int:
    return M.electron_roots()[0]


# ================================================================================================ the readout (facts)


def test_the_readout_is_injective_on_the_lattice_for_every_order() -> None:
    """Fact: g is a 30 x 8 whole matrix of rank 8 for all 256 orders of the nine reflections, with an 8 x 8 minor of
    determinant +-1 in the standard order: a day determines its lattice vector, and a whole day in the image has a
    whole preimage."""
    from physics.modem import screen
    R = D.readout_matrix()
    assert R.shape == (30, 8)
    assert D.readout_rank() == 8
    rows = D.unimodular_minor()
    assert rows is not None and len(rows) == 8
    assert abs(screen.matrix_det(R[list(rows)])) == 1
    from physics.math.e8.coxeter import all_orders
    assert {D.readout_rank(o) for o in all_orders()} == {8}


def test_demodulation_reads_back_the_vector_of_a_day() -> None:
    """Fact: invert(g(v)) = v for every root and every sum of two roots; a day not in the image reads nothing."""
    for a in range(N):
        assert D.invert(D.day(ROOTS[a])) == tuple(ROOTS[a])
    sums = {tuple(int(x) + int(y) for x, y in zip(ROOTS[a], ROOTS[b])) for a in range(N) for b in range(a, N)}
    for s in sums:
        assert D.invert(D.day(s)) == s
    assert D.invert((1,) + (0,) * 29) is None


def test_the_outcome_counts_by_inner_product() -> None:
    """Fact: the two-root sets with the sum a + b number 120, 28, 7, 1, 1 for <a, b> = -2, -1, 0, 1, 2 (each with the
    pair itself among them); one root when <a, b> = -1 (the bracket's fusion); none when a = -b."""
    want = {-2: 120, -1: 28, 0: 7, 1: 1, 2: 1}
    seen: dict[int, set[int]] = {}
    for a in range(N):
        for b in range(a, N):
            ip = e8.inner(ROOTS[a], ROOTS[b])
            out = D.meet(ROOTS[a], ROOTS[b], sizes=(1, 2))
            seen.setdefault(ip, set()).add(len(out[2]))
            assert (len(out[1]) == 1) == (ip == -1)
            assert tuple(sorted((a, b))) in out[2]
    assert {k: v.pop() for k, v in seen.items() if len(v) == 1} == want


# ================================================================================================ T1 conservation


def test_target_every_demodulated_outcome_keeps_charge_colour_weak_and_hypercharge() -> None:
    """Target (charge, colour and the weak charges are kept at every vertex: Noether; the Standard Model's gauge
    symmetry): for every meeting of two of the 240 roots, opposite or not, every demodulated outcome (two roots, and the
    one root of fusion) carries the sum the two brought in: the lattice vector, Q, T3, Y and the colour weight."""
    labels = [_labels(r) for r in ROOTS]
    for a in range(N):
        for b in range(a, N):
            s = tuple(int(x) + int(y) for x, y in zip(ROOTS[a], ROOTS[b]))
            want = tuple(x + y for x, y in zip(labels[a], labels[b]))
            for k, sets in D.meet(ROOTS[a], ROOTS[b], sizes=(1, 2)).items():
                for m in sets:
                    rs = [ROOTS[i] for i in m]
                    assert tuple(int(x) for x in np.sum(rs, axis=0)) == s
                    assert tuple(sum(labels[i][c] for i in m) for c in range(5)) == want


def test_target_conservation_holds_in_the_closed_machine_too() -> None:
    """Target T1 with the machine closed (meeting_by_demodulation 'off'): nothing is rewritten, the state after the
    meeting is the state before, and the tick (linear) keeps the sum over every root pair."""
    with config.override(meeting_by_demodulation='off'):
        for a in range(N):
            for b in range(a, N):
                ra, rb = ROOTS[a], ROOTS[b]
                (w, after), = D.rewrite((ra, rb), 0, 1)
                assert w == 1 and after == (ra, rb)
                want = tuple(chronon.step(ra + rb))
                assert tuple(np.sum([chronon.step(r) for r in after], axis=0)) == want


# ================================================================================================ T2 e- e+


def _ee_outcomes(t: int = 0) -> dict[int, list[tuple[int, ...]]]:
    e = int(E.TICK_POW[t][_electron()])
    return D.meet(ROOTS[e], ROOTS[int(E.NEG[e])], sizes=(0, 1, 2, 3))


def test_target_electron_and_positron_go_to_two_lights() -> None:
    """Target (Dirac 1930; the 511 keV line): an electron and a positron meeting go to two lights. With the rewrite on
    (meeting_by_demodulation 'energy kept'), at every phase of the day, among the outcomes of every electron root is the
    two-light set: two roots that travel without ticking (modem.screen.photon.moves_null), +-u2."""
    with config.override(meeting_by_demodulation='energy kept'):
        for e0 in M.electron_roots():
            for t in range(DAY):
                e = int(E.TICK_POW[t][e0])
                branches = D.rewrite((ROOTS[e], ROOTS[int(E.NEG[e])]), 0, 1)
                assert any(D.all_lights(after, t) and len(after) == 2 for _, after in branches)


@expected_failure("closed, nothing is rewritten: the electron and the positron tick on as e and -e (w e, w^2 e, ...), "
                  "never +-u2: the two lights need the rewrite")
def test_target_electron_and_positron_go_to_two_lights_closed() -> None:
    """Target T2 (Dirac 1930) with the machine closed (meeting_by_demodulation 'off'): the pair goes to two lights at
    some tick of the day."""
    e = _electron()
    with config.override(meeting_by_demodulation='off'):
        (_, after), = D.rewrite((ROOTS[e], ROOTS[int(E.NEG[e])]), 0, 1)
    states = [after]
    for _ in range(29):
        states.append(tuple(chronon.step(r) for r in states[-1]))
    assert any(D.all_lights(state, t) and len(state) == 2 for t, state in enumerate(states))


def test_target_never_one_light_alone() -> None:
    """Target (QED: one photon cannot carry a pair at rest, energy and momentum): no single root demodulates the zero
    day (a root's day is not nought): no outcome is one light alone. (A light beside other roots is allowed: three
    roots adding to nought may hold one light.)"""
    for t in range(DAY):
        out = _ee_outcomes(t)
        assert out[1] == []
        for k, sets in out.items():
            for m in sets:
                lights = [i for i in m if D.is_light(i, t)]
                assert not (len(m) == 1 and lights)


def test_target_the_two_lights_are_511_kev_each_and_back_to_back() -> None:
    """Target (PDG S003, m_e c^2 = 0.51099895 MeV; Dirac 1930): the two lights demodulated from e- e+ at rest each carry
    m_e c^2 in the forced energy <v, v> (ratio 1 to one electron root) and move opposite on the four links, each null."""
    e = _electron()
    for t in range(DAY):
        two = [m for m in _ee_outcomes(t)[2] if D.all_lights(m, t)]
        assert len(two) == 1
        i, j = two[0]
        for x in (i, j):
            assert photon.energy(ROOTS[x]) / photon.energy(ROOTS[e]) == 1
            assert photon.moves_null(x, t)
        mi, mj = photon.places([i], 60, t)[-1, 0], photon.places([j], 60, t)[-1, 0]
        assert (mi == -mj).all() and mi.any()


@expected_failure(lambda: f"count weights: the two-light set is one of the {len(_ee_outcomes()[2])} two-root sets of the "
                  f"zero day (the pair itself, 118 other pairs, the lights), each kept by the forced energy (every root "
                  f"has <v, v> = 2): the two-light share is 1/120; nothing in the day tells the lights apart")
def test_target_para_positronium_goes_almost_only_to_two_photons() -> None:
    """Target (QED; Wheeler 1946): para-positronium decays to two photons with a branching of one to within about 1e-6
    (the four-photon branch). Read: the weight of the two-light outcome among para's demodulated outcomes, count
    weights, energy kept.
    tolerance: 2e-6 matches QED's ~1.4e-6 four-photon branch."""
    with config.override(meeting_by_demodulation='energy kept'):
        amp = D.positronium(_electron(), +1)
    tot = sum(abs(x) ** 2 for x in amp.values())
    two = sum(abs(x) ** 2 for m, x in amp.items() if len(m) == 2 and D.all_lights(m, 0))
    assert abs(two / tot - 1) < 2e-6


# ================================================================================================ T3 positronium


def test_target_para_positronium_goes_to_an_even_number_of_lights() -> None:
    """Target (C parity, Yang 1950, Wolfenstein-Ravenhall 1952): para-positronium (C = +1, here the C-even pair
    e(1) e+(2) + e+(1) e(2)) goes to an even number of photons: its two-light amplitude is not nought, and no outcome of
    para with a non-nought amplitude is an odd number of lights."""
    for size in ('energy kept', 'any count'):
        with config.override(meeting_by_demodulation=size):
            amp = D.positronium(_electron(), +1)
        assert any(x != 0 and D.all_lights(m, 0) and len(m) == 2 for m, x in amp.items())
        assert not any(x != 0 and m and D.all_lights(m, 0) and len(m) % 2 for m, x in amp.items())


def test_target_ortho_positronium_never_goes_to_an_even_number_of_lights() -> None:
    """Target (C parity): ortho-positronium (C = -1, e(1) e+(2) - e+(1) e(2)) never goes to an even number of photons.
    The joined day of the two orders is one day (g(e) + g(-e) = g(-e) + g(e)), so every demodulated outcome gets the
    amplitude 1 - 1 = 0: no two lights."""
    for size in ('energy kept', 'any count'):
        with config.override(meeting_by_demodulation=size):
            amp = D.positronium(_electron(), -1)
        assert not any(x != 0 and m and D.all_lights(m, 0) and len(m) % 2 == 0 for m, x in amp.items())


@expected_failure("ortho's amplitude is nought on every demodulated outcome (one joined day for both orders), and no "
                  "odd set of lights demodulates the zero day at all: the lights are +-u2 only (the one null mover pair) "
                  "and an odd number of +-u2 never sums to nought; with the forced energy kept the count is two anyway")
def test_target_ortho_positronium_goes_to_three_photons() -> None:
    """Target (Ore and Powell 1949): ortho-positronium decays to three photons. Read: a three-light outcome with a
    non-nought amplitude, any count of roots."""
    with config.override(meeting_by_demodulation='any count'):
        amp = D.positronium(_electron(), -1)
    assert any(x != 0 and len(m) == 3 and D.all_lights(m, 0) for m, x in amp.items())


@expected_failure("ortho's demodulated rate is nought (every amplitude cancels), so the ratio is not finite; the "
                  "suppression by alpha that gives 1135 is not in a reading of the day")
def test_target_the_positronium_lifetime_ratio() -> None:
    """Target: tau(o-Ps)/tau(p-Ps) = lambda_p/lambda_o = 7990.9 / 7.0404 = 1135.0 (Al-Ramadhan and Gidley, PRL 72, 1632
    (1994); Vallery, Zitzewitz and Gidley, PRL 90, 203402 (2003); physics.data.published). Read: the ratio of the
    summed squared amplitudes of para's and ortho's demodulated outcomes, within one error.
    tolerance: 1 sigma propagated from physics.data.published rate uncertainties."""
    rp_row = published.row("positronium_para_decay_rate")
    ro_row = published.row("positronium_ortho_decay_rate")
    want = rp_row.value / ro_row.value
    rel_err = math.hypot(rp_row.err_plus / rp_row.value, ro_row.err_plus / ro_row.value)
    with config.override(meeting_by_demodulation='any count'):
        rp = sum(abs(x) ** 2 for x in D.positronium(_electron(), +1).values())
        ro = sum(abs(x) ** 2 for x in D.positronium(_electron(), -1).values())
    assert ro > 0
    assert abs(rp / ro / want - 1) <= rel_err


@expected_failure("closed, nothing is rewritten: para-positronium ticks on as the pair and makes no light")
def test_target_para_positronium_goes_to_two_lights_closed() -> None:
    """Target T3 (para to an even number of lights) with the machine closed (meeting_by_demodulation 'off')."""
    with config.override(meeting_by_demodulation='off'):
        amp = D.positronium(_electron(), +1)
    assert any(x != 0 and m and D.all_lights(m, 0) for m, x in amp.items())


# ================================================================================================ T4 the old rules


def test_meet_equals_demodulate_of_joined_day_on_all_inner_product_classes() -> None:
    """Linearity and lattice injectivity of the readout: invert(day(v1) + day(v2)) == v1 + v2, so D.meet(v1, v2)
    equals demodulate(day(v1) + day(v2)) on representatives of all five E8 inner-product classes {-2, -1, 0, 1, 2}."""
    seen: dict[int, int] = {}
    for b in range(N):
        ip = e8.inner(ROOTS[0], ROOTS[b])
        if ip not in seen:
            seen[ip] = b
    assert set(seen) == {-2, -1, 0, 1, 2}
    for ip, b in sorted(seen.items()):
        ra, rb = ROOTS[0], ROOTS[b]
        g = tuple(x + y for x, y in zip(D.day(ra), D.day(rb)))
        want = {k: D.demodulate(g, k) for k in (1, 2)}
        assert D.meet(ra, rb, sizes=(1, 2)) == want, ip
        assert D.meet_from_sum(tuple(x + y for x, y in zip(ra, rb)), sizes=(1, 2)) == want, ip


def test_every_outcome_of_the_found_rule_is_demodulated() -> None:
    """The owner's question, the found rule (meeting_rules 'found', modem.screen.meeting_rule.meet, chronon_meetings):
    opposites to the two lights +-u2, the lights to the pair back, a + b a root to the fusion, every other pair passing:
    each of these outcomes is one of the demodulated outcomes of its meeting (sizes 1 and 2), at every phase tested."""
    for t in (0, 1, 7):
        for a in range(N):
            for b in range(N):
                old = D.found_rule_outcome(a, b, t)
                assert old in D.meet(ROOTS[a], ROOTS[b], sizes=(len(old),))[len(old)], (a, b, t, old)


def test_every_hand_over_of_reflect_and_recoil_is_demodulated() -> None:
    """chronons_meeting 'reflect' and 'recoil' (modem.screen.reflect: elastic, seesaw_kept): every hand-over they may
    take is a demodulated outcome (a hand-over keeps the sum), on a sample of pairs; 'annihilate' (both end) is the
    size-0 outcome of the zero day."""
    for a in range(0, N, 11):
        for b in range(0, N, 3):
            ra, rb = e8.Root(ROOTS[a]), e8.Root(ROOTS[b])
            two = D.meet(ROOTS[a], ROOTS[b], sizes=(2,))[2]
            for _, a2, b2 in reflect.elastic(ra, rb) + reflect.seesaw_kept(ra, rb):
                assert tuple(sorted((e8.INDEX[tuple(a2)], e8.INDEX[tuple(b2)]))) in two
    assert _ee_outcomes()[0] == [()]


def test_where_demodulation_differs_from_the_found_rule() -> None:
    """The differences, counted over the 240 x 240 ordered meetings at tick 0 (D.compare_with_found_rule), checked
    against E8's root inner-product multiplicities (<a, b> in {-2: 1, -1: 56, 0: 126, 1: 56, 2: 1}) and the two-root
    set counts (120 opposites, 28 <a, b> = -1, 7 <a, b> = 0, 1 for <a, b> > 0); with the forced energy kept the found
    rule's fusion (energy 4 to 2) and 'annihilate' (4 to 0) are not demodulated outcomes; the lights' polarisation, the
    found rule's memory of the pair, is not in the day."""
    from collections import Counter
    ip_counts = Counter(e8.inner(ROOTS[0], r) for r in ROOTS)
    c = D.compare_with_found_rule()
    assert c["old outcome demodulated"] == N * N
    assert c["fusion breaks the forced energy"] == N * ip_counts[-1]
    assert c["outcomes per meeting"] == {120: N * ip_counts[-2], 28: N * ip_counts[-1], 7: N * ip_counts[0],
                                         1: N * (ip_counts[1] + ip_counts[2])}
    assert c["old outcome is one of several"] == N * (ip_counts[-2] + ip_counts[-1] + ip_counts[0])


@expected_failure("demodulation is many to one: the zero day of two lights reads back 120 pairs, among them the pair "
                  "that made the lights; the found rule's polarisation (a hidden memory of the pair) is not in the day")
def test_target_a_meeting_run_back_gives_what_went_in() -> None:
    """Target (Wigner 1931, Lueders 1954, Pauli 1955: unitarity and T): a meeting run back gives back what went in, one
    outcome: the two lights an electron pair demodulates to, meeting again, demodulate to that pair only."""
    with config.override(meeting_by_demodulation='energy kept'):
        e = _electron()
        lights = [m for m in _ee_outcomes()[2] if D.all_lights(m, 0)][0]
        back = D.rewrite(tuple(ROOTS[i] for i in lights), 0, 1)
    assert len(back) == 1 and set(back[0][1]) == {ROOTS[e], ROOTS[int(E.NEG[e])]}


def test_breit_wheeler_two_lights_make_the_pair_among_the_demodulated() -> None:
    """Target (Breit and Wheeler 1934, STAR 2021): two lights make the pair; the pair is among the outcomes of the
    lights' meeting (rewrite on)."""
    with config.override(meeting_by_demodulation='energy kept'):
        back = D.rewrite((ROOTS[E.U2POS], ROOTS[E.U2NEG]), 0, 1)
    e = _electron()
    assert any(set(after) == {ROOTS[e], ROOTS[int(E.NEG[e])]} for _, after in back)


# ================================================================================================ T5 Bell


def _chsh() -> float:
    from physics.observer.quantum import singlet as S
    ex, ez = np.array([1.0, 0.0, 0.0]), np.array([0.0, 0.0, 1.0])
    b, b2 = -(ex + ez) / math.sqrt(2), -(ex - ez) / math.sqrt(2)
    return abs(S.correlation(ex, b) + S.correlation(ex, b2) + S.correlation(ez, b) - S.correlation(ez, b2))


def test_target_chsh_at_tsirelson_closed_and_rewritten() -> None:
    """Target (Tsirelson 1980; Aspect 1982, settings chosen late): CHSH = 2 sqrt2 with the machine closed and with the
    rewrite. The singlet's correlation (observer.quantum.singlet, test_singlet) reads the pair at its meeting and no
    meeting rule: it is the same number under every value of meeting_by_demodulation."""
    vals = []
    for v in ('off', 'energy kept', 'any count'):
        with config.override(meeting_by_demodulation=v):
            vals.append(_chsh())
    assert all(abs(x - 2 * math.sqrt(2)) < 1e-12 for x in vals)
    import inspect
    from physics.observer.quantum import singlet as S
    assert "meeting_by_demodulation" not in inspect.getsource(S)


# ================================================================================================ guards


def test_the_rewrite_branches_carry_weights_that_add_to_one() -> None:
    """Guard: the rewrite gives every demodulated outcome with the weight of its ordered assignments to the two
    chronons, adding to one; closed it gives the state itself with weight one."""
    a, b = ROOTS[0], ROOTS[5]
    for v in ('off', 'energy kept', 'any count'):
        with config.override(meeting_by_demodulation=v):
            br = D.rewrite((a, b, ROOTS[9]), 0, 1)
        assert sum(w for w, _ in br) == 1
        assert all(s[-1] == ROOTS[9] for _, s in br)


def test_demodulation_commutes_with_c() -> None:
    """Guard (CPT rule: C): g(-v) = -g(v), so the outcomes of -a, -b are the negated outcomes of a, b, over all pairs."""
    for a in range(N):
        for b in range(a, N):
            out = D.meet(ROOTS[a], ROOTS[b], sizes=(2,))[2]
            neg = D.meet(ROOTS[int(E.NEG[a])], ROOTS[int(E.NEG[b])], sizes=(2,))[2]
            assert sorted(tuple(sorted(int(E.NEG[i]) for i in m)) for m in out) == sorted(neg)


def test_the_machine_imports_nothing_from_the_demodulation() -> None:
    """Guard (the machine only ticks): no file of physics.machine imports the demodulation; the rewrite is the modem
    setting the machine's state."""
    import pathlib
    root = pathlib.Path(chronon.__file__).parent
    assert not any("demodulation" in f.read_text() for f in root.glob("*.py"))


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
