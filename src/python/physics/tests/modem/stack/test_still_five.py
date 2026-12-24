"""Where E8's roots land on the four links by the tick's own still part (run 2816; modem.stack.still_five).

The map is CRY-1836's (run 2155): the part of E8 the tick keeps still or turns as a clock is spanned by the day vector
b (kept), u2 (reversed) and the plane of thirds (turned by a third); five weights there are light-like for the one form
the tick keeps that makes them so, and four of them have the four links' products. A root's part in that space is
then a whole-number sum of links. The targets first: the map's own properties as CRY-1836 states them; then what this
run asks: where the leptons land, where the colour and the charge sit, and what a joined pair and its neutrino are.
"""
from __future__ import annotations

import sys
from collections import Counter
from fractions import Fraction

from physics import config
from physics.data import codata
from physics.math import e8
from physics.modem import kind as P
from physics.modem.stack import still_five as S
from physics.observer.particles import hand_pairing as H
from physics.observer.spacetime import higher as HI
from physics.observer.dictionary import numbers as N
from physics.observer.particles import composites as C
from physics.observer.particles import quark_angle as QA
from physics.tests.targets import expected_failure, run_module

ROOTS = [tuple(int(x) for x in r) for r in e8.ROOTS]
THREE, FOURTH, THREE_LESS_FOURTH = (1, 1, 1, 0), (0, 0, 0, 1), (1, 1, 1, -1)


def _neg(c):
    return tuple(-x for x in c)


def test_the_five_weights_are_light_like_and_four_have_the_links_products() -> None:
    """CRY-1836 (run 2155), rebuilt in the package: for the form -5|P1|^2 + 3|P2|^2 + |P3|^2 on the still space the
    five weights b/15 - w_k (k = 1, 2, 3) and -b/10 +- u2/2 have length 0; the first three and minus the fourth have
    products -1 with each other, the four links' Gram."""
    c = S.weights()
    assert all(S.form(x, x) == 0 for x in c)
    four = [c[0], c[1], c[2], tuple(-x for x in c[3])]
    assert all(S.form(four[i], four[j]) == -1 for i in range(4) for j in range(i))


def test_every_root_lands_on_whole_links_and_the_tick_turns_three_and_reflects_the_fourth() -> None:
    """All 240 roots have whole link coordinates. The tick carries a root's links by g: n_1 -> n_2 -> n_3 -> n_1,
    n_4 -> n_1 + n_2 + n_3 - n_4 (three links turned, the fourth exchanged with the fifth weight)."""
    from physics.machine import tick
    w = tick.tick_matrix()
    for r in ROOTS:
        c = S.links_of(r)
        assert all(x.denominator == 1 for x in c), (r, c)
        moved = S.links_of(tuple(int(x) for x in w @ list(r)))
        assert moved == S.turned(c), (r, c, moved)


def test_the_right_handed_charged_lepton_is_the_sum_of_three_links() -> None:
    """The five right-handed charged leptons (and minus their conjugates) land on n_1 + n_2 + n_3: the three links
    the tick turns, all alike, none of the fourth. In our rest frame that sum has speed^2 1/9, mass over twice the
    energy squared 2/9 and clock 1/2 (higher.link_sum_reading(3)): Koide's phase and squared amplitude (ONE-545)."""
    right = {b for _, b in H.joined_pairs("leptons")}
    assert len(right) == 5 and {S.links_of(b) for b in right} == {THREE}
    assert {S.links_of(tuple(-x for x in b)) for b in right} == {_neg(THREE)}
    assert H.link_speed_squared(THREE) == HI.link_sum_reading(3)["speed squared"] == Fraction(1, 9)
    assert HI.link_sum_reading(3)["mass over twice the energy, squared"] == Fraction(2, 9)
    assert HI.link_sum_reading(3)["clock"] == Fraction(1, 2)


def test_the_left_handed_leptons_are_the_two_light_like_directions_and_the_tick_swaps_them() -> None:
    """The ten charged members of the lepton doublet land on the fourth link n_4, the ten neutral ones on
    n_1 + n_2 + n_3 - n_4: both light-like, and the two light-like directions in the plane of the three-link sum and
    our time (higher.light_like_parts_of_three_links). One tick later each is the other. Their conjugates are the
    negatives. The W lands on +-(n_1 + n_2 + n_3 - 2 n_4), space-like; the twenty neutral ring roots on nothing."""
    left = {a for a, _ in H.joined_pairs("leptons")}
    assert len(left) == 10 and {S.links_of(a) for a in left} == {FOURTH}
    assert {S.links_of(nu) for nu in H.neutral_doublet_roots()} == {THREE_LESS_FOURTH}
    assert S.link_form(FOURTH, FOURTH) == 0 == S.link_form(THREE_LESS_FOURTH, THREE_LESS_FOURTH)
    assert S.turned(FOURTH) == THREE_LESS_FOURTH and S.turned(THREE_LESS_FOURTH) == FOURTH
    census = Counter(S.links_of(r) for r in ROOTS if P.particle(r).colour == (0, 0, 0))
    assert census == {FOURTH: 10, _neg(FOURTH): 10, THREE_LESS_FOURTH: 10, _neg(THREE_LESS_FOURTH): 10,
                      THREE: 5, _neg(THREE): 5, (1, 1, 1, -2): 1, (-1, -1, -1, 2): 1, (0, 0, 0, 0): 20}, census
    assert S.link_form((1, 1, 1, -2), (1, 1, 1, -2)) > 0


def test_colour_is_which_of_the_three_links_and_the_charge_is_counted_on_the_links() -> None:
    """A root has no colour exactly when its first three link coordinates are equal. The electric charge is linear on
    the links: Q = -(x_1 + x_2 + x_3)/3 - x_4 on all 240 roots: a third of a charge on each of the three links, a
    whole one on the fourth. So the right-handed electron's -1 is three thirds, one a link."""
    for r in ROOTS:
        p, c = P.particle(r), S.links_of(r)
        assert (p.colour == (0, 0, 0)) == (c[0] == c[1] == c[2]), (r, c)
        assert p.charge == -(c[0] + c[1] + c[2]) / 3 - c[3], (r, c, p.charge)


def test_a_joined_pair_is_our_time_and_with_its_neutrino_twice_three_links() -> None:
    """On the links a charged lepton's left and right roots add to n_1 + n_2 + n_3 + n_4, the body of all four links,
    at rest (and one tick later, the left root turned, to 2(n_1 + n_2 + n_3) - n_4, speed^2 9/25). With a neutral
    member of the doublet the three add to 2(n_1 + n_2 + n_3): twice the three links, speed^2 1/9, at every tick."""
    for a, b in H.joined_pairs("leptons"):
        pair = tuple(x + y for x, y in zip(S.links_of(a), S.links_of(b)))
        assert pair == (1, 1, 1, 1) and H.link_speed_squared(pair) == 0
        later = tuple(x + y for x, y in zip(S.turned(S.links_of(a)), S.turned(S.links_of(b))))
        assert later == (2, 2, 2, -1) and H.link_speed_squared(later) == Fraction(9, 25)
        for nu in H.neutral_doublet_roots():
            three = tuple(x + y for x, y in zip(pair, S.links_of(nu)))
            assert three == (2, 2, 2, 0) and H.link_speed_squared(three) == Fraction(1, 9)
            assert tuple(x + y for x, y in zip(later, S.turned(S.links_of(nu)))) == (2, 2, 2, 0)


# ------------------------------------------------------------------------------------------------ run 2817
# the whole table, and the day's own time

def test_the_whole_table_of_roots_on_links() -> None:
    """All 240 roots: x_4 = -2 T_3 and x_1 + x_2 + x_3 = 3 (T_3 - Y), the three sharing that sum by colour. By what
    they land on (the first three sorted): 22 rows; nothing is left over."""
    for r in ROOTS:
        p, c = P.particle(r), S.links_of(r)
        assert c[3] == -2 * p.T3 and c[0] + c[1] + c[2] == 3 * (p.T3 - p.Y), (r, c)
    table = S.table()
    assert sum(table.values()) == 240 and len(table) == 22
    by_landing = Counter()
    for (kind, charge, landing), n in table.items():
        by_landing[landing] += n
    assert by_landing[(0, 0, 0, 0)] == 20                      # the neutral ring roots: on no link
    assert by_landing[(0, 0, 1, 0)] == 30 == by_landing[(-1, 0, 0, 0)]      # one of the three links: charge -+1/3
    assert by_landing[(0, 1, 1, 0)] == 15 == by_landing[(-1, -1, 0, 0)]     # two of the three: charge -+2/3
    assert by_landing[(-1, 0, 1, 0)] == 6                      # the gluons: one link less another
    assert by_landing[(1, 1, 1, 0)] == 5 == by_landing[(-1, -1, -1, 0)]     # the right-handed charged leptons
    assert by_landing[(0, 0, 0, 1)] == 10 == by_landing[(1, 1, 1, -1)]      # the left-handed leptons


def test_in_the_days_frame_energy_is_hypercharge_and_momentum_is_weak_isospin() -> None:
    """The day vector, the one direction the tick keeps, lands on 5 (n_1 + n_2 + n_3): the machine's own time is the
    sum of three links, not of four. Read against it a root has time part -Y (on all 240), and a root without colour
    is -Y (n_1 + n_2 + n_3) + T_3 (n_1 + n_2 + n_3 - 2 n_4): its space part is its weak isospin, reversed by every
    tick, its speed |T_3/Y| and its mass squared 6 (Y^2 - T_3^2) = 6 Q (Y - T_3)."""
    assert S.links_of(S.day_vector()) == (5, 5, 5, 0)
    for r in ROOTS:
        p, c = P.particle(r), S.links_of(r)
        f = S.day_frame(c)
        assert f["time"] == -p.Y
        if p.colour == (0, 0, 0):
            assert c == tuple(-p.Y * a + p.T3 * b for a, b in zip((1, 1, 1, 0), (1, 1, 1, -2)))
            assert f["space"] == tuple(p.T3 * b for b in (1, 1, 1, -2))
            assert S.day_frame(S.turned(c))["space"] == tuple(-x for x in f["space"])
            assert f["mass squared"] == 6 * (p.Y ** 2 - p.T3 ** 2) == 6 * p.charge * (p.Y - p.T3)
            if p.Y:
                assert f["speed squared"] == (p.T3 / p.Y) ** 2


def test_in_the_days_frame_the_neutrino_brings_the_pair_to_rest_as_by_the_sides() -> None:
    """Against the day's time the links say what the sides say (ONE-545, ONE-546). The right-handed charged lepton
    is at rest; the left-handed one and the neutrino are light; left plus right moves at a third of light's speed,
    with mass over twice the energy squared 2/9 and clock 1/2, there and back with the tick; with any neutral member
    of the doublet added it is at rest. The sides' speed^2 (D/E)^2 is the same number on the pair, the right hand
    alone and the three."""
    add = lambda *cs: tuple(sum(x) for x in zip(*cs))
    for a, b in H.joined_pairs("leptons"):
        la, lb = S.links_of(a), S.links_of(b)
        assert S.day_frame(lb)["speed squared"] == 0 and S.day_frame(la)["speed squared"] == 1
        pair = S.day_frame(add(la, lb))
        assert (pair["speed squared"], pair["mass over twice the energy, squared"], pair["clock"]) == \
            (Fraction(1, 9), Fraction(2, 9), Fraction(1, 2))
        assert S.day_frame(S.turned(add(la, lb)))["space"] == tuple(-x for x in pair["space"])
        e, d = C.energy_momentum(C.sides(C.vsum((a, b))))
        assert Fraction(d * d, e * e) == pair["speed squared"]
        assert C.energy_momentum(C.sides(b))[1] == 0
        for nu in H.neutral_doublet_roots():
            assert S.day_frame(S.links_of(nu))["speed squared"] == 1
            assert S.day_frame(add(la, lb, S.links_of(nu)))["speed squared"] == 0
            assert C.energy_momentum(C.sides(C.vsum((a, b, nu))))[1] == 0


def _quarks_in_the_days_frame() -> str:
    add = lambda *cs: tuple(sum(x) for x in zip(*cs))
    parts = []
    for sector in ("up", "down"):
        (f,) = {(("speed squared", d["speed squared"]), ("mass squared", d["mass squared"]))
                for d in (S.day_frame(add(S.links_of(a), S.links_of(b))) for a, b in H.joined_pairs(sector))}
        f = dict(f)
        parts.append(f"{sector}: speed^2 {f['speed squared']}, mass^2 {f['mass squared']} against measured "
                     f"r^2/2 = {QA.triple(sector, 'common').r ** 2 / 2:.4f}")
    return ("run 2817: against the day's time a quark's left and right roots of one colour add to a light-like "
            "(up) or space-like (down) sum of links: " + "; ".join(parts))


@expected_failure(_quarks_in_the_days_frame)
def test_target_the_quark_pairs_amplitudes_come_from_the_links_in_the_days_frame() -> None:
    """Target (PDG, the quark masses run to one scale): the clock (E - p)/(E + p) of a quark pair on the links, read
    against the day's time, is the squared amplitude r^2/2 of its sector's wheel, within 3 of its PDG errors, as the
    charged leptons' 1/2 is."""
    add = lambda *cs: tuple(sum(x) for x in zip(*cs))
    for sector in ("up", "down"):
        t = QA.triple(sector, "common")
        for a, b in H.joined_pairs(sector):
            clock = S.day_frame(add(S.links_of(a), S.links_of(b)))["clock"]
            assert clock is not None and abs(float(clock) - t.r ** 2 / 2) <= 3 * t.r * t.r_err, sector


# ------------------------------------------------------------------------------------------------ run 2818
# the nucleons: three quarks, and a fourth frame

def test_the_three_quarks_of_a_nucleon_land_where_a_lepton_does() -> None:
    """Every quark triple the package sends as a proton (900) adds on the links to -n_4, where the left-handed
    positron lands; every neutron's (840) to -(n_1 + n_2 + n_3 - n_4), where the antineutrino lands. The single
    quarks are light-like, space-like or massive; their three together have no colour and are light-like."""
    assert H.nucleon_landings("proton") == {(0, 0, 0, -1): 900}
    assert H.nucleon_landings("neutron") == {(-1, -1, -1, 1): 840}
    for c in ((0, 0, 0, -1), (-1, -1, -1, 1)):
        assert S.link_form(c, c) == 0


def test_a_neutral_fourth_frame_brings_the_proton_to_rest() -> None:
    """Three quarks and one frame more. With an antineutrino as the fourth the proton is -(n_1 + n_2 + n_3): at rest
    against the day's time, charge +1, mass squared 6, the conjugate of where the right-handed electron lands. It is
    the only root without colour and without charge that gives the proton a mass. Against the sum of four links the
    same body moves at a third of light's speed."""
    massive = H.nucleon_with_a_fourth("proton")
    assert set(massive) == {(-1, -1, -1, 1)}
    f = massive[(-1, -1, -1, 1)]
    assert f["landing"] == (-1, -1, -1, 0) and f["charge"] == 1
    assert f["speed squared"] == 0 and f["mass squared"] == 6
    assert H.link_speed_squared(f["landing"]) == Fraction(1, 9)


@expected_failure("run 2818: the neutron's three quarks land on the antineutrino's light-like direction; no root without "
                  "colour and without charge added as a fourth frame gives a mass (the sums are light-like or nothing); "
                  "with a positron's left-handed root it rests, but then carries charge +1")
def test_target_a_neutral_fourth_frame_brings_the_neutron_to_rest() -> None:
    """Target: the neutron is a body at rest without charge (PDG: mass 939.565 MeV, charge 0): its three quarks and
    one neutral frame more are at rest against the day's time, as the proton's are."""
    massive = H.nucleon_with_a_fourth("neutron")
    assert any(f["speed squared"] == 0 and f["charge"] == 0 for f in massive.values())


# ------------------------------------------------------------------------------------------------ run 2819
# the neutron's decay, and the neutron bound to a proton

def test_the_neutron_is_the_resting_proton_and_a_left_handed_electron_leaving_as_light() -> None:
    """Beta decay on the links, n -> p + e + antineutrino: the neutron's three quarks land exactly on the proton's
    three, the antineutrino and the left-handed electron together. The proton with the antineutrino is the body at
    rest against the day's time (run 2818); what is left over is n_4, the left-handed electron, light-like."""
    (n,), (p,) = H.nucleon_landings("neutron"), H.nucleon_landings("proton")
    antineutrino, electron = _neg(THREE_LESS_FOURTH), FOURTH
    assert n == tuple(a + b + c for a, b, c in zip(p, antineutrino, electron))
    rest = tuple(a + b for a, b in zip(p, antineutrino))
    assert S.day_frame(rest)["speed squared"] == 0 and S.day_frame(rest)["mass squared"] == 6
    assert tuple(a - b for a, b in zip(n, rest)) == electron and S.link_form(electron, electron) == 0


def test_a_neutron_bound_to_a_proton_is_at_rest() -> None:
    """The deuteron: the six quarks of a proton and a neutron add to -(n_1 + n_2 + n_3), at rest against the day's
    time with charge +1 and mass squared 6, with no fourth frame added: each is the other's. Two protons or two
    neutrons add to twice a light-like direction and stay light-like."""
    (n,), (p,) = H.nucleon_landings("neutron"), H.nucleon_landings("proton")
    d = tuple(a + b for a, b in zip(p, n))
    assert d == _neg(THREE)
    f = S.day_frame(d)
    assert f["speed squared"] == 0 and f["mass squared"] == 6
    assert -(d[0] + d[1] + d[2]) / 3 - d[3] == 1
    for c in (p, n):
        assert S.link_form(tuple(2 * x for x in c), tuple(2 * x for x in c)) == 0


# ------------------------------------------------------------------------------------------------ run 2820
# baryon number: how a vector is spread over frames

def test_the_three_quarks_of_a_proton_add_to_one_positron_root() -> None:
    """As vectors of E8, not only on the links: every proton's three quark roots add to a left-handed positron's
    root, every neutron's to an antineutrino's root, and every one of the ten of each is reached. Nothing in the sum
    tells the nucleon from the lepton."""
    positrons = {r for r in ROOTS if P.particle(r).colour == (0, 0, 0) and S.links_of(r) == _neg(FOURTH)}
    antineutrinos = {tuple(-x for x in nu) for nu in H.neutral_doublet_roots()}
    assert len(positrons) == 10 == len(antineutrinos)
    assert set(H.nucleon_sums("proton")) == positrons
    assert set(H.nucleon_sums("neutron")) == antineutrinos


def test_baryon_number_is_a_third_for_every_frame_on_a_colour_link() -> None:
    """A frame's count on the three links, x_1 + x_2 + x_3, read in threes: 0 when the three are alike (no colour),
    +1 or -1 otherwise. On every root with a hand it is three times the dictionary's baryon number: a quark's frame
    is a third, an antiquark's minus a third, a lepton's nothing. (The six gluons read 0; the twelve X-like roots,
    which have no hand and change the number, read +-1.)"""
    for r in ROOTS:
        p, t = P.particle(r), S.threes(S.links_of(r))
        assert (t == 0) == (p.colour == (0, 0, 0) or p.kind == (0, 2, 0)), (r, t)
        if p.hand:
            assert N.baryon_number(r) == Fraction(t, 3), (r, t)
    assert Counter(S.threes(S.links_of(r)) for r in ROOTS if P.particle(r).kind == (0, 1, 1)) == {1: 6, -1: 6}


def test_baryon_number_belongs_to_the_brackets_and_not_to_the_vector() -> None:
    """The same vector of E8 in one frame is a positron, baryon number 0; spread over three frames, one a colour
    link, it is a proton, baryon number 1. So the number is no linear reading of the vector: it counts frames. What
    the three frames have and the one has not is their products among themselves, which add to -2 (the lengths 6
    against 2). A proton and a neutron on six frames: 2."""
    for label, sums in (("proton", H.nucleon_sums("proton")), ("neutron", H.nucleon_sums("neutron"))):
        for total, triples in sums.items():
            assert H.baryon_number_of_frames([total]) == 0
            for frames in triples[:3]:
                assert tuple(sum(x) for x in zip(*frames)) == total
                assert H.baryon_number_of_frames(frames) == 1
                assert sum(e8.inner(a, b) for i, a in enumerate(frames) for b in frames[:i]) == -2
    p = next(iter(H.nucleon_sums("proton").values()))[0]
    n = next(iter(H.nucleon_sums("neutron").values()))[0]
    assert H.baryon_number_of_frames(list(p) + list(n)) == 2


# ------------------------------------------------------------------------------------------------ run 2821
# can a proton collapse: which frames may join

def test_two_quarks_of_a_nucleon_join_to_an_antiquark_or_to_one_of_the_twelve() -> None:
    """In every nucleon the three quarks' products are (-1, -1, 0): two pairs can join (their sum is a root), one
    cannot. The join is an antiquark's root, which has a hand, in two cases of three, and one of the twelve X-like
    roots, which has none, in one of three; either then has product -1 with the third quark."""
    for label, pairs in (("proton", 1800), ("neutron", 1680)):
        joins = H.nucleon_joins(label)
        assert sum(joins.values()) == pairs
        assert {k[0] for k in joins} == {(-1, 1, 0), (-2, 1, 1), (0, 1, 1)}
        assert all((hand == 0) == (kind == (0, 1, 1)) for kind, hand in joins)
        assert sum(n for (kind, hand), n in joins.items() if hand == 0) == 300


def test_a_join_of_two_frames_with_a_hand_into_a_frame_with_a_hand_is_half_a_turn_short() -> None:
    """A frame with a hand carries half a turn (the 200 roots with a hand are the matter; the 40 without are what
    passes between). Two halves make a whole or nothing, never a half: so a join of two frames with a hand may only
    be a frame without one. Among all pairs of roots with a hand and product -1, the joins without a hand are exactly
    the 40 roots without a hand, each reached; in a nucleon that leaves only the joins through the twelve."""
    reached = H.joins_without_a_hand()
    assert reached == {r for r in ROOTS if P.particle(r).hand == 0} and len(reached) == 40
    for label in ("proton", "neutron"):
        allowed = {kind for (kind, hand), n in H.nucleon_joins(label).items() if hand == 0}
        assert allowed == {(0, 1, 1)}


def test_target_the_proton_does_not_collapse() -> None:
    """Target (PDG: no proton decay seen; lower bounds on its lifetime far above the universe's age): no chain of
    allowed joins takes the three quarks of a nucleon to one root. Reached since run 2822 by a law put in, not
    derived: joins keep the count of frames on colour links (config `joins_keep`). By the half turn alone 300 protons
    and 300 neutrons collapse through the twelve X-like roots."""
    for label in ("proton", "neutron"):
        assert H.nucleons_that_can_collapse(label) == 0
        with config.override(joins_keep="half turn"):
            assert H.nucleons_that_can_collapse(label) == 300


# ------------------------------------------------------------------------------------------------ run 2822
# what a join keeps: the laws of the brackets

def test_the_law_of_the_brackets_is_one_counted_put_in() -> None:
    """Joins keep the vector (E8's bracket), the half turn (a frame with a hand is half a turn) and, put in as a law
    as charge's conservation is, the count of frames on colour links: baryon number."""
    assert config.get("joins_keep") == "baryon count"
    assert config.setting("joins_keep").kind == "put in"
    assert config.setting("joins_keep").alternatives == ("half turn",)


def test_what_the_law_forbids_is_only_the_twelves_joins_with_two_quarks() -> None:
    """All 6720 pairs of roots with product -1 (their sum a root). The half turn allows 3120. Of those, 360 change
    the count of frames on colour links by one whole baryon, and every one of the 360 has one of the twelve X-like
    roots in it, with two quarks or two antiquarks of the up type. The law forbids those and nothing else: 2760
    joins stay, among them every join of a quark and an antiquark, every join that makes a gluon, the W or a ring
    root, and the twelve's joins of an antiquark with a lepton."""
    census = H.joins_census()
    assert census["pairs"] == 6720 and census["half turn"] == 3120
    assert census["count changed"] == 360 and census["count changed, none of the twelve in it"] == 0
    assert census["allowed"] == 2760
    with config.override(joins_keep="half turn"):
        assert H.joins_census()["allowed"] == 3120
    a, b = next(iter(H.joined_pairs("leptons")))
    quark = next(r for r in ROOTS if P.particle(r).kind == (1, 1, 0))
    anti = tuple(-x for x in quark)
    gluon_partner = next(r for r in ROOTS if P.particle(r).kind == (-1, 1, 0) and e8.inner(quark, r) == -1)
    assert H.join_allowed(quark, gluon_partner)
    assert not H.join_allowed(quark, anti)                    # opposites: not a join into a root (they annihilate)


def test_the_laws_keep_what_nature_keeps_in_the_neutrons_decay() -> None:
    """Falling apart is a join read backwards. The neutron's decay keeps all three: a quark's frame becomes a
    quark's, an electron's and an antineutrino's (the count +1 before and after), through the W (no hand, count 0)."""
    w = next(r for r in ROOTS if S.links_of(r) == (-1, -1, -1, 2))          # the W of charge -1
    electron = next(a for a, _ in H.joined_pairs("leptons"))
    antinu = next(tuple(-x for x in nu) for nu in H.neutral_doublet_roots()
                  if e8.inner(electron, tuple(-x for x in nu)) == -1
                  and tuple(a + b for a, b in zip(electron, tuple(-x for x in nu))) == w)
    assert H.join_allowed(electron, antinu)
    down = next(r for r in ROOTS if P.particle(r).charge == Fraction(-1, 3) and P.particle(r).T3
                and tuple(a - b for a, b in zip(r, w)) in set(ROOTS))
    up = tuple(a - b for a, b in zip(down, w))
    assert P.particle(up).charge == Fraction(2, 3) and H.join_allowed(up, w)
    assert S.threes(S.links_of(down)) == S.threes(S.links_of(up)) + S.threes(S.links_of(w))


# ------------------------------------------------------------------------------------------------ run 2823
# the hydrogen atom as frames on the stack

def test_a_proton_and_a_left_handed_electron_leave_the_links() -> None:
    """The proton's three quarks and a left-handed electron land on no link (neutral, no colour): all that is left
    lies in the ring. As a vector of E8 it is nothing (the two on the same pair of ring places, 10 of 100), a neutral
    ring root that moves one ring place to another (sharing one place, 60), or of length^2 4 (no place shared, 30).
    By the sides it never moves."""
    census = H.hydrogen_census("left")
    assert {k[2] for k in census} == {(0, 0, 0, 0)} and {k[3][1] for k in census} == {0}
    assert {(k[0], k[1]): n for k, n in census.items()} == {((-2,), 0): 10, ((-1,), 2): 60, ((0,), 4): 30}


def test_a_proton_and_a_right_handed_electron_are_a_neutrino() -> None:
    """With the right-handed electron the proton lands on n_1 + n_2 + n_3 - n_4, where the neutrino lands, and in 30
    of the 50 cases the four frames add to a neutrino's root of E8: electron capture's shape."""
    census = H.hydrogen_census("right")
    assert {k[2] for k in census} == {THREE_LESS_FOURTH}
    assert {(k[0], k[1]): n for k, n in census.items()} == {((-1,), 2): 30, ((0,), 4): 20}
    neutrinos = set(H.neutral_doublet_roots())
    assert all(v in neutrinos for v in H.hydrogen_vectors("right") if e8.inner(v, v) == 2)


def test_the_proton_with_both_roots_of_an_electron_is_at_rest_by_both_readings_and_charged() -> None:
    """Corrected in run 2824: this is not the atom. A charged lepton's left and right roots each carry charge -1, so
    the proton with both has charge -1 (the neutral atom is the proton with one of them, the two tests above).
    The proton with a charged lepton's left and right roots, five frames: on the links n_1 + n_2 + n_3, at rest
    against the day's time; by the sides momentum 0. Its energy by the sides (and so its mass, at rest) is
    42 + 12 (<p, a> + <p, b>): 42 = 27 + 15, the electron pair's and the proton's own, when nothing is shared; each
    unit of product with the proton takes 12 off: 30, 18, and 6 when the proton is the left root's opposite."""
    census = H.hydrogen_census("pair")
    assert {k[2] for k in census} == {THREE} and {k[3][1] for k in census} == {0}
    assert S.day_frame(THREE)["speed squared"] == 0
    assert -Fraction(sum(THREE[:3]), 3) - THREE[3] == -1
    for (products, norm, landing, (energy, momentum)), n in census.items():
        assert energy == 42 + 12 * sum(products)
    by_energy = Counter()
    for k, n in census.items():
        by_energy[k[3][0]] += n
    assert by_energy == {42: 60, 30: 90, 18: 120, 6: 30}


def _hydrogen_scale() -> str:
    alpha = codata.value("fine-structure constant")[0]
    return (f"run 2823: on the stack a shared ring place lowers hydrogen's energy by 12 of the free 42, the electron "
            f"pair's own being 27: 12/27 = 0.444, against alpha^2/2 = {alpha ** 2 / 2:.3e} (CODATA): the stack's steps "
            f"are whole products of roots, of the size of the masses themselves, not the atom's binding")


@expected_failure(_hydrogen_scale)
def test_target_hydrogens_binding_over_the_electrons_mass_is_half_alpha_squared() -> None:
    """Target (CODATA: the Rydberg energy over the electron's rest energy is alpha^2/2): the least step by which
    hydrogen's energy on the stack falls below the free proton's and electron's, over the electron pair's own
    energy, is alpha^2/2 within a part in a thousand."""
    alpha = codata.value("fine-structure constant")[0]
    energies = sorted({k[3][0] for k in H.hydrogen_census("pair")})
    step = energies[-1] - energies[-2]
    (pair,) = {C.energy_momentum(C.sides(C.vsum((a, b))))[0] for a, b in H.joined_pairs("leptons")}
    assert abs(step / pair - alpha ** 2 / 2) <= 1e-3 * alpha ** 2 / 2


# ------------------------------------------------------------------------------------------------ run 2824
# frames of light between the proton and the electron

def test_the_links_have_one_neutral_frame_of_light_and_one_charged() -> None:
    """A frame of light is a lone frame along a light-like direction of the links (CRY-1705). Without colour
    (x_1 = x_2 = x_3) there are two such directions: n_4, which carries charge -1 (where the left-handed electron
    lands), and n_1 + n_2 + n_3 - n_4, which carries none (where the neutrino lands). A Cartan direction of E8, the
    photon's label (CRY-1932), is no root and adds nothing to a sum of roots."""
    assert S.light_like_without_colour() == (FOURTH, THREE_LESS_FOURTH)
    charge = lambda c: -Fraction(c[0] + c[1] + c[2], 3) - c[3]
    assert charge(FOURTH) == -1 and charge(THREE_LESS_FOURTH) == 0
    assert S.NEUTRAL_LIGHT == THREE_LESS_FOURTH


def test_the_neutral_atom_on_the_links_is_nothing_or_neutral_light_whatever_light_is_between() -> None:
    """The neutral atom is the proton with one electron root. With the left-handed one it lands on no link; with the
    right-handed one on n_1 + n_2 + n_3 - n_4, the neutral frame of light itself. Any number of frames of neutral
    light beside it leaves a multiple of that one direction: light-like, no charge, no mass. So the links, which read
    hypercharge, weak isospin and colour, hold no mass and no scale for the neutral atom."""
    for hand, base in (("left", (0, 0, 0, 0)), ("right", THREE_LESS_FOURTH)):
        assert {k[2] for k in H.hydrogen_census(hand)} == {base}
        for c in range(-2, 5):
            f = H.atom_with_light(hand, c)
            assert f["charge"] == 0 and f["mass squared"] == 0
            assert f["landing"] == tuple(x + c * y for x, y in zip(base, S.NEUTRAL_LIGHT))


def test_frames_of_neutral_light_on_the_charged_body_make_a_ladder() -> None:
    """The proton with both roots of an electron (charge -1, n_1 + n_2 + n_3, mass^2 6) and c frames of neutral
    light: mass^2 = 6 + 6 c (CRY-1705's recoil relation), speed against the day's time c/(c + 2), charge -1. One
    frame: speed 1/3, 2/9 and 1/2, the charged lepton pair's numbers (ONE-550). A charged frame along n_4 gives
    n_1 + n_2 + n_3 + n_4, where the lepton pair lands with no proton: the proton is minus one frame along n_4."""
    for c in range(0, 6):
        f = H.atom_with_light("pair", c)
        assert f["mass squared"] == 6 + 6 * c and f["speed squared"] == Fraction(c, c + 2) ** 2 and f["charge"] == -1
    one = H.atom_with_light("pair", 1)
    assert (one["mass over twice the energy, squared"], one["clock"]) == (Fraction(2, 9), Fraction(1, 2))
    (p,) = H.nucleon_landings("proton")
    assert p == _neg(FOURTH)


# ------------------------------------------------------------------------------------------------ run 2825
# the forces as what the tick changes in a frame

W_PLACE = (1, 1, 1, -2)


def test_the_ticks_change_of_a_frame_is_a_turn_of_colour_and_a_flip_of_the_weak_side() -> None:
    """One tick changes a frame's links by (x_3 - x_1, x_1 - x_2, x_2 - x_3, 0) + x_4 (1, 1, 1, -2): a sum of
    gluon places (one colour link less another), nothing exactly when the frame has no colour, and x_4 = -2 T_3 times
    the W's place, nothing exactly when it has no weak isospin. The two parts are at right angles. Checked against
    the tick itself on all 240 roots."""
    from physics.machine import tick
    w = tick.tick_matrix()
    for r in ROOTS:
        p, c = P.particle(r), S.links_of(r)
        moved = S.links_of(tuple(int(x) for x in w @ list(r)))
        colour, weak = S.colour_turn(c), S.weak_flip(c)
        assert tuple(a - b for a, b in zip(moved, c)) == tuple(a + weak * b for a, b in zip(colour, W_PLACE))
        assert (not any(colour)) == (c[0] == c[1] == c[2]) and sum(colour) == 0 and colour[3] == 0
        assert weak == -2 * p.T3
        assert S.link_form(colour, W_PLACE) == 0


def test_which_force_a_frame_feels_each_tick() -> None:
    """By kind: right-handed quarks (90) and gluons turn in colour only, a quark by exactly one gluon's place;
    left-handed leptons (40) and the W flip on the weak side only; left-handed quarks (60) and the twelve do both;
    the right-handed charged leptons (10) and the twenty neutral ring roots change on no link. Hypercharge, the part
    along the day's time, is not changed by any tick: the tick has no carrier for it."""
    census = Counter()
    gluon_places = {S.links_of(r) for r in ROOTS if P.particle(r).kind == (0, 2, 0)}
    for r in ROOTS:
        p, c = P.particle(r), S.links_of(r)
        colour, weak = any(S.colour_turn(c)), S.weak_flip(c) != 0
        census[colour, weak] += 1
        if p.hand and p.T3 == 0 and p.colour != (0, 0, 0):
            assert S.colour_turn(c) in gluon_places
        assert S.day_frame(S.turned(c))["time"] == S.day_frame(c)["time"]
    assert census == {(True, False): 96, (False, True): 42, (True, True): 72, (False, False): 30}


def test_a_nucleons_turning_is_closed_and_an_electrons_is_not_there() -> None:
    """The three quarks of a nucleon turn in colour every tick and the three turns add to nothing: the turning
    stays inside the bracket. Its size, the sum of the changes' lengths^2 by the links' form (a gluon's place 2, the
    W's place 6 a unit of x_4^2), is 12 or 24 a tick for a proton; a charged lepton's two frames change by 6 (the
    left-handed one's flip; the right-handed one by nothing)."""
    sizes = H.turning_a_tick("proton")
    assert set(sizes) == {12, 24} and sum(sizes.values()) == 900
    for total, triples in H.nucleon_sums("proton").items():
        turns = [S.colour_turn(S.links_of(q)) for q in triples[0]]
        assert tuple(sum(x) for x in zip(*turns)) == (0, 0, 0, 0)
    for a, b in H.joined_pairs("leptons"):
        assert S.change_size(S.links_of(a)) == 6 and S.change_size(S.links_of(b)) == 0


def _turning_ratio() -> str:
    ratio = codata.value("proton-electron mass ratio")[0]
    return (f"run 2825: the turning of a proton's three frames is 12 or 24 a tick, of an electron's two frames 6: a "
            f"ratio of 2 or 4 against the measured {ratio:.2f} (CODATA)")


@expected_failure(_turning_ratio)
def test_target_the_turning_of_a_proton_over_an_electrons_is_their_mass_ratio() -> None:
    """Target (CODATA: the proton-electron mass ratio): the size of what a tick changes in a proton's frames over
    what it changes in an electron's is the mass ratio, within a part in a thousand."""
    ratio = codata.value("proton-electron mass ratio")[0]
    assert all(abs(size / 6 - ratio) <= 1e-3 * ratio for size in H.turning_a_tick("proton"))


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
