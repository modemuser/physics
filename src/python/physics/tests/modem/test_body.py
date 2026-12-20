"""A body of four chronons (run 2786): four different chronons, one per frame of the 4 x 30, each projected on its own,
put together at the modem on E12's four links.

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that
   asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

The owner's picture (7 Dec): "We have 4 times 30 ticks in a frame. So we feed 4 different chi to the [machine], and for
each we calculate projection. We put them together at the [modem] ... The [machine] sees no position." His definition
(25 Nov): a single chronon that meets nothing is light, it travels and does not tick; two or more that keep meeting are a
body, and it ticks. Built literally (modem.body):

    projection     f(a) = sum_(t<30) g_t(a) = <a, b>                    one chronon, its own frame, no place in it
    the body       d = (f(a_1), f(a_2), f(a_3), f(a_4))                  on E12's four null links n_i
    E12's form     Q(d) = |d|^2 - (sum d)^2 = |x|^2 - (3/4) T^2,  T = sum d,  x = d . SPACE2 / 2
    rest mass      m^2 = -Q(d) = 2 sum_(i<k) f_i f_k

The targets:
  B1  four chronons, four projections, one four-vector on the links (one calculation per chronon);
  B2  light, one chronon and three empty frames, is null and moves at c (Einstein 1905: light's speed is c);
  B3  a body, four chronons that keep meeting (the meeting by demodulation), is time-like, m^2 > 0, below c;
  B4  the same Weyl element of E8 on all four changes the four-vector by a map that keeps E12's form: rest mass is
      Lorentz invariant;
  B5  Newton's first law: a free body's place advances steadily, by the same step every day, at a speed below 1;
  B6  m_p / m_e = 1836.152673426 (CODATA 2022, physics.data.codata) from the bodies the dictionary names;
  B7  the census of all quadruples of distinct roots: which keep meeting, and how they sort into time-like, null,
      space-like.

Run: python -m physics.tests.modem.test_body
"""
from __future__ import annotations

import itertools
import math
import sys
from fractions import Fraction

import numpy as np

from physics.data import codata
from physics.math import e8
from physics.machine import chronon
from physics.machine.tick import DAY
from physics.modem import body as B
from physics.modem import readout
from physics.modem.day_sums import day_sum
from physics.modem.demodulation import meeting as D
from physics.modem.stack import frame as F
from physics.tests.targets import expected_failure, run_module

PINS = tuple(range(0, len(e8.ROOTS), 12))          # twenty roots, every twelfth: a fixed set of quadruples (4845)


def _pinned_quadruples() -> list[tuple[e8.Root, ...]]:
    return [tuple(e8.ROOTS[i] for i in q) for q in itertools.combinations(PINS, 4)]


def _pinned_bodies() -> list[tuple[e8.Root, ...]]:
    return [tuple(e8.ROOTS[i] for i in row) for row in B.body_indices(PINS)]


# ================================================================================================ B1: four projections


def test_target_four_chronons_give_one_four_vector_of_four_projections() -> None:
    """B1. Each frame's projection reads one chronon only (its day sum, the signed bits added over its own 30 ticks), and
    the four, put together at the modem, are the body's four-vector on E12's four links; its form there is E12's
    (the links' Gram, modem.stack.frame.on_links), the same as Q(d) = |d|^2 - (sum d)^2 = |x|^2 - (3/4) T^2."""
    for q in _pinned_quadruples()[::7]:
        d = B.four_vector(q)
        assert d == tuple(sum(readout.bits(a)) for a in q) == tuple(day_sum(a) for a in q)
        assert B.form(d) == F.interval(d)                      # E12's links' Gram
        T, x2 = B.time_and_space(d)
        assert 4 * B.form(d) == int(x2 @ x2) - 3 * T * T       # |x|^2 - (3/4) T^2, x2 = 2 x
        assert B.mass_squared(d) == 2 * sum(d[i] * d[k] for i in range(4) for k in range(i + 1, 4))
    assert B.four_vector((e8.ROOTS[0], None, None, None))[1:] == (0, 0, 0)   # an empty frame projects nothing


# ================================================================================================ B2: light at c


def test_target_light_is_null_and_moves_at_c() -> None:
    """B2 (Einstein 1905). One chronon in one frame, the other three empty: it meets nothing, its four-vector is null in
    E12's form for every root that shows on its link at all (f != 0), and its speed is exactly 1, whichever frame
    holds it."""
    seen = 0
    for a in e8.ROOTS:
        for k in range(4):
            q = [None] * 4
            q[k] = a
            d = B.four_vector(q)
            if not any(d):
                continue
            seen += 1
            assert not B.keeps_meeting(q)
            assert B.kind(d) == "null"
            assert B.speed_squared(d) == 1
    assert seen > 0


# ================================================================================================ B3: bodies below c


def test_the_meeting_is_demodulation_and_keeps_every_day() -> None:
    """A pair meets when the modem's demodulation of its joined day g(a) + g(b) has an outcome other than the pair (the
    meeting can rewrite it): exactly when <a, b> <= 0. The four tick together, so their products, and with them every
    meeting, are the same at every tick: a quadruple that meets once a day meets every day."""
    for i in PINS:
        for j in PINS:
            if i >= j:
                continue
            a, b = e8.ROOTS[i], e8.ROOTS[j]
            outs = D.meet(a, b, sizes=(2,))[2]
            assert B.meets(a, b) == (len(outs) > 1) == (e8.inner(a, b) <= 0)
    for q in _pinned_quadruples()[::31]:
        x = list(q)
        for _ in range(DAY):
            x = [chronon.step(a) for a in x]
            assert B.keeps_meeting(x) == B.keeps_meeting(q)
            assert B.four_vector(x) == B.four_vector(q)


@expected_failure(lambda: "of the {count} quadruples of distinct roots that keep meeting, {time-like} are time-like, "
                  "{space-like} space-like, {null} null and {zero} nothing (modem.body.census, run 2786)".format(
                      **B.census()["body"]))
def test_target_bodies_are_time_like_and_move_below_c() -> None:
    """B3. Every body, four chronons that keep meeting, reads time-like in E12's form, m^2 > 0, so it moves below c.
    Asked of every quadruple of distinct roots (the census)."""
    c = B.census()["body"]
    assert c["time-like"] == c["count"]


def test_a_body_of_one_sign_is_time_like() -> None:
    """Where every frame shows a day sum of one sign and at least two show any, m^2 = 2 sum f_i f_k > 0: time-like,
    below c (algebra, checked on the pinned bodies)."""
    for q in _pinned_bodies():
        d = B.four_vector(q)
        if sum(1 for f in d if f) >= 2 and (all(f >= 0 for f in d) or all(f <= 0 for f in d)):
            assert B.kind(d) == "time-like" and B.speed_squared(d) < 1


# ================================================================================================ B4: covariance


@expected_failure("a Weyl element u of E8 acting on all four chronons changes their day sums to <a_i, u^-1 b>: none of "
                  "the nine reflections s_0 .. s_8 keeps every body's m^2; of the 120 reflections only the 14 in the "
                  "28 roots of day sum nought do (they keep every day sum), and -1 negates d (run 2786). E8's Weyl "
                  "group gives no boost; the frames' S4 is a finite invariance only.")
def test_target_the_same_weyl_element_on_all_four_keeps_the_rest_mass() -> None:
    """B4 (Lorentz invariance of rest mass). For each of E8's nine reflections s_0 .. s_8 acting on all four chronons
    of a body, m^2 is kept (asked of the pinned bodies)."""
    bodies = B.body_indices(PINS)
    for s in e8.S:
        assert B.form_kept(s, bodies)


def test_what_keeps_the_four_vector() -> None:
    """What does keep it: a reflection in a root of day sum nought keeps every day sum (u b = b), -1 (in E8's Weyl
    group) negates d; both keep m^2 on every body. The reflections that keep every pinned body's m^2 are exactly the
    ones in roots of day sum nought. Exchanging which chronon sits in which frame (S4, the symmetries of the
    tetrahedron of links) keeps m^2 and |x|; the four-vector read through weyl_image is the vectorized one."""
    bodies = B.body_indices(PINS)
    keeping = {i for i, r in enumerate(e8.ROOTS) if B.form_kept(e8.reflection(r), bodies)}
    assert keeping == {i for i, r in enumerate(e8.ROOTS) if day_sum(r) == 0}
    for i in keeping:
        assert (B.day_sums_under(e8.reflection(e8.ROOTS[i])) == B.day_sums_under(np.eye(8, dtype=np.int64))).all()
    minus = -np.eye(len(e8.THETA), dtype=np.int64)
    assert (B.day_sums_under(minus) == -B.day_sums_under(np.eye(8, dtype=np.int64))).all()
    for row in bodies[::97]:
        q = tuple(e8.ROOTS[i] for i in row)
        d = B.four_vector(q)
        for s in e8.S[:3]:
            assert B.four_vector(B.weyl_image(s, q)) == tuple(int(x) for x in B.day_sums_under(s)[row])
        x2d = B.time_and_space(d)[1]
        for p in itertools.permutations(range(4)):
            e = tuple(d[i] for i in p)
            x2e = B.time_and_space(e)[1]
            assert B.mass_squared(e) == B.mass_squared(d) and int(x2e @ x2e) == int(x2d @ x2d)


# ================================================================================================ B5: Newton's first law


def test_target_newtons_first_law_a_free_body_moves_steadily_below_c() -> None:
    """B5 (Newton 1687, first law). The four frames encode a place: after n days the body is at n (T, x). Read over any
    thirty consecutive ticks (the day may start at any tick), each frame's projection is the same, so the step is the
    same every day; a body at rest (x = 0, all four day sums equal) stays at rest, a moving one advances by its velocity
    v = |x| / ((sqrt 3/2) T), below 1 for every time-like body."""
    for q in _pinned_bodies()[::11]:
        d = B.four_vector(q)
        for s in (0, 7, 29):
            assert tuple(sum(readout.bits(a)[(s + t) % DAY] for t in range(DAY)) for a in q) == d
        for n in (1, 2, 5):
            T, x2 = B.place(q, n)
            T1, x21 = B.time_and_space(d)
            assert T == n * T1 and (x2 == n * x21).all()
        if B.kind(d) == "time-like" and sum(d) != 0:
            assert B.speed_squared(d) < 1
        if len(set(d)) == 1:
            assert not B.time_and_space(d)[1].any()


# ================================================================================================ B6: proton and electron


def _named_bodies() -> tuple[tuple, tuple]:
    from physics.observer import dictionary as L
    proton = tuple(L.roots(L.HADRON["proton"])) + (None,)
    e_left, e_right = L.fermion_roots("e", 1)[0], L.fermion_roots("e", -1)[0]
    electron = (e_left, e_right, None, None)
    return proton, electron


@expected_failure(lambda: "the dictionary's proton (u u d, one frame empty) reads m^2 = {p} and its electron (left "
                  "and right, two frames empty) m^2 = {e}: a ratio of masses {r}; no body of four reaches more than "
                  "{best} (largest over least positive m^2, square-rooted), against 1836.15 (run 2786)".format(
                      p=B.mass_squared(B.four_vector(_named_bodies()[0])),
                      e=B.mass_squared(B.four_vector(_named_bodies()[1])),
                      r=_ratio_named(), best=round(B.largest_mass_ratio(), 2)))
def test_target_the_proton_to_electron_mass_ratio() -> None:
    """B6. m_p / m_e (CODATA 2022) from the bodies' rest masses, m = sqrt(m^2) in E12's form, for the proton and the
    electron the dictionary names, within CODATA's standard uncertainty."""
    ratio, err, _ = codata.value("proton-electron mass ratio")
    assert abs(_ratio_named() - ratio) <= err


def _ratio_named() -> float:
    p, e = (B.mass_squared(B.four_vector(x)) for x in _named_bodies())
    return math.sqrt(p / e) if p > 0 and e > 0 else float("nan")


# ================================================================================================ B7: the census


def test_the_census_of_four_chronons() -> None:
    """B7. Every unordered quadruple of distinct roots, C(240, 4) of them: how many keep meeting (the meeting graph on
    the four connected; and the stricter reading, all six pairs meet), and how each sort falls in E12's form. The kinds
    of every set add up, and every kind's count is the count of quadruples whose four-vector has that kind."""
    c = B.census()
    assert c["all"]["count"] == math.comb(len(e8.ROOTS), 4)
    for part in ("all", "body", "all six meet", "apart"):
        assert sum(c[part][k] for k in ("time-like", "null", "space-like", "zero")) == c[part]["count"]
    assert c["body"]["count"] + c["apart"]["count"] == c["all"]["count"]
    assert c["all six meet"]["count"] <= c["body"]["count"]
    # the census's fast count agrees with the quadruples read one by one, on the pinned twenty roots
    small = B.census(PINS)
    by_hand: dict[str, dict[str, int]] = {p: {"count": 0, "time-like": 0, "null": 0, "space-like": 0, "zero": 0}
                                          for p in ("all", "body", "all six meet", "apart")}
    for q in _pinned_quadruples():
        k = B.kind(B.four_vector(q))
        parts = ["all", "body" if B.keeps_meeting(q) else "apart"]
        if all(B.meets(a, b) for a, b in itertools.combinations(q, 2)):
            parts.append("all six meet")
        for p in parts:
            by_hand[p]["count"] += 1
            by_hand[p][k] += 1
    assert {p: dict(v) for p, v in small.items() if p in by_hand} == by_hand


# ================================================================================================ run 2788: travelling together
#
# The owner's 25 Nov words: "two or more chronons that keep meeting are a body". Run 2786 read "meeting" as
# demodulation's (<a, b> <= 0) and found the more the four meet, the more space-like they read. Run 2788 tries the
# readings in which a body is four chronons that TRAVEL TOGETHER (modem.body.READINGS):
#   joined      every four distinct chronons, the meeting read as their joining into one d at the modem;
#   connected   run 2786's: the demodulation meeting graph on the four connected;
#   never meet  all six products <a_i, a_k> = +1: no pair is ever rewritten by demodulation;
#   not negative  all six products >= 0;
#   one sign    the day sums share a sign (none opposite), at least two of them showing;
#   co-moving   the four chronons' own frames (modem.stack.frame, f(C4^i a)) lie on one ray: one velocity.
# Targets for each: R1 every body is time-like (moves below c); R2 the dictionary's electron, proton and neutron are
# bodies of it and read time-like. And, whatever the reading: m_n - m_p > 0 (R4; R3, m_p / m_e, is B6 above).


def _named_three() -> dict[str, tuple]:
    from physics.observer import dictionary as L
    proton, electron = _named_bodies()
    neutron = tuple(L.roots(L.HADRON["neutron"])) + (None,)
    return {"proton": proton, "neutron": neutron, "electron": electron}


def _reading_report(reading: str) -> str:
    c = B.reading_census(reading)
    named = []
    for name, q in _named_three().items():
        d = B.four_vector(q)
        named.append(f"{name} d = {d}, m^2 = {B.mass_squared(d)}, "
                     f"{'a body' if B.travels_together(q, reading) else 'not a body'}")
    return (f"reading '{reading}': of {c['count']:,} bodies {c['time-like']:,} time-like, {c['space-like']:,} "
            f"space-like, {c['null']:,} null, {c['zero']:,} nothing; " + "; ".join(named) + " (run 2788)")


def _every_body_time_like_and_the_named_are_bodies(reading: str) -> None:
    c = B.reading_census(reading)
    assert c["count"] > 0 and c["time-like"] == c["count"]
    for q in _named_three().values():
        assert B.travels_together(q, reading) and B.kind(B.four_vector(q)) == "time-like"


@expected_failure(lambda: _reading_report("joined"))
def test_target_four_joined_at_the_modem_are_time_like_bodies() -> None:
    """R1, R2 read 'joined': 'keep meeting' is the four's meeting AT THE MODEM, their joining into one d; then every
    four distinct chronons are a body, and every one is time-like; the dictionary's electron, proton and neutron are
    bodies and time-like."""
    _every_body_time_like_and_the_named_are_bodies("joined")


@expected_failure(lambda: _reading_report("never meet"))
def test_target_four_that_never_meet_are_time_like_bodies() -> None:
    """R1, R2 read 'never meet': a body is four chronons no pair of which demodulation rewrites (all six products +1);
    every such four is time-like, and the electron, proton and neutron are such bodies."""
    _every_body_time_like_and_the_named_are_bodies("never meet")


@expected_failure(lambda: _reading_report("not negative"))
def test_target_four_whose_products_are_not_negative_are_time_like_bodies() -> None:
    """R1, R2 read 'not negative': all six products >= 0; every such four is time-like, and the electron, proton and
    neutron are such bodies."""
    _every_body_time_like_and_the_named_are_bodies("not negative")


def test_target_four_of_one_sign_are_time_like_bodies() -> None:
    """R1, R2 read 'one sign': a body is four chronons whose day sums share a sign, at least two showing; every such
    four is time-like (m^2 = 2 sum f_i f_k > 0), and the electron, proton and neutron are such bodies."""
    _every_body_time_like_and_the_named_are_bodies("one sign")


def test_target_four_that_move_together_are_time_like() -> None:
    """R1 read 'co-moving': a body is four chronons whose own frames (f(C4^i a), i = 0..3, modem.stack.frame) lie on
    one ray, one velocity read from four frames; every such four is time-like, so it moves below c."""
    c = B.reading_census("co-moving")
    assert c["count"] > 0 and c["time-like"] == c["count"]


@expected_failure(lambda: _reading_report("co-moving"))
def test_target_the_named_particles_move_together() -> None:
    """R2 read 'co-moving': the dictionary's electron (left and right), proton (u u d) and neutron (u d d) are bodies
    whose chronons' own frames lie on one ray, and read time-like."""
    for q in _named_three().values():
        assert B.travels_together(q, "co-moving") and B.kind(B.four_vector(q)) == "time-like"


def test_four_that_move_together_share_a_sign() -> None:
    """Why 'co-moving' bodies are time-like: own frames on one ray, frame(a_i) = t_i v with t_i > 0, give day sums
    f(a_i) = t_i v_0 of one sign, none nought (v_0 = 0 would leave the four with nothing; the census finds none): every
    co-moving body is a 'one sign' body. Checked on every co-moving body's four-vector and on the pinned quadruples."""
    for d in B.reading_census("co-moving")["time-like vectors"]:
        assert min(d) >= 1
    for q in _pinned_quadruples():
        if B.travels_together(q, "co-moving"):
            assert B.travels_together(q, "one sign")


def _neutron_minus_proton() -> int:
    n, p = (B.mass_squared(B.four_vector(_named_three()[k])) for k in ("neutron", "proton"))
    return n - p


@expected_failure(lambda: "the dictionary's neutron (u d d, one frame empty) reads d = {n}, its proton d = {p}: "
                  "m_n^2 - m_p^2 = {diff}, in every reading (run 2788)".format(
                      n=B.four_vector(_named_three()["neutron"]), p=B.four_vector(_named_three()["proton"]),
                      diff=_neutron_minus_proton()))
def test_target_the_neutron_is_heavier_than_the_proton() -> None:
    """R4. m_n - m_p > 0 (CODATA 2022: m_n / m_p = 1.00137841946, physics.data.codata), from the rest masses of the
    neutron and the proton the dictionary names, read as bodies of four."""
    assert codata.value("neutron-proton mass ratio")[0] > 1
    assert _neutron_minus_proton() > 0


def test_the_readings_count_what_they_say() -> None:
    """Every reading's census adds up, its fast count agrees with the quadruples read one by one on the pinned twenty
    roots, and 'joined' and 'connected' are run 2786's 'all' and 'body' rows. 'one sign' bodies are time-like by algebra."""
    whole = B.census()
    assert dict(B.reading_census("joined"))["count"] == whole["all"]["count"]
    assert B.reading_census("connected")["time-like"] == whole["body"]["time-like"]
    for reading in B.READINGS:
        c = B.reading_census(reading)
        assert sum(c[k] for k in ("time-like", "null", "space-like", "zero")) == c["count"]
        small = B.reading_census(reading, PINS[:14])
        by_hand = {"count": 0, "time-like": 0, "null": 0, "space-like": 0, "zero": 0}
        for q in itertools.combinations([e8.ROOTS[i] for i in PINS[:14]], 4):
            if B.travels_together(q, reading):
                by_hand["count"] += 1
                by_hand[B.kind(B.four_vector(q))] += 1
        assert {k: small[k] for k in by_hand} == by_hand, reading


def test_tick_orbit_reduction_matches_direct_census() -> None:
    """Guard: the 30-tick group <w> partitions the 240 roots into orbits of lengths dividing 30, preserving day sums and
    Gram inner products. On both uniform-length orbits (two 30-orbits = 60 roots) and mixed-length orbits (40 roots),
    the orbit-reduced censuses match the direct loops identically."""
    orbits = B._tick_orbits()
    assert all(DAY % len(o) == 0 for o in orbits)
    assert sorted(i for o in orbits for i in o) == list(range(len(e8.ROOTS)))
    assert len(orbits[0]) == len(orbits[1]) == DAY
    f_all, M_all = B._roots_data()
    for o in orbits:
        assert len({int(f_all[i]) for i in o}) == 1
    for o1 in orbits:
        for o2 in orbits:
            for d in range(DAY):
                assert len({bool(M_all[o1[t % len(o1)], o2[(t + d) % len(o2)]]) for t in range(DAY)}) == 1
    for oids in ((0, 1), tuple(i for i, o in enumerate(orbits) if len(o) in (15, 10))[:3]):
        sub = tuple(sorted(i for oid in oids for i in orbits[oid]))
        assert B._census_by_orbits(oids) == B._census_direct(sub), oids
        assert B._readings_census_by_orbits(oids) == B._readings_census_direct(sub), oids


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
