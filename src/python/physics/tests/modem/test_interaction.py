"""How bodies were created, and how they interact now (run 2789): one meeting, closeness its dial.

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that
   asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

The owner, 18 Dec: "at creation, chronons were also interacting, but on some other level where they ... could get so
close ... that they actually create a body. And now the same thing happens, but the chronons don't get so close, so
they don't form bodies without forming an antibody."

Closeness in the package (modem.interaction): a chronon a of frame i sits at E12 = E8 + four null links as the root
r = (a, f(a) n_i), f(a) = <a, b> its day sum (run 2786's projection, kept beside its E8 part). Two chronons in
different frames have the product <r, r'> = <a, a'> - f(a) f(a'); closeness is minus it. Two lights (E8 part nought)
have closeness s/2, s the meeting's invariant energy squared on the links.

The targets:
  I1  creation needs closeness: k chronons that all meet (every product -1, the sum a root: fusion) have Gram 3I - J
      and a sum of norm k(3 - k); four of them have a time-like sum. None inside E8 (definite), none at E9
      (semidefinite); E10 is the first level that holds them (CRY-1619). In the placement by day sums every
      all-meeting four reads time-like on the links: a body.
  I2  creation in pairs (Dirac 1931; Anderson 1933): a body is created with its antibody, every charge kept (electric
      charge, baryon and lepton number); Breit and Wheeler (1934): two lights make the pair only when
      s >= (2 m c^2)^2.
  I3  creation stops as the universe cools: tests/observer/spacetime/test_pair_freeze_out.py.
  I4  interaction without creation, now: the meeting rewrites the chronons between two bodies, keeps each body's
      charges and its own time T, changes its momentum: Compton (1923) Delta lambda = (h / m_e c)(1 - cos theta);
      Thomson's sigma_T = (8 pi / 3) r_e^2 (CODATA 2022); Rutherford (1911) d sigma / d Omega ~ 1 / sin^4(theta/2).
  I5  the one rule: one meeting rule, closeness its only dial, gives creation (close) and interaction (far).

Run: python -m physics.tests.modem.test_interaction
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

from physics.data import codata
from physics.math import alphabet, e8
from physics.math.e8 import en
from physics.tests.targets import expected_failure, run_module


def _I():
    from physics.modem import interaction  # type: ignore[attr-defined]
    return interaction


# ================================================================================================ I1 creation needs closeness


def test_chronons_that_all_meet_have_gram_three_minus_j() -> None:
    """k roots with every product -1: Gram 3I - J, eigenvalues 3 (k - 1 times) and 3 - k, the sum's norm k(3 - k):
    two make a root, three a null sum, four a time-like one (CRY-1619)."""
    I = _I()
    for k in range(1, 7):
        G = I.all_meet_gram(k)
        assert all(G[i][j] == (2 if i == j else -1) for i in range(k) for j in range(k))
        assert I.all_meet_sum_norm(k) == k * (3 - k)
    assert [I.all_meet_sum_norm(k) for k in (2, 3, 4)] == [2, 0, -4]


def test_target_creation_needs_closeness_beyond_e8() -> None:
    """Target (CRY-1619 as a test): no four roots of E8 all meet (2240 triples, no four); E9's form is semidefinite and
    holds none; E10, signature (9, 1), is the first level with a negative direction, and it holds an all-meeting four,
    whose sum is time-like. E_(8+k) is E8 beside k null links of form I - J, with det 9 - n as E_n's own diagram."""
    I = _I()
    assert I.all_meeting_sets_in_e8(3) == 2240
    assert I.all_meeting_sets_in_e8(4) == 0
    for n in range(8, 13):
        assert I.level_det(n) == 9 - n == round(__import__("numpy").linalg.det(en.cartan(n)))
    assert I.inertia(8) == (8, 0, 0) and I.inertia(9) == (8, 1, 0) and I.inertia(10) == (9, 0, 1)
    assert I.all_meeting_four_at(9) is None
    four = I.all_meeting_four_at(10)
    assert four is not None
    assert all(I.level_product(10, four[i], four[j]) == -1 for i in range(4) for j in range(4) if i != j)
    assert I.level_norm(10, [sum(c) for c in zip(*four)]) == -4
    assert I.first_level_for_all_meeting(4) == 10
    assert I.first_level_for_all_meeting(3) == 8


def test_perpendicular_chronons_need_a_link_each() -> None:
    """With perpendicular E8 parts the products come from the links only: k chronons need k links, E_(8+k); four
    perpendicular roots of E8 with day sum 1, one on each of E12's links, all meet and sum to (s, (1, 1, 1, 1)): at rest."""
    I = _I()
    four = I.perpendicular_four()
    assert len(four) == 4 and all(I.day_sum(a) == 1 for a in four)
    assert all(e8.inner(four[i], four[j]) == 0 for i in range(4) for j in range(i + 1, 4))
    placed = [I.chronon_at(a, i) for i, a in enumerate(four)]
    assert all(I.product(placed[i], placed[j]) == -1 for i in range(4) for j in range(i + 1, 4))
    assert I.four_vector(four) == (1, 1, 1, 1)


def test_target_every_all_meeting_four_is_a_body() -> None:
    """Target (the owner: chronons close enough create a body): every four chronons, one per frame, that all meet at
    E12 read time-like on the links, m^2 = |s|^2 + 4 > 0 (s their E8 sum); none has s = 0 or T = 0, so every one carries
    the day's charge T = f(s)."""
    I = _I()
    c = I.all_meeting_census()
    assert c["count"] > 0
    assert c["time-like"] == c["count"]
    assert c["identity m^2 = |s|^2 + 4"] == c["count"]
    assert c["s = 0"] == 0 and c["T = 0"] == 0
    assert c["least m^2"] >= 6


# ================================================================================================ I2 creation in pairs


def test_the_antibody_runs_back_in_its_own_time() -> None:
    """The bracket's C takes every root to its opposite; the day sum is linear, so the antibody's four-vector is -d and
    its own time -T: every body's antibody runs back in T."""
    I = _I()
    for four in I.all_meeting_fours(limit=None):
        d, dbar = I.four_vector(four), I.four_vector(I.antibody(four))
        assert dbar == tuple(-x for x in d)


def test_target_creation_keeps_every_charge() -> None:
    """Target (Dirac 1931; Anderson 1933: pair creation keeps charge, baryon and lepton number): a body and its antibody
    together carry nothing: Q, B and L (math.kind.invariants, by the dictionary's roots) add to nought for every
    all-meeting four and its antibody."""
    I = _I()
    n = 0
    for four in I.all_meeting_fours(limit=None):
        q, b, l = I.charges(four)
        qb, bb, lb = I.charges(I.antibody(four))
        assert (q + qb, b + bb, l + lb) == (0, 0, 0)
        n += 1
    assert n > 0


def test_no_body_from_lights_alone() -> None:
    """A light carries E8 part nought (the ansatz light_heading). Every body's T is the day sum of its E8 sum, so bodies
    made from lights alone, E8 sums adding to nought, have total T nought: a lone body is never made from lights (it would
    carry T = f(s) != 0), only a body with an antibody running back."""
    I = _I()
    for four in I.all_meeting_fours(limit=None):
        total = [x + y for x, y in zip(I.four_vector(four), I.four_vector(I.antibody(four)))]
        assert sum(total) == 0 and I.day_sum(I.e8_sum(four)) != 0


def test_target_breit_wheeler_threshold() -> None:
    """Target (Breit and Wheeler 1934): two lights make a body and its antibody only when s = -Q(k_1 + k_2) >= (2 m)^2,
    the equality at rest: for every all-meeting body and every antibody of the same charges (read forward), s >= 4 m^2
    (masses equal) or s >= (m_1 + m_2)^2, equality exactly when the two move together; at threshold two lights of null
    heading make the pair (the package's reading of the antibody, config antibody_reading)."""
    I = _I()
    t = I.threshold_census()
    assert t["pairs"] > 0 and t["below threshold"] == 0 and t["at threshold"] > 0
    assert t["equality iff together"] and t["lights make the pair at threshold"]


# ================================================================================================ I4 interaction without creation


def test_a_rewrite_that_keeps_the_charges_keeps_T() -> None:
    """A meeting that rewrites a body's chronons and keeps their E8 sum (every charge) keeps its own time T = f(s): it
    can move the body in space, never in T."""
    I = _I()
    n = 0
    for four, other in I.rewrites(limit=300):
        assert I.e8_sum(four) == I.e8_sum(other)
        assert sum(I.four_vector(four)) == sum(I.four_vector(other))
        n += 1
    assert n > 0


def test_target_compton_shift() -> None:
    """Target (Compton 1923, doi:10.1103/PhysRev.21.483): a light scattering off a body of mass m shifts its wavelength by
    Delta lambda = lambda_C (1 - cos theta), lambda_C = h / (m c) (1/m in the links' units), theta the angle in the
    body's rest frame; exact for every exchange of a light between links found on the bodies of the census, at the
    meeting where the body keeps its charges and its mass."""
    I = _I()
    found = 0
    for p, k, k2 in I.exchanges(limit=None, f_max=I.EXCHANGE_LIGHTS):
        shift, one_minus_cos = I.compton_shift(p, k, k2)
        assert shift == one_minus_cos
        found += 1
    assert found > 0


@expected_failure("the structure gives the meeting's kinematics (the sum kept, the form read) and the exchange's shape, "
                  "not the amplitude's strength: no light-body vertex with its normalisation, so no cross-section in "
                  "units of r_e^2 (run 2789); H-197 (tests/established) stays open for the same reason")
def test_target_thomson_cross_section() -> None:
    """Target (Thomson 1906; CODATA 2022): a slow light scattering off a free electron has the total cross-section
    sigma_T = (8 pi / 3) r_e^2; in units of the reduced Compton length squared, sigma_T / lambda-bar_C^2 = (8 pi / 3) alpha^2,
    from the package's one meeting, within CODATA's propagated alpha uncertainty."""
    I = _I()
    alpha, s_alpha, _ = codata.value("fine-structure constant")
    want = (8 * alphabet.half_turn() / 3) * alpha ** 2
    s_want = want * (2 * s_alpha / alpha)
    assert abs(I.slow_light_cross_section_over_compton_length_squared() - want) <= s_want


def test_target_rutherford_angular_law() -> None:
    """Target (Rutherford 1911; Geiger and Marsden 1913): Coulomb scattering goes as d sigma / d Omega ~ 1/sin^4(theta/2).
    One exchange between two bodies, the exchanged light's propagator the net's own Green function (the inverse of
    1 - cx cy cz, observer.spacetime.net), squared: within 1 per cent of 1/sin^4(theta/2) for theta 10 to 170 degrees
    at small momentum, in every scattering plane tried, single angles checked, not only sums."""
    I = _I()
    deg = alphabet.half_turn() / 180
    for direction in ((1, 0, 0), (1, 1, 0), (1, 1, 1), (2, 1, 0)):
        for plane in (0, 1):
            ref = I.one_exchange_cross_section(0.02, 90 * deg, direction, plane) * math.sin(45 * deg) ** 4
            for t in range(10, 171, 10):
                th = t * deg
                got = I.one_exchange_cross_section(0.02, th, direction, plane) * math.sin(th / 2) ** 4
                assert abs(got / ref - 1) < 0.01, (direction, plane, t, got / ref)


# ================================================================================================ I5 the one rule


@expected_failure(lambda: "under the strict rule (E12's sum kept) the meeting exchanges at every closeness ({b} light-body "
                  "exchanges below s = 4 m^2, {a} above) but lights never make a body: a body's own time is the day sum "
                  "of its E8 sum, T = f(s), so bodies from lights (E8 parts adding to nought) have total T = 0 against "
                  "the lights' T > 0. Creation needs the observer's forward reading of the antibody (ansatz "
                  "antibody_reading); there the rule splits (run 2789)".format(
                      b=_I().one_rule("strict")["exchanges below"], a=_I().one_rule("strict")["exchanges above"]))
def test_target_one_rule_creates_close_and_exchanges_far() -> None:
    """Target (the owner's hypothesis, 18 Dec): one meeting rule, closeness its only dial: two lights closer than the
    threshold (s >= 4 m^2) may make a body and its antibody, farther they cannot, and an exchange between bodies is
    allowed at every closeness; under the strict rule, the meeting keeps E12's sum, both outcomes from the one rule."""
    I = _I()
    r = I.one_rule(rule="strict")
    assert r["exchange at every closeness"]
    assert r["creation iff s >= 4 m^2"]


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
