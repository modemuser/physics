"""Bodies by chance: multiplicity the dial (run 2790).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that
   asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

The owner, 17 Dec: "To create a body, you need 4 lights, 4 chronons meeting. And in our relatively empty ... now, it's
just exceedingly unlikely to make 4 chronons meet. You need the conditions of the early universe where there's not much
space yet, so the chronons fill it, thereby creating space in the process. ... So it's not the closeness of chronons per
se between 2 chronons, but it's a chance thing."

A chronon of the soup is a root a of E8 in one of the four frames i, placed at E12 as r = (a, f(a) n_i) (run 2789,
modem.interaction.chronon_at). k chronons coincide at a place in a tick; they all meet when every product is -1 (Gram
3I - J); the outcome is their sum, E12's sum kept, whose norm is k(3 - k). The chance of a k-fold coincidence at density
lambda (chronons per place per tick) is Poisson's lambda^k e^-lambda / k!.

The targets:
  C1  the ladder: k = 2 gives a root (the exchange), k = 3 a null sum (light), k = 4 a time-like one (a body); what
      k >= 5 gives is stated, no target invented for it.
  C2  charge is kept in every coincidence (PDG: e -> nu gamma, the charge-conservation limit); two regimes (the owner,
      17 Dec): the first creation makes a body alone, today a body from lights needs its antibody (run 2789, a guard);
      Sakharov's three conditions (1967); no primordial antimatter (Cohen, De Rujula and Glashow 1998); the universe is
      neutral (Caprini and Ferreira 2005), its bodies among themselves too.
  C3  the vacuum is stable today (no spontaneous pairs in empty space; Schwinger's critical field E_c = m_e^2 c^3/(e hbar)
      the published threshold for the vacuum's pairs).
  C4  a creation window that closes on both sides; its place against the measured epochs (Kolb and Turner 1990, ch. 5:
      the e+e- and the baryon-antibaryon freeze-out).
  C5  space grows by meetings, creation freezes out; the baryon-to-photon ratio eta (Fields, Olive, Yeh and Young 2020,
      Table IV, CMB alone, from Planck 2018) and the net excess (n_B - n_Bbar)/n_gamma.
  C6  guard: at low density the chance rule is run 2789's two-body exchange.

Run: python -m physics.tests.modem.test_coincidence
"""
from __future__ import annotations

import math
import sys

from physics.data import codata, fields2020_bbn, pdg
from physics.tests.targets import expected_failure, run_module


def _C():
    from physics.modem import coincidence  # type: ignore[attr-defined]
    return coincidence


def _eta() -> float:
    v, _, _ = fields2020_bbn.bbn("eta_10")
    return v * 1e-10                                   # the row's unit, 1e-10


# ================================================================================================ C1 the ladder


def test_target_the_ladder_of_multiplicity_by_the_e12_norm() -> None:
    """Target (the owner's ladder, the coordinator's by-hand reading of CRY-1619): k chronons of the soup that all meet
    sum, E12's sum kept, to the norm k(3 - k): k = 2 a root (norm 2: two meeting chronons make a chronon, the exchange),
    k = 3 a null vector (light), k = 4 a time-like one (a body). Checked on every all-meeting set of the soup, not only
    on the Gram."""
    C = _C()
    want = {2: "chronon", 3: "light", 4: "body"}
    for k, kind in want.items():
        c = C.ladder_census(k)
        assert c["count"] > 0
        assert c["E12 norms"] == {k * (3 - k): c["count"]}, (k, c["E12 norms"])
        assert C.outcome(k * (3 - k)) == kind


def test_what_five_and_more_give() -> None:
    """Stated, not a target: five and six all-meeting chronons sum time-like (norms -10, -18), heavier bodies; no seven
    chronons of the soup all meet, so a coincidence of seven or more never makes anything as a whole."""
    C = _C()
    assert C.largest_all_meeting() == 6
    for k in (5, 6):
        c = C.ladder_census(k)
        assert c["count"] > 0 and c["E12 norms"] == {k * (3 - k): c["count"]}
        assert C.outcome(k * (3 - k)) == "body"
    assert C.all_meeting_count(7) == 0


@expected_failure(lambda: "on the observer's links the outcome is not set by k alone: m^2 = -Q(d) = |s|^2 - k(3 - k) "
                  "needs the E8 sum s. Two-fold meetings read time-like in {a} of {b} (two frames with f f' > 0, "
                  "m^2 = 2 f f'); three-fold read time-like in {c} of {d} (m^2 = |s|^2) and null only when s = 0, the "
                  "zero vector ({e}) (run 2790)".format(
                      a=_C().ladder_census(2)["links time-like"], b=_C().ladder_census(2)["count"],
                      c=_C().ladder_census(3)["links time-like"], d=_C().ladder_census(3)["count"],
                      e=_C().ladder_census(3)["zero vector"]))
def test_target_the_observers_ladder_is_set_by_k_alone() -> None:
    """Target (the owner's ladder as the observer reads it, on E12's four links): every two-fold meeting reads as a
    chronon again (not time-like), every three-fold as light (null), every four-fold as a body (time-like)."""
    C = _C()
    assert C.ladder_census(2)["links time-like"] == 0
    c3 = C.ladder_census(3)
    assert c3["links null"] == c3["count"]
    c4 = C.ladder_census(4)
    assert c4["links time-like"] == c4["count"]


# ================================================================================================ C2 charge, equal numbers


def test_target_charge_is_kept_in_every_coincidence() -> None:
    """Target (charge conservation; PDG 2026, e -> nu_e gamma, the electron's charge-conserving stability, tau > 6.6e28
    yr, read from physics.data.pdg): no coincidence changes the charge. The dictionary's charge is a linear form on E8's
    roots, so the outcome's charge Q(s) equals the sum of the incoming chronons' Q(a) in every all-meeting set
    (k = 2..6): the package keeps charge exactly in every event, as the measured stability asks."""
    C = _C()
    limit = pdg.value("S003T")
    assert limit.is_limit and limit.value > 0
    assert C.charge_is_linear()
    for k in range(2, C.largest_all_meeting() + 1):
        assert C.charge_kept(k) == C.all_meeting_count(k), k


def test_the_soups_census_is_c_symmetric() -> None:
    """Stated, not a target: from a soup uniform over the 240 roots and four frames (its charges add to nought) the
    all-meeting sets running forward in their own time (T > 0) and back (T < 0) are equal in number for k = 4..6, and
    none has T = 0: chance alone gives as many antibodies as bodies."""
    C = _C()
    assert C.soup_is_neutral()
    for k in range(4, C.largest_all_meeting() + 1):
        b = C.bodies_and_antibodies(k)
        assert b["T > 0"] == b["T < 0"] > 0 and b["T = 0"] == 0, (k, b)


def test_target_one_rule_by_chance_makes_bodies_and_exchanges() -> None:
    """Target (the owner, 17 Dec, replacing run 2789's closeness; the first creation makes a body alone): one rule, E12's
    sum kept strictly, multiplicity the dial: a two-fold meeting gives a root (exchange), a four-fold one a body that runs forward or back in its own time
    with T = f(s) != 0. Under the strict rule a coincidence of soup chronons makes a lone body (run 2789's obstacle came
    from lights with E8 part nought); a neutral coincidence (E8 sum nought) never makes a body (T = f(0) = 0 and
    Q(d) = |d|^2 >= 0)."""
    C = _C()
    r = C.one_rule_by_chance()
    assert r["two-fold: roots"] == r["two-fold"] > 0
    assert r["four-fold: time-like, T != 0"] == r["four-fold"] > 0
    assert r["neutral sets made a body"] == 0
    assert r["lone bodies under the strict sum"]


def test_target_first_creation_makes_bodies_alone() -> None:
    """Target (the owner, 17 Dec: "the first creation, where 4 chronons meet, and it just creates a body"; Cohen, De
    Rujula and Glashow 1998, ApJ 495, 539: no antimatter domains within the visible universe): the first creation makes
    bodies and no antibodies."""
    C = _C()
    fc = C.first_creation()
    assert fc["bodies"] > 0 and fc["antibodies"] == 0


def test_first_creation_keeps_the_e12_sum() -> None:
    """The coordinator's lead checked (a meeting that makes space need not keep E12's sum): in the package the first
    creation's lone body keeps the sum exactly, V = sum r_i with T = f(s); a place is not a vector of E12, so there is
    no sum for a made place to break. What separates the two regimes is the inputs' E8 part: soup chronons carry it,
    today's lights do not."""
    C = _C()
    r = C.one_rule_by_chance()
    assert r["lone bodies under the strict sum"]


def test_today_a_body_from_lights_needs_its_antibody() -> None:
    """Guard (regime b, run 2789 kept exactly): lights carry E8 part nought, so under E12's sum kept they never make a
    lone body; read forward, the antibody makes the pair exactly above Breit and Wheeler's s = (2 m)^2."""
    from physics.modem import interaction as I
    assert I.threshold_census("strict")["pairs"] == 0
    t = I.threshold_census()
    assert t["pairs"] > 0 and t["below threshold"] == 0 and t["at threshold"] > 0
    assert t["lights make the pair at threshold"]


def test_target_sakharov_baryon_number_violated() -> None:
    """Target (Sakharov 1967, JETP Lett. 5, 24, the first condition): baryon number is not kept. The dictionary's B is
    not a linear form on E8's roots, so a fusion a + b = c changes it in part, and a four-fold outcome (its sum) is
    reached from inputs of different B."""
    C = _C()
    total, changed = C.baryon_changed_in_fusions()
    assert 0 < changed < total
    assert C.sums_reached_with_two_baryon_numbers(4) > 0


@expected_failure(lambda: "the four-fold census is C-symmetric ({n} sets forward in T, {n} back) and symmetric under the "
                  "frames' permutations: a -> -a keeps every product and every frame is alike; no order of the tick's "
                  "thirds enters a coincidence's products, so the hand of a fixed order does not reach it. C and CP "
                  "are broken only by the ansatz first_creation_reading (run 2790)".format(
                      n=_C().bodies_and_antibodies(4)["T > 0"]))
def test_target_sakharov_c_and_cp_violated_by_the_structure() -> None:
    """Target (Sakharov 1967, the second condition): C and CP are broken in the first creation by the structure, not
    by a reading: the four-fold sets the package makes with every set made ('both') hold more bodies than antibodies."""
    C = _C()
    fc = C.first_creation(reading="both")
    assert fc["bodies"] != fc["antibodies"]


def test_target_sakharov_out_of_equilibrium() -> None:
    """Target (Sakharov 1967, the third condition; Kolb and Turner 1990, ch. 5: Gamma < H): as meetings make places,
    the bodies made per chronon per tick fall below the rate places are made, Gamma / H = p_4 lambda / (12 p_2) -> 0,
    and no rule of the package undoes a body: the first creation runs out of equilibrium."""
    C = _C()
    for lam in (1e-1, 1e-2):
        gamma = C.body_rate_per_chronon(lam)
        H = C.coincidence_rate(2, lam)                                 # places made per place per tick, P'/P
        assert gamma < H * lam and C.density_rate(lam) < 0


def test_target_the_universe_is_neutral() -> None:
    """Target (the universe carries no net charge; Caprini and Ferreira 2005, JCAP 02, 006, from the microwave sky):
    after the first creation the bodies' charge, read from their outcomes alone, and the leftover chronons' add to
    nought exactly."""
    C = _C()
    assert C.universe_charge() == 0


@expected_failure(lambda: "the first creation's bodies are not neutral among themselves: their mean charge is {q} a body "
                  "(net {n} over {b} bodies); the leftover chronons carry the opposite, so the universe is neutral but "
                  "its bodies are not (run 2790)".format(q=_C().first_creation()["mean Q"], n=_C().first_creation()["net Q"],
                                                         b=_C().first_creation()["bodies"]))
def test_target_the_bodies_are_neutral_among_themselves() -> None:
    """Target (the universe is neutral with its matter in bodies, protons and electrons balancing; Caprini and Ferreira
    2005): the first creation's bodies carry charges that cancel among themselves."""
    C = _C()
    assert C.first_creation()["net Q"] == 0


# ================================================================================================ C3 the vacuum today


@expected_failure(lambda: "the package has no density of chronons per place today, nor the age in ticks: the rule gives "
                  "a body per chronon per tick (p_4/24) lambda^3, with lambda^-2 = lambda_0^-2 + p_2 t (p_2 = {p2:.4g}, "
                  "p_4 = {p4:.4g}), so the bodies a chronon makes in the last age t_0 fall as t_0^(-1/2); the count per "
                  "Hubble volume needs N and t_0 (run 2790)".format(p2=float(_C().all_meeting_chance(2)),
                                                                    p4=float(_C().all_meeting_chance(4))))
def test_target_the_vacuum_is_stable_today() -> None:
    """Target (no pair is made in empty space today; Schwinger 1951: the vacuum makes pairs only near the critical field
    E_c = m_e^2 c^3 / (e hbar), computed here from CODATA 2022): at today's density the four-fold rate per unit volume
    and time is far below one body per Hubble volume per Hubble time."""
    C = _C()
    m = codata.value("electron mass")[0]
    c = codata.value("speed of light in vacuum")[0]
    e = codata.value("elementary charge")[0]
    hbar = codata.value("reduced Planck constant")[0]
    assert m ** 2 * c ** 3 / (e * hbar) > 0
    assert C.bodies_per_hubble_volume_today() < 1


# ================================================================================================ C4 the window


def test_target_the_creation_window_closes_on_both_sides() -> None:
    """Target (the owner: bodies need the early universe's crowding and some space; Kolb and Turner 1990, ch. 5: creation
    stops as the universe thins): the bodies made per chronon per tick, (sum_(k>=4) p_k lambda^k e^-lambda / k!) / lambda,
    vanish as lambda -> 0 (no crowding) and as lambda -> infinity (no space: every coincidence is of seven or more, and
    seven never all meet), with one peak between."""
    C = _C()
    lo, peak, hi = C.creation_window()
    assert 0 < lo < peak < hi
    top = C.body_rate_per_chronon(peak)
    for lam in (lo / 10, hi * 10):                                   # number: a decade outside each edge
        assert C.body_rate_per_chronon(lam) < top / 10
    assert C.body_rate_per_chronon(1e-3) < 1e-9 * top and C.body_rate_per_chronon(1e3) < 1e-9 * top


@expected_failure("the window is in chronons per place per tick (lambda) and in ticks; read as a temperature (run 2791, "
                  "physics.observer.spacetime.reheating) its end is at about 16 Planck temperatures through the shares "
                  "and at 2.6 MeV through the ruler, neither at the e+e- freeze-out's 13.5 keV nor at the "
                  "baryon-antibaryon freeze-out (~20 MeV, Kolb and Turner 1990, ch. 5); neither coincidence nor "
                  "pair_freeze_out computes a window end in keV or a baryon-antibaryon freeze-out (run 2790)")
def test_target_the_creation_window_is_at_the_measured_epochs() -> None:
    """Target (Kolb and Turner 1990, ch. 5; the package's own e+e- freeze-out, observer.spacetime.pair_freeze_out,
    T_f = m_e / x_f): the creation window's end, read as a temperature, falls at the e+e- freeze-out for light bodies
    and at the baryon-antibaryon freeze-out for heavy ones."""
    from physics.observer.spacetime import pair_freeze_out
    C = _C()
    m = codata.value("electron mass energy equivalent in MeV")[0]
    alpha = codata.value("fine-structure constant")[0]
    m_p = codata.value("proton mass energy equivalent in MeV")[0] * 1e-3
    want_ee = pair_freeze_out.pair_freeze_out(m, alpha, m_p)["T_f_kev"]
    got_ee = C.window_end_temperature_kev()
    assert abs(got_ee / want_ee - 1) < 0.1
    want_baryon = pair_freeze_out.baryon_freeze_out_mev(m_p)
    got_baryon = C.baryon_window_end_temperature_mev()
    assert abs(got_baryon / want_baryon - 1) < 0.1


# ================================================================================================ C5 space grows, eta


def test_space_grows_as_lambda_cubed() -> None:
    """The coordinator's by-hand step, checked: with one place made per two-fold meeting and N fixed, lambda = N/P falls
    as lambda' = -(p_2/2) lambda^3 e^-lambda, so -lambda'/lambda^3 -> c = p_2/2 as lambda -> 0."""
    C = _C()
    c = float(C.all_meeting_chance(2)) / 2
    for lam in (1e-2, 1e-3, 1e-4):
        assert abs(-C.density_rate(lam, depletion=False) / lam ** 3 / c - 1) < 2 * lam


def test_the_relic_is_fixed_by_the_starting_density() -> None:
    """With e^-lambda cancelling between the two rates, the all-meeting sets per chronon met from lambda_0 down to nought are
    sum_(k>=4) 2 p_k lambda_0^(k-3) / (p_2 k! (k - 3)), p_4 lambda_0 / (12 p_2) at small lambda_0: the closed form
    and the integration agree."""
    C = _C()
    for lam0 in (1e-3, 1e-1, 1.0, 3.0):
        r = C.relic(lam0, depletion=False)
        closed = C.bodies_per_chronon_closed(lam0)
        assert abs(r["sets per chronon"] / closed - 1) < 1e-6, (lam0, r, closed)


def test_target_creation_freezes_out_as_space_grows() -> None:
    """Target (Kolb and Turner 1990, ch. 5: a relic freezes out; measured, the baryons per photon are the same at
    nucleosynthesis and at the microwave sky, Fields et al. 2020): as meetings make places, the bodies made after the
    density has fallen a hundredfold are below one per cent of the relic; with no places made (lambda fixed) bodies
    would be made for ever."""
    C = _C()
    lam0 = 1.0
    full = C.relic(lam0)["bodies per chronon"]
    late = C.relic(lam0 / 100)["bodies per chronon"]                 # number: a hundredfold thinner
    assert late < full / 100
    assert C.density_rate(lam0, depletion=False) < 0


@expected_failure(lambda: "the relic is set by the starting density, which the package does not fix: eta = {e1:.3g} at "
                  "lambda_0 = 1 (one chronon a place at the start), against {eta:.4g}; reached only by choosing "
                  "lambda_0 = {need:.3g} (run 2790)".format(e1=_C().relic(1.0)["bodies per light"], eta=_eta(),
                                                            need=_C().start_density_for(_eta())))
def test_target_the_baryon_to_photon_ratio() -> None:
    """Target (Fields, Olive, Yeh and Young 2020, Table IV, CMB alone from Planck 2018: eta = 6.104e-10, read from
    physics.data): the bodies per light left when creation has frozen, from the package's own starting density."""
    C = _C()
    got = C.relic(C.start_density())["bodies per light"]
    assert abs(got / _eta() - 1) < 0.05


@expected_failure(lambda: "the net excess is set by the starting density, which the package does not fix: with the "
                  "first creation's forward reading the bodies carry a mean baryon number {mb} each and the net per "
                  "light is {n:.3g} at lambda_0 = 1, against {eta:.4g}; the sign is the dictionary's (run 2790)".format(
                      mb=_C().first_creation()["mean B"], n=_C().relic(1.0)["net baryon number per light"], eta=_eta()))
def test_target_the_net_matter_excess() -> None:
    """Target (Fields, Olive, Yeh and Young 2020 from Planck 2018: (n_B - n_Bbar)/n_gamma = 6.104e-10, read from
    physics.data): the net baryon number per light of the first creation, from the package's own starting density."""
    C = _C()
    got = abs(C.relic(C.start_density())["net baryon number per light"])
    assert abs(got / _eta() - 1) < 0.05


# ================================================================================================ C6 the limit


def test_low_density_is_run_2789s_exchange() -> None:
    """Guard: as lambda -> 0 three- and four-fold coincidences vanish against two-fold ones (r_3/r_2 ~ lambda,
    r_4/r_2 ~ lambda^2), and a two-fold meeting sums to a root of E12 with the sum kept: run 2789's exchange, whose
    Compton shift stays exact on its link exchanges."""
    C = _C()
    from physics.modem import interaction as I
    for lam in (1e-2, 1e-4):
        assert C.coincidence_rate(3, lam) / C.coincidence_rate(2, lam) < lam
        assert C.coincidence_rate(4, lam) / C.coincidence_rate(2, lam) < lam ** 2
    assert C.ladder_census(2)["E12 norms"] == {2: C.all_meeting_count(2)}
    for p, k, k2 in I.exchanges(limit=100):                          # number: a sample of run 2789's exchanges
        shift, one_minus_cos = I.compton_shift(p, k, k2)
        assert shift == one_minus_cos


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
