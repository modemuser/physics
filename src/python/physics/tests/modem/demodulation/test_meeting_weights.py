"""Demodulation's weights and the third light (run 2782, CRY-NEW-566).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that
   asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

Run 2781 read a meeting as demodulation: the joined day G = g(v1 + v2) read back into every set of roots with that day.
Its count weights give e- e+ the two lights with 1/120. Here the outcomes are weighted by the modem's own reading of the
wave (modem.demodulation.meeting, config meeting_weights):

    'day overlap'   amplitude <g(c), g(v1)> <g(d), g(v2)> + (c <-> d), the outcome's days against the incoming days
    'carrier kept'  weight one when every carrier's brightness |P_d .|^2 (d = 1, 2, 3, 5) summed over the outcome is the
                    pair's, else nought (energy kept carrier by carrier, the modem's reading of energy)
    'wave'          the zero day's outcomes are the root part of E8's weight-nought block of g (x) g; the bracket's
                    two-body meeting U(theta) = exp(i theta Omega) (math.e8.bracket, CRY-NEW-524) moves the pair on it;
                    weight = the share averaged over U's period (one day), sum_lambda |P_lambda psi|^2 on each outcome

The targets:
  W1  the two-light share of e- e+ at rest (the decay's branching: of what the meeting changes) is one (QED: para's
      two-photon branching is one to about 1e-6; one photon forbidden);
  W2  no outcome is one light alone;
  W3  C selection (Yang 1950, Wolfenstein-Ravenhall 1952): para (C-even) to an even number of lights, ortho (C-odd)
      never to an even number; ortho to three (Ore and Powell 1949);
  W4  tau_o/tau_p = lambda_p/lambda_o = 7990.9 / 7.0404 = 1135.0 (Al-Ramadhan and Gidley 1994; Vallery, Zitzewitz and
      Gidley 2003; physics.data.published); the leading order 9 pi / (4 (pi^2 - 9)) alpha^-1 = 1114 (Pirenne 1946,
      Wheeler 1946; Ore and Powell 1949; alpha from CODATA) as a second target;
  W5  (a lead, not a target) the information a meeting loses: log2 of the outcomes sharing one joined day.

Lights are read two ways, both stated where used: the package's null movers +-u2 (modem.screen.photon.null_movers), and
the meeting's light along the photon's Cartan direction A (CRY-NEW-548; the dictionary names A, the modem reads none).

Run: python -m physics.tests.modem.demodulation.test_meeting_weights
"""
from __future__ import annotations

import math
import sys
from fractions import Fraction

import numpy as np

from physics import config
from physics.data import codata, published
from physics.math import e8
from physics.modem import modulation as MOD
from physics.modem.demodulation import meeting as D
from physics.modem.screen import raster as E
from physics.observer import dictionary
from physics.tests.targets import expected_failure, run_module

ROOTS = e8.ROOTS
N = len(ROOTS)
WEIGHTINGS = ("day overlap", "carrier kept", "wave")


def _electrons() -> list[int]:
    """The dictionary's two electron roots: the left-handed one (T3 = -1/2) first, then the right-handed (T3 = 0)."""
    rs = sorted(dictionary.fermion_roots("e"), key=lambda r: dictionary.reading(r).weak_isospin)
    return [int(e8.INDEX[tuple(r)]) for r in rs]


def _photon() -> tuple[Fraction, ...]:
    return tuple(Fraction(x) for x in dictionary.neutral()["photon"])


def _lights() -> tuple[int, int]:
    return E.U2POS, E.U2NEG


# ================================================================================================ facts


def test_the_light_is_the_whole_two_carrier() -> None:
    """Fact: u2's brightness is 2 on the carrier of period two and nought on the others; its day is (+1, -1, +1, ...);
    the right-handed electron lights no two-carrier, so its day and the light's are orthogonal."""
    assert MOD.brightness(e8.Root(ROOTS[E.U2POS])) == {1: 0, 2: 2, 3: 0, 5: 0}
    assert D.day(ROOTS[E.U2POS]) == tuple((-1) ** t for t in range(30))
    eR = _electrons()[1]
    assert MOD.brightness(e8.Root(ROOTS[eR]))[2] == 0
    assert sum(x * y for x, y in zip(D.day(ROOTS[eR]), D.day(ROOTS[E.U2POS]))) == 0


def test_the_zero_days_outcomes_are_the_root_part_of_the_weight_nought_block() -> None:
    """Fact: the two-root sets demodulating the zero day are the 120 pairs {a, -a}; ordered, they are the 240 root pairs
    (E_a, E_-a) of E8's weight-nought block of g (x) g, on which the bracket's two-body meeting Omega acts (with the 64
    Cartan pairs (H_i, H_j), which the day cannot see)."""
    sets = D.demodulate((0,) * 30, 2)
    assert len(sets) == 120
    ordered = {(i, j) for i, j in sets} | {(j, i) for i, j in sets}
    assert ordered == {(a, int(E.NEG[a])) for a in range(N)}
    assert D.wave_block_size() == N + 64


def test_the_wave_keeps_exchange_parity() -> None:
    """Fact: Omega is symmetric in its two factors, so the pair's exchange-odd state (ortho) has no averaged share on
    any exchange-even state, and the exchange-even state (para) none on an exchange-odd one."""
    for e in _electrons():
        for c in (+1, -1):
            avg = D.wave_average(D.pair_state(e, c))
            assert abs(D.exchange_parity_share(avg, -c)) < 1e-12


# ================================================================================================ W1 the two-light share


def _branching(how: str, e: int) -> float:
    with config.override(meeting_weights=how):
        return float(D.two_light_branching(e, [_photon()]))


@expected_failure(lambda: "day overlap: the two-light weight is nought for the right-handed electron (it lights no "
                  "two-carrier, the light is the whole two-carrier) and "
                  f"{_branching('day overlap', _electrons()[0]):.4f} for the left-handed")
def test_target_two_light_branching_is_one_by_day_overlap() -> None:
    """Target W1 (QED; Pirenne 1946, Wheeler 1946): of what the meeting of e- e+ at rest changes, two lights carry all;
    read with the day-overlap weights, both electrons, within 2e-6.
    tolerance: 2e-6 matches W1's QED four-photon branch (~1.4e-6)."""
    for e in _electrons():
        assert abs(_branching("day overlap", e) - 1) < 2e-6


@expected_failure("carrier kept: the lights' carriers (d = 1, 2, 3, 5) add to (0, 4, 0, 0), the pair's to (3/5, 1, 0, "
                  "12/5) (left electron) and (12/5, 0, 0, 8/5) (right): the lights change every carrier, weight nought")
def test_target_two_light_branching_is_one_with_every_carrier_kept() -> None:
    """Target W1 read with energy kept carrier by carrier.
    tolerance: 2e-6 matches W1's QED four-photon branch (~1.4e-6)."""
    for e in _electrons():
        assert abs(_branching("carrier kept", e) - 1) < 2e-6


@expected_failure(lambda: "the wave: averaged over a day the pair stays with 0.613 (para) and goes to other pairs "
                  "{c, -c} with most of the rest; the two-light branching is "
                  f"{_branching('wave', _electrons()[0]):.4f} (left) and {_branching('wave', _electrons()[1]):.4f} "
                  "(right), lights read as +-u2 and as A (x) A")
def test_target_two_light_branching_is_one_by_the_wave() -> None:
    """Target W1 read with the bracket's wave, averaged over its period; lights: the +-u2 pair and the Cartan pair
    along the photon A.
    tolerance: 2e-6 matches W1's QED four-photon branch (~1.4e-6)."""
    for e in _electrons():
        assert abs(_branching("wave", e) - 1) < 2e-6


# ================================================================================================ W2 no lone light


def test_target_no_outcome_is_one_light_alone() -> None:
    """Target W2 (QED: one photon cannot take a pair at rest): under every weighting, no outcome of e- e+ that carries
    a weight is one light alone: the zero day has no one-root outcome, and the wave keeps two bodies (Omega maps the
    weight-nought pairs to themselves)."""
    for how in WEIGHTINGS:
        with config.override(meeting_weights=how):
            for e in _electrons():
                w = D.outcome_weights(e, sizes=(1, 2, 3))
                assert not any(len(m) == 1 and x != 0 for m, x in w.items())


# ================================================================================================ W3 C selection


def _wave_light_shares(e: int, c: int) -> tuple[float, float]:
    """(+-u2 share, A (x) A share) of the pair state with exchange sign c, averaged over the wave's period."""
    avg = D.wave_average(D.pair_state(e, c))
    return D.root_pair_share(avg, _lights()), D.cartan_share(avg, [_photon()])


def test_target_para_goes_to_two_lights_by_the_wave() -> None:
    """Target W3, its even half for para (C = +1): para reaches two lights, read both ways (+-u2, and A (x) A)."""
    for e in _electrons():
        u, a = _wave_light_shares(e, +1)
        assert u > 1e-4 and a > 1e-4


def test_target_ortho_never_goes_to_two_lights_along_the_photon() -> None:
    """Target W3, its odd half (C = -1; Landau 1948, Yang 1950 for two photons): ortho never reaches two lights along the
    photon: the wave keeps exchange parity and A (x) A is exchange-even."""
    for e in _electrons():
        assert _wave_light_shares(e, -1)[1] < 1e-12


@expected_failure(lambda: f"the left-handed electron's ortho reaches the +-u2 pair (exchange-odd) with "
                  f"{_wave_light_shares(_electrons()[0], -1)[0]:.5f}: +-u2 are not C eigenstates (C takes u2 to -u2), "
                  "so on the roots two lights can be C-odd; the right-handed electron's ortho gives nought")
def test_target_ortho_never_goes_to_two_lights_on_the_roots() -> None:
    """Target W3, its odd half, with lights read as the null movers +-u2."""
    for e in _electrons():
        assert _wave_light_shares(e, -1)[0] < 1e-12


@expected_failure("the wave keeps two bodies (Omega acts on pairs) and no three roots that are lights sum to nought "
                  "(the lights are +-u2 only); the day reads only the sum, so no count k of the observer's makes three")
def test_target_ortho_goes_to_three_lights() -> None:
    """Target W3 (Ore and Powell 1949): ortho-positronium decays to three photons: a three-light outcome of ortho with a
    weight, any weighting."""
    for how in WEIGHTINGS:
        with config.override(meeting_weights=how):
            w = D.outcome_weights(_electrons()[0], c=-1, sizes=(1, 2, 3))
        assert any(len(m) == 3 and D.all_lights(m) and x != 0 for m, x in w.items())


# ================================================================================================ W4 the rate ratio


def _ratio(e: int) -> float:
    up, ap = _wave_light_shares(e, +1)
    uo, ao = _wave_light_shares(e, -1)
    return (up + ap) / (uo + ao) if uo + ao > 1e-12 else math.inf


@expected_failure(lambda: f"read as the ratio of para's and ortho's averaged two-light shares under the wave: "
                  f"{_ratio(_electrons()[0]):.3f} (left electron), {_ratio(_electrons()[1])} (right): the alpha "
                  "suppression of a third light is not in a two-body wave")
def test_target_the_positronium_rate_ratio() -> None:
    """Target W4: lambda_p/lambda_o = 7990.9 / 7.0404 = 1135.0 (physics.data.published), within one error.
    tolerance: 1 sigma propagated from physics.data.published rate uncertainties."""
    rp = published.row("positronium_para_decay_rate")
    ro = published.row("positronium_ortho_decay_rate")
    want = rp.value / ro.value
    rel_err = math.hypot(rp.err_plus / rp.value, ro.err_plus / ro.value)
    assert all(abs(_ratio(e) / want - 1) <= rel_err for e in _electrons())


@expected_failure(lambda: f"as above: {_ratio(_electrons()[0]):.3f} and {_ratio(_electrons()[1])}")
def test_target_the_positronium_rate_ratio_at_leading_order() -> None:
    """Target W4 at QED's leading order: lambda_p/lambda_o = 9 pi / (4 (pi^2 - 9)) alpha^-1 = 1114 (alpha CODATA 2022),
    within one per cent.
    tolerance: 0.01 allows O(alpha) radiative corrections omitted by leading-order QED (~2%; CODATA alpha rel error is ~1.5e-10)."""
    alpha = codata.value("fine-structure constant")[0]
    want = 9 * math.pi / (4 * (math.pi ** 2 - 9)) / alpha     # the paper's pi
    assert abs(want - 1114) < 1
    assert all(abs(_ratio(e) / want - 1) < 0.01 for e in _electrons())


# ================================================================================================ W5 lost information


def test_the_information_a_meeting_loses_by_inner_product() -> None:
    """Lead (not a target): a meeting reads back every outcome sharing its joined day, so a meeting run back cannot
    tell which one went in: it loses log2 N bits, N = 120, 29, 7, 1, 1 for <a, b> = -2, -1, 0, 1, 2 (sizes one and two:
    the fusion and the 28 pairs at -1). The published statement: annihilation of a pair at rest is irreversible."""
    t = D.lost_information_by_inner_product()
    assert t == {-2: math.log2(120), -1: math.log2(29), 0: math.log2(7), 1: 0.0, 2: 0.0}


def test_the_weightings_are_the_settings_values_and_no_other_is_read() -> None:
    """meeting.WEIGHTINGS is the Setting's value with its alternatives, in order; a weighting outside it is refused
    (before, any other word was silently read as 'count')."""
    st = config.DEFAULTS["meeting_weights"]
    assert D.WEIGHTINGS == (st.value, *st.alternatives), (D.WEIGHTINGS, st.value, st.alternatives)
    with config.override(meeting_weights="no such weighting"):
        try:
            D.outcome_weights(_electrons()[0])
        except ValueError as err:
            assert "no such weighting" in str(err), err
        else:
            raise AssertionError("an unknown meeting_weights was read as one of the four")


def test_the_mean_information_a_meeting_loses() -> None:
    """Lead: over the 240 x 240 ordered meetings (240 opposite, 13440 at -1, 30240 at 0, 13440 at +1, 240 equal) the
    mean loss is (240 log2 120 + 13440 log2 29 + 30240 log2 7) / 57600 bits."""
    want = (240 * math.log2(120) + 13440 * math.log2(29) + 30240 * math.log2(7)) / 57600
    assert abs(D.mean_lost_information() - want) < 1e-12


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
