"""The meeting's lights with headings at E12, and one coupling per light (run 2783, CRY-NEW-567).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that
   asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

Runs 2781 and 2782 read lights only as the E8 roots +-u2, with no heading in space: no third light, the rate ratio
4.05. Here a light is read at E12 = E8 + the four null links, whose form on the links is 1 - J:

    Q(d) = |d|^2 - (sum d)^2 = |x|^2 - (3/4) T^2,        T = sum d,  x = d . SPACE2 / 2       (modem.stack.headings)
    G12((A, p)) = <A, A> + Q(p)

The targets:
  H1  the roots whose move is null in E12's form (a law of the package, green when computed), against run 2781's
      "+-u2 the only null movers" (the observer's T = 0);
  H2  para-positronium (C = +1) goes to two lights (Pirenne 1946, Wheeler 1946), ortho (C = -1) never to two
      (Landau 1948, Yang 1950) and to three (Ore and Powell 1949); no one light (a pair at rest cannot make one photon);
  H3  three massless bodies fill the Dalitz plot uniformly (Dalitz 1953) and their phase space is pi^2 M^2 / 8
      (the textbook's invariant volume, int prod d^3p_i / (2 E_i) delta^4), counted on the links' net;
  H4  the two-light share of para's meeting is one (QED: 1 - 1.4e-6);
  H5  lambda_p / lambda_o = 7990.9 / 7.0404 = 1135.0 (Al-Ramadhan and Gidley 1994; Vallery, Zitzewitz and Gidley 2003;
      physics.data.published), with one coupling per light at the package's reading point (1/alpha = 128);
  H6  the leading order 9 pi / (4 (pi^2 - 9)) alpha^-1 = 1114 (Pirenne; Ore and Powell 1949; alpha from CODATA) as a
      separate target.

Run: python -m physics.tests.modem.demodulation.test_meeting_headings
"""
from __future__ import annotations

import math
import sys

from physics.data import codata, published
from physics.math import e8
from physics.modem.demodulation import meeting as D
from physics.modem.projection import fine_structure
from physics.modem.projection.reading_point import reading_point
from physics.modem.screen import photon
from physics.modem.screen import raster as E
from physics.modem.stack import headings as H
from physics.modem.stack import links as L
from physics.tests.targets import expected_failure, run_module

K_NET = 12             # the pair's move on the links, K (1, 1, 1, 1): the net's scale for counting (numerics)


def _alpha_package() -> float:
    return float(fine_structure(reading_point()))


def _volume_ratio() -> float:
    """N_3 on the net against the textbook's R_3 = pi^2 M^2 / 8, M = 2 sqrt 3 K: (8/3) R_3 = 4 pi^2 K^2."""
    return H.lights_at_rest(3, K_NET) / (4 * math.pi ** 2 * K_NET ** 2)     # the paper's pi


def _alpha_codata() -> float:
    return codata.value("fine-structure constant")[0]


# ================================================================================================ H1 the null list


def test_the_null_list_in_e12s_form() -> None:
    """H1 (a law of the package): over a whole period of every link order and from every start, no root's move is
    null in E12's form; under 't mod 4' the observer's null movers +-u2 (T = 0, run 2781) are spacelike in it,
    Q = |x|^2 > 0; under the default order every root moves along time or not at all (timelike or still)."""
    assert photon.null_movers() == sorted([E.U2POS, E.U2NEG])
    for order in L.ORDERS:
        assert H.null_roots(order) == [], order
    for a in (E.U2POS, E.U2NEG):
        for s in range(4):
            d = H.period_move(a, "t mod 4", s)
            assert sum(d) == 0 and H.form(d) > 0
    kinds = H.move_kinds(L.DEFAULT)
    assert set(kinds) <= {"timelike", "still"}, kinds


def test_every_hop_is_along_one_link() -> None:
    """Fact: tick by tick every hop g e_j lies on one link, null in E12's form (or still): nullness tick by tick says
    nothing; the period's sum is what moves."""
    for a in range(len(e8.ROOTS)):
        for j in range(4):
            step = tuple(int(E.HOP[a]) * int(k == j) for k in range(4))
            assert H.form(step) == 0


def test_a_root_at_e12_is_a_body() -> None:
    """H1 in the twelve-form reading: a state (A, p) null in G12 with A a root has Q(p) = -<A, A> = -2 < 0, timelike:
    a body; no root rides any null heading (checked on all 240 roots and null headings up to T = 4)."""
    for T in (1, 2, 3, 4):
        for p in H.null_headings(T):
            pt = tuple(int(x) for x in p)
            for r in e8.ROOTS:
                assert H.twelve_form(r, pt) == 2
    assert all(e8.inner(r, r) == 2 for r in e8.ROOTS)


def test_a_light_carries_weight_nought_and_is_c_odd() -> None:
    """Fact: a state null in G12 with a null heading has <A, A> = 0, so A = 0 (E8 is definite): a light's E8 content is
    a Cartan state, invisible to the day; the bracket's C takes H to -H, so a light is C-odd and n lights have
    C = (-1)^n."""
    for T in (1, 2, 3, 6):
        for p in H.null_headings(T):
            assert H.light_content_norm(tuple(int(x) for x in p)) == 0
    assert H.light_c_parity() == -1
    assert [D.lights_c_parity(n) for n in (1, 2, 3, 4)] == [-1, 1, -1, 1]


def test_the_eight_place_headings_never_make_three_lights() -> None:
    """Fact: the headings the places use, e_j and P e_j (links.heading, links.parity), point to the eight corners of a
    cube; no three of them balance (no three body diagonals of a cube lie in one plane), so with them only two lights
    back to back leave a pair at rest. A third light needs other null headings of the links' net."""
    hs = H.place_headings()
    assert len(hs) == 8 and all(H.form(h) == 0 for h in hs)
    assert H.balanced_triples(hs) == 0
    assert H.balanced_pairs(hs) == 4


# ================================================================================================ H2 C selection and counts


def test_target_no_one_light() -> None:
    """Target H2 (a pair at rest cannot make one photon): no null heading is K (1, 1, 1, 1), checked for K = 1..12."""
    for K in range(1, K_NET + 1):
        assert H.lights_at_rest(1, K) == 0


def test_target_para_goes_to_two_lights_with_headings() -> None:
    """Target H2 (Pirenne 1946, Wheeler 1946): para (C = +1) goes to two lights back to back: two null headings add to
    K (1, 1, 1, 1) for K = 1..12, and two C-odd lights are C-even."""
    assert all(H.lights_at_rest(2, K) > 0 for K in range(1, K_NET + 1))
    assert D.lights_c_parity(2) == D.PARA


def test_target_ortho_never_goes_to_two_lights_with_headings() -> None:
    """Target H2 (Landau 1948, Yang 1950): ortho (C = -1) never decays to two lights: two lights are C-even."""
    assert D.light_outcomes(D.ORTHO, K_NET).get(2, 0) == 0


def test_target_ortho_goes_to_three_lights_with_headings() -> None:
    """Target H2 (Ore and Powell 1949): ortho goes to three lights: three null headings of the links' net add to
    K (1, 1, 1, 1), and three lights are C-odd."""
    assert D.light_outcomes(D.ORTHO, K_NET).get(3, 0) > 0
    assert D.lights_c_parity(3) == D.ORTHO


# ================================================================================================ H3 phase space on the net


@expected_failure(lambda: f"the net's count is arithmetic, like the points on a sphere: at K = {K_NET} the bands' "
                  f"mean counts are {[round(b, 1) for b in H.dalitz_bands(K_NET, 3)]}; flat within ten per cent only at "
                  "some K (28: 24.8, 25.5, 25.8; sims/run2783)")
def test_target_three_lights_fill_the_dalitz_plot_uniformly() -> None:
    """Target H3 (Dalitz 1953; massless three-body phase space is flat in (E_1, E_2)): the count of three null headings
    by (T_1, T_2), averaged over each third of the plot in T_1, is the same within ten per cent.
    tolerance: 0.10 allows finite-K (K = 12) lattice binning variance across the three Dalitz bands."""
    bands = H.dalitz_bands(K_NET, 3)
    mean = sum(bands) / len(bands)
    assert all(abs(b / mean - 1) < 0.10 for b in bands), bands


@expected_failure(lambda: f"N_3({K_NET}) / (4 pi^2 K^2) = {_volume_ratio():.3f}: "
                  "the exact null shells of the net hold numbers of points that swing with K's arithmetic (0.08 to 1.68 "
                  "over K = 4 to 28, mean 0.78; least where K = 5 mod 6; sims/run2783)")
def test_target_three_light_phase_space_volume() -> None:
    """Target H3: R_3 = pi^2 M^2 / 8 (invariant three-body volume, massless): on the net, where Q = 0 is one value of an
    even form and the links' lattice has covolume sqrt 3 in (E, p), N_3(K) = (8/3) R_3 with M = 2 sqrt 3 K, i.e.
    4 pi^2 K^2; within five per cent.
    tolerance: 0.05 allows finite-K (K = 12) lattice-shell discretization error against the continuum R_3."""
    r = _volume_ratio()
    assert abs(r - 1) < 0.05, r


# ================================================================================================ H4 the two-light share


@expected_failure(lambda: f"with one coupling per light the two-light share among light outcomes is "
                  f"{D.para_two_light_share(_alpha_package(), K_NET, with_pairs=False):.6f}, but the zero day's 119 "
                  "other root pairs {c, -c} carry no light and no coupling: over everything the meeting changes "
                  f"{D.para_two_light_share(_alpha_package(), K_NET):.2e}")
def test_target_para_two_light_share_is_one() -> None:
    """Target H4 (QED): of what para's meeting at rest changes, two lights carry all, within 2e-6; alpha the package's
    1/128 at the reading point.
    tolerance: 2e-6 matches H4's QED four-photon branch (~1.4e-6)."""
    assert abs(D.para_two_light_share(_alpha_package(), K_NET) - 1) < 2e-6


# ================================================================================================ H5, H6 the rate ratio


@expected_failure(lambda: f"one coupling per light and the net's phase space give lambda_p/lambda_o = "
                  f"{D.rate_ratio(_alpha_package(), K_NET):.1f} at 1/alpha = 128 "
                  f"({D.rate_ratio(_alpha_codata(), K_NET):.1f} with CODATA's alpha): the phase-space ratio is "
                  "4/(pi M^2) = 1/(pi m^2); QED's squared amplitudes and spin counting, 9 pi^2/(4 (pi^2 - 9)) = 25.5 "
                  "of the leading order, are not in the package")
def test_target_the_positronium_rate_ratio_with_headings() -> None:
    """Target H5: lambda_p/lambda_o = 7990.9 / 7.0404 = 1135.0 (physics.data.published), within one error, with
    one coupling per light read at the reading point (1/alpha = 128).
    tolerance: 1 sigma propagated from physics.data.published rate uncertainties."""
    rp = published.row("positronium_para_decay_rate")
    ro = published.row("positronium_ortho_decay_rate")
    want = rp.value / ro.value
    rel_err = math.hypot(rp.err_plus / rp.value, ro.err_plus / ro.value)
    assert abs(D.rate_ratio(_alpha_package(), K_NET) / want - 1) <= rel_err


@expected_failure(lambda: f"{D.rate_ratio(_alpha_codata(), K_NET):.1f} with CODATA's alpha (phase space and one "
                  "coupling per light only)")
def test_target_the_rate_ratio_at_leading_order_with_headings() -> None:
    """Target H6: lambda_p/lambda_o = 9 pi / (4 (pi^2 - 9)) alpha^-1 = 1114 at QED's leading order (alpha CODATA
    2022), within one per cent, from the net's headings and one coupling per light.
    tolerance: 0.01 allows O(alpha) radiative corrections omitted by leading-order QED (~2%) and finite-K discretization (CODATA alpha rel error is ~1.5e-10)."""
    want = 9 * math.pi / (4 * (math.pi ** 2 - 9)) / _alpha_codata()     # the paper's pi
    assert abs(want - 1114) < 1
    assert abs(D.rate_ratio(_alpha_codata(), K_NET) / want - 1) < 0.01


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
