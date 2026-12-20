"""The Goldstone the W eats, counted on E8's roots; what alpha(0) allows of extra charged states (run 2544)."""
from __future__ import annotations

from physics.observer import dictionary
from physics import config

import math
from fractions import Fraction

from physics.data import codata
from physics.math.e8 import inner
from physics.modem import projection
from physics.modem.translation import screening as SC
from physics.observer.particles import goldstones as G
from physics.data import pdg as M
from physics.modem.projection.reading_point import reading_point

BUDGET = config.get("alpha_one_loop_budget")


def test_the_w_roots_link_each_doublet_root_to_one_other() -> None:
    """Two W roots (Q = +-1). Each of the 40 doublet roots has exactly one W root alpha with <alpha, beta> = -1, and
    alpha + beta is a doublet root on the same ring places: 40 links, each from a neutral root to a charged one."""
    w = G.w_roots()
    assert sorted(p.charge for p in w) == [-1, 1]
    d = G.doublet_roots()
    assert len(d) == 40
    links = G.w_links()
    assert len(links) == 40
    for a, b, c in links:
        assert inner(a.root, b.root) == -1 and c in d and c.places == b.places
        assert {b.charge, c.charge} in ({0, 1}, {0, -1})
    assert sorted(sum(1 for a, b, c in links if b == x) for x in d) == [1] * 40
    assert sum(1 for p in d if p.charge == 0) == 20
    assert sum(1 for p in d if p.charge == -1) == 10 and sum(1 for p in d if p.charge == 1) == 10


def test_ten_complex_doublets_four_in_families_six_higgs_shaped() -> None:
    """The 40 roots are 20 opposite pairs, 10 complex doublets, one per pair of ring places; with k0 = 0 set aside
    4 are the families' L, 6 are Higgs-shaped (both places other than k0)."""
    ds = G.complex_doublets()
    assert len(ds) == 10 and len({d.places for d in ds}) == 10
    assert all(len(d.places) == 2 for d in ds)
    fam = [d for d in ds if G.in_a_family(d, 0)]
    higgs = G.higgs_shaped_doublets(0)
    assert len(fam) == 4 and len(higgs) == 6
    assert all(0 not in d.places for d in higgs)


def test_the_w_pair_eats_one_charged_complex_scalar_whatever_the_doublet() -> None:
    """For every neutral doublet root beta0 (a vev direction), the W's two roots carry +-beta0 to exactly one pair of
    opposite charged roots: one complex charged scalar per W pair. Its Tr Q^2 over its two roots is 2 = Tr Q^2 over the
    W roots, and as a complex scalar it counts 2/2 = 1: the 1/3 in -21/4 is a count on roots."""
    for b0 in G.neutral_doublet_roots():
        e = G.eaten(b0)
        assert len(e) == 2 and e[0].root == tuple(-x for x in e[1].root)
        assert all(abs(p.charge) == 1 for p in e)
        assert G.goldstone_charge_trace(b0) == 2 == G.w_charge_trace() == SC.gauge_root_trace(dictionary.kind_of_name("W"), SC.photon_charge)
    assert G.eaten_complex_scalars() == 1
    assert G.w_weight_from_the_goldstone_roots(SC.spin_weight) == Fraction(-21, 4) == SC.w_weight()


def _room_and_masses():
    from physics.tests.observer.atoms.test_alpha_from_the_hinge import _pairs_and_scales
    pairs, m = _pairs_and_scales()
    inv128 = 1 / float(projection.fine_structure(reading_point()))
    inv0 = SC.inverse_alpha_at_zero_read_by_the_modem(inv128, m["Z"], pairs, m["W"])
    target = 1 / codata.value("fine-structure constant")[0]
    return G.alpha_zero_room(inv0, target, BUDGET), m


def test_alpha_at_zero_bounds_extra_light_charged_scalars() -> None:
    """A charged complex scalar weighs 1/4 of a Dirac pair; lighter than M_Z it adds (1/4)/(3 pi) ln(M_Z^2/m^2) to
    1/alpha(0), heavier it adds nothing. With 0.008 of room: one must be heavier than 0.86 M_Z, the five uneaten of the
    six Higgs-shaped doublets heavier than 0.97 M_Z at one mass, and at m = M_W at most one."""
    room, m = _room_and_masses()
    assert 0.007 < room < 0.009, room
    w = G.charged_scalar_weight(SC.spin_weight)
    assert w == Fraction(1, 4)
    one = G.lightest_allowed(m["Z"], float(w), room)
    assert 0.85 < one / m["Z"] < 0.87, one / m["Z"]
    k = len(G.higgs_shaped_doublets(0)) - G.eaten_complex_scalars()
    assert k == 5
    five = G.lightest_allowed(m["Z"], k * float(w), room)
    assert 0.96 < five / m["Z"] < 0.98, five / m["Z"]
    assert G.most_allowed_at(m["W"], m["Z"], float(w), room) == 1
    assert G.most_allowed_at(m["Z"], m["Z"], float(w), room) is None   # decoupled: alpha(0) does not see it


def test_alpha_at_zero_and_a_sequential_fourth_family() -> None:
    """The fourth family's charged Dirac pairs weigh half its Tr Q^2 over its sixteen roots: 8/3. Lighter than M_Z at
    one mass it must lie above 0.98 M_Z; at M_W it adds 0.07 and is excluded; above M_Z alpha(0) does not see it."""
    room, m = _room_and_masses()
    w4 = G.family_weight(SC.spin_weight, 0)
    assert G.family_charge_trace(0) == 2 * w4 and SC.charges_squared_per_family(0)[1] == G.family_charge_trace(0)
    assert w4 == Fraction(8, 3)
    four = G.lightest_allowed(m["Z"], float(w4), room)
    assert 0.98 < four / m["Z"] < 0.995, four / m["Z"]
    at_w = SC.modem_screening(m["Z"], [(m["W"], float(w4))])
    assert 0.06 < at_w < 0.08, at_w
    assert SC.modem_screening(m["Z"], [(1.01 * m["Z"], float(w4))]) == 0.0


def main() -> int:
    for name, fn in list(globals().items()):
        if name.startswith("test_") and callable(fn):
            fn()
            print("ok", name, flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
