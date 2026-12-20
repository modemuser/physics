"""Run 2329: what two connected E8s exchange between nucleons (physics.observer.nuclei.force.exchange)."""
from __future__ import annotations

import itertools
import sys

from physics.observer.nuclei.force import exchange as NF
from physics.tests.targets import expected_failure, run_module
from physics.observer import dictionary


def test_the_nucleon_roots_read_number_kind_and_charge() -> None:
    """Every nucleon root has nucleon number 1; kind is +1 on protons, -1 on neutrons; light's charge is (b + tau)/2."""
    p, n = NF.protons(), NF.neutrons()
    assert len(p) == len(n) == 10
    assert all(NF.nucleon_number(r) == 1 for r in p + n)
    assert all(NF.kind(r) == 1 for r in p) and all(NF.kind(r) == -1 for r in n)
    assert all(NF.charge(r) == (NF.nucleon_number(r) + NF.kind(r)) / 2 for r in p + n)


def test_the_nuclear_force_is_charge_independent_and_prefers_n_equal_z() -> None:
    """On every pair of nucleon roots: rank 1 along b repels pp, pn, nn alike; rank 2 along b attracts them alike at 3/4;
    rank 1 along kind repels pp and nn and attracts pn; light pushes pp only."""
    p, n = NF.protons(), NF.neutrons()
    want = {("b", 1): (1, 1, 1), ("b", 2): (-0.75, -0.75, -0.75), ("tau", 1): (1, -1, 1), ("q", 1): (1, 0, 0)}
    for (rd, k), (pp, pn, nn) in want.items():
        for a, b in itertools.combinations(p + n, 2):
            got = NF.pair(a, b, rd, k)
            exp = pp if (a in p and b in p) else nn if (a in n and b in n) else pn
            assert abs(got - exp) < 1e-12, (rd, k, got, exp)


def test_summed_over_a_nucleus_the_terms_take_the_formulas_forms() -> None:
    """Over the pairs of Z protons and N neutrons: b at rank 1 gives A(A - 1)/2, kind ((N - Z)^2 - A)/2, light Z(Z - 1)/2."""
    for z, n in ((1, 1), (2, 2), (8, 8), (26, 30), (82, 126)):
        a = z + n
        assert NF.nucleus_sum(z, n, "b", 1) == a * (a - 1) / 2
        assert NF.nucleus_sum(z, n, "tau", 1) == ((n - z) ** 2 - a) / 2
        assert NF.nucleus_sum(z, n, "q", 1) == z * (z - 1) / 2
    for z, n in ((1, 1), (2, 2), (3, 5)):  # the count against the pairs one by one
        for reading in ("b", "tau", "q"):
            assert NF.nucleus_sum(z, n, reading, 1) == NF.nucleus_sum_by_pairs(z, n, reading, 1)


def test_one_coupling_read_twice_forces_the_core_and_leaves_one_ratio() -> None:
    """Run 2330: with one coupling along b, V = g^2 (e^{-m_v r} - (3/4) e^{-m_s r})/r is repulsive at short range for
    any masses; it has an attractive tail iff m_s < m_v, changing sign at ln(4/3)/(m_v - m_s); in bulk it binds iff
    m_v/m_s > 2/sqrt3; the walk's shells (r_v in [0.80, 0.85]) ask m_v/m_s in [1.252, 1.291]."""
    import math
    assert NF.scalar_over_vector() == 0.75
    for ms, mv in ((1.0, 1.0), (1.0, 1.2), (1.0, 1.5), (1.0, 0.8)):
        assert NF.potential(1e-3, ms, mv) > 0
        tail = any(NF.potential(0.01 * i, ms, mv) < 0 for i in range(1, 1000))
        assert tail == (ms < mv)
        if ms < mv:
            r0 = NF.core_radius(ms, mv)
            assert abs(NF.potential(r0, ms, mv)) < 1e-12 and abs(r0 - math.log(4 / 3) / (mv - ms)) < 1e-12
    t = 2 / math.sqrt(3)
    assert NF.binds_in_bulk(1.0, t + 1e-9) and not NF.binds_in_bulk(1.0, t - 1e-9)
    for rv in (0.80, 0.85):
        mv = math.sqrt((4 / 3) / rv)
        assert abs(NF.vector_over_scalar_depth(1.0, mv) - rv) < 1e-12
        assert NF.binds_in_bulk(1.0, mv)


def test_what_passes_rides_the_carriers_and_what_arrives_is_a_body_only_with_both_kinds() -> None:
    """Run 2331. Between nucleon roots pass exactly the 20 movers (kind kept, all on the five-carrier) and the two W
    roots +-c (kind changed, all on the two-carrier); nucleon number H is all steady (|H|^2 = 30), the changer all on
    the two-carrier. Through the screen the movers arrive as zero; every proton root as (0, 0, 0, -1) and every neutron
    root as (-1, -1, -1, 1), both null; every pp and nn pair stays null, every pn pair is time-like; Z protons and N
    neutrons arrive with norm -6 Z N, helium-3 as (-1, -1, -1, -1), the body at rest."""
    import itertools
    from physics.modem import screen
    pr = NF.passing_roots()
    assert len(pr["keep_kind"]) == 20 and len(pr["change_kind"]) == 2
    assert all(NF.carriers(m) == {1: 0, 2: 0, 3: 0, 5: 2} for m in pr["keep_kind"])
    assert all(NF.carriers(w) == {1: 0, 2: 2, 3: 0, 5: 0} for w in pr["change_kind"])
    assert NF.carriers(NF.nucleon_number_direction()) == {1: 30, 2: 0, 3: 0, 5: 0}
    assert all(all(x == 0 for x in screen.pi5(m)) for m in pr["keep_kind"])
    p, n = NF.protons(), NF.neutrons()
    assert {screen.pi5(r) for r in p} == {(0, 0, 0, -1)} and {screen.pi5(r) for r in n} == {(-1, -1, -1, 1)}

    def kind_of(a: tuple[int, ...], b: tuple[int, ...]) -> str:
        return screen.causal_kind(tuple(x + y for x, y in zip(screen.pi5(a), screen.pi5(b))))

    assert {kind_of(a, b) for a, b in itertools.combinations(p, 2)} == {"null"}
    assert {kind_of(a, b) for a, b in itertools.combinations(n, 2)} == {"null"}
    assert {kind_of(a, b) for a in p for b in n} == {"time-like"}
    assert all(NF.link_norm(z, k) == -6 * z * k for z in range(9) for k in range(9))
    assert NF.on_the_links(2, 1) == (-1, -1, -1, -1)


def test_what_arrives_is_a_charge_vector_read_two_ways() -> None:
    """Run 2332. The reading 'one link light, more a body' as code (modem.screen.arrives_as), on everything the screen
    shows: the two readings (the links' form, the count of links used) agree exactly where no link is stepped backward;
    the image of every root is its charges, Y (-1, -1, -1, 0) + T3 (1, 1, 1, -2) + colour on three links; colour-singlet
    left-handed uud and udd arrive as the proton and neutron roots; a beaker of protons arrives light; hydrogen (proton
    root plus the electron, minus it) arrives as nothing. All in one frame (frames=1); the default is four frames."""
    import itertools
    from fractions import Fraction as Fr
    from physics.math import e8, kind as PA
    from physics.modem import screen
    for r in e8.ROOTS:
        a = screen.arrives_as(r, frames=1)
        if not a["mixed"]:
            assert a["form"] == a["count"]
        p = PA.particle(r)
        assert screen.charge_image(Fr(p.Y), Fr(p.T3), p.colour) == tuple(Fr(x) for x in a["links"])
    q = [(r, PA.particle(r)) for r in e8.ROOTS if dictionary.name(PA.particle(r)) == "Q"]
    up = [x for x in q if x[1].charge == Fr(2, 3)]
    dn = [x for x in q if x[1].charge == Fr(-1, 3)]

    def triple_images(a_set, b_set, c_set):  # type: ignore[no-untyped-def]
        out = set()
        for a, b, c in itertools.product(a_set, b_set, c_set):
            if len({a[1].colour, b[1].colour, c[1].colour}) == 3 and a[0] != b[0]:
                out.add(tuple(x + y + z for x, y, z in zip(screen.pi5(a[0]), screen.pi5(b[0]), screen.pi5(c[0]))))
        return out

    assert triple_images(up, up, dn) == {screen.pi5(NF.protons()[0])}
    assert triple_images(up, dn, dn) == {screen.pi5(NF.neutrons()[0])}
    from physics.observer.nuclei import seesaws
    beaker = screen.arrives_as(tuple(5 * x for x in NF.protons()[0]), frames=1)
    assert beaker["form"] == beaker["count"] == "light"
    sl = seesaws.all_slots()
    k0 = next(k for k in sl if tuple(seesaws.proton(k)) == NF.protons()[0])
    k1 = next(k for k in sl if k != k0)
    for e_root in (seesaws.electron(k0), seesaws.electron(k1)):
        hydrogen = tuple(x + y for x, y in zip(NF.protons()[0], e_root))
        assert screen.arrives_as(hydrogen, frames=1)["form"] == "nothing"


def test_carriers_on_the_tick() -> None:
    """Run 2345: nucleon number is read along the steady line (H = -b, so b(r) = 2Y on every root); the kind-changing
    passing roots lie on the two-carrier (period 2), the 20 movers on the five-carrier (period 5)."""
    from physics.math import e8
    from physics.modem.day_sums import day_vector
    from physics.modem import modulation as mod
    b = day_vector()
    H = NF.nucleon_number_direction()
    assert H == tuple(-x for x in b)
    assert all(3 * NF.nucleon_number(r) == -e8.inner(r, b) for r in e8.ROOTS)
    pr = NF.passing_roots()
    assert len(pr["keep_kind"]) == 20 and len(pr["change_kind"]) == 2
    assert all(mod.period(v) == 5 and mod.brightness(v)[5] == 2 for v in pr["keep_kind"])
    assert all(mod.period(v) == 2 and mod.brightness(v)[2] == 2 for v in pr["change_kind"])


def test_the_tick_carriers_of_the_nuclear_force() -> None:
    """Run 2345 (out.txt): the five places each show {steady 6/5, five-carrier 4/5}; the 20 movers are one brightness
    class (0, 0, 0, 2) of period 5, split over the five-carrier's two planes as 1 -/+ 1/sqrt5 (ten each way); the
    nucleon number is -1/3 of the day's reading f on all 212 roots with f != 0 and 0 on the 28 with f = 0."""
    from fractions import Fraction as F
    assert all(NF.carriers(h) == {1: F(6, 5), 2: 0, 3: 0, 5: F(4, 5)} for h in NF._objects()[0])
    assert NF.mover_classes() == {((1, 0), (2, 0), (3, 0), (5, 2)): (20, 5)}
    lo, hi = 1 - 5 ** -0.5, 1 + 5 ** -0.5
    sp = [NF.five_carrier_plane_split(v) for v in NF.passing_roots()["keep_kind"]]
    assert sum(abs(s[1] - lo) < 1e-9 and abs(s[2] - hi) < 1e-9 for s in sp) == 10
    assert sum(abs(s[1] - hi) < 1e-9 and abs(s[2] - lo) < 1e-9 for s in sp) == 10
    assert abs(sum(NF.five_carrier_plane_split(NF.passing_roots()["keep_kind"][0]).values()) - 2) < 1e-9
    nn = NF.nucleon_number_against_f()
    assert nn["ratio"] == {F(-1, 3): 212} and nn["at_f_zero"] == {F(0): 28}


def test_the_swap_on_clusters_of_nucleon_roots() -> None:
    """Run 2347 (out.txt): 22 carriers between nucleon roots; 11, 20, 10 clusters of 2, 3, 4; the swap with the
    bracket's signs is symmetric, with largest eigenvalue 1 for deuteron, pp, nn and sqrt3 for triton and helium-3.
    (Helium-4's 2 sqrt2 takes 40 s and is run in the run's folder.) The gains against the deuteron's as binding ratios
    are the target test_the_swap_gives_the_light_nuclei_bindings."""
    import math
    assert len(NF.carrier_roots()) == 22 and len(NF.nucleon_roots()) == 20
    assert [len(NF.clusters(a)) for a in (2, 3, 4)] == [11, 20, 10]
    for z, n, g in ((1, 1, 1.0), (2, 0, 1.0), (0, 2, 1.0), (1, 2, math.sqrt(3)), (2, 1, math.sqrt(3))):
        assert abs(NF.cluster_gain(z, n) - g) < 1e-9, (z, n)
    top, bot, asym = NF.swap_spectrum(NF.swap_operator(NF.clusters(4)[0], 2))
    assert asym == 0 and abs(top + bot) < 1e-9 and abs(top - 2 * math.sqrt(2)) < 1e-9


@expected_failure("the swap's largest eigenvalues against the deuteron's are 1.73, 1.73 and 2.83 for triton, helium-3 "
                  "and helium-4; the measured binding ratios are 3.8, 3.5 and 12.7 (run 2347)")
def test_the_swap_gives_the_light_nuclei_bindings() -> None:
    """Target (IAEA bindings, data.iaea): the swap's largest eigenvalue on a cluster, against the deuteron's,
    gives the measured binding of triton, helium-3 and helium-4 against the deuteron's, within a tenth."""
    from physics.data import iaea
    deuteron = iaea.binding(1, 1)
    for z, n in ((1, 2), (2, 1), (2, 2)):                       # helium-4's gain (40 s) only once the others hold
        ratio = NF.cluster_gain(z, n) / NF.cluster_gain(1, 1)
        seen = iaea.binding(z, n) / deuteron
        # tolerance: 0.1 (10%), coarse leading-order check on the unscaled swap eigenvalue ratio (IAEA error < 2e-7)
        assert abs(ratio / seen - 1) < 0.1, (z, n, ratio, seen)


def test_holons_holding_a_nucleon_or_a_deuteron() -> None:
    """Run 2347 part 2 (out2.txt): 30 deuteron pairs fit one holon; the gain falls as holons take deuterons: deuteron
    1, 0 (k = 0, 1); triton and helium-3 sqrt3, 1; helium-4 k = 2 gives 1."""
    import math
    assert len(NF.deuteron_pairs()) == 30
    assert NF.holon_gain(1, 1, 0) == 1.0 and NF.holon_gain(1, 1, 1) == 0.0
    for z, n in ((1, 2), (2, 1)):
        assert abs(NF.holon_gain(z, n, 0) - math.sqrt(3)) < 1e-9 and NF.holon_gain(z, n, 1) == 1.0
    assert NF.holon_gain(2, 2, 2) == 1.0


def test_what_one_holon_holds_is_what_brackets_into_one_root() -> None:
    """Run 2356 (out.txt, results.json): one nucleon (10 of 10 each kind) or one proton with one neutron (30 of 100)
    total a root and nest into one root; no larger set of nucleon roots does (least |total|^2: 4 for two of a kind,
    6 for 2+2, 12 for 3+3). The proton root is the sum of 90 coloured triples of charges 2/3, 2/3, -1/3, all nestable
    (u u X 6, u Q d 49, Q u d 17, Q Q Q 18), the neutron root of 84 (u Q d 40, u d Q 26, Q Q Q 18); by the names
    u u d and u d d there are none."""
    from fractions import Fraction as F
    from physics.observer.nuclei import one_holon as B
    assert B.nests([NF.protons()[0]]) == 1
    assert B.nucleon_sets(0, 1) == (10, 10, 2, 10) and B.nucleon_sets(1, 0) == (10, 10, 2, 10)
    assert B.nucleon_sets(1, 1) == (30, 30, 2, 100)
    for z, n, mn, cnt in ((0, 2, 4, 45), (1, 2, 4, 450), (2, 0, 4, 45), (2, 1, 4, 450), (2, 2, 6, 2025),
                          (3, 3, 12, 14400)):
        assert B.nucleon_sets(z, n) == (0, 0, mn, cnt), (z, n)
    assert B.named_quark_triples(NF.protons()[0], ("u", "u", "d")) == (0, 0)
    assert B.named_quark_triples(NF.neutrons()[0], ("u", "d", "d")) == (0, 0)
    assert B.coloured_roots_by_charge()[F(2, 3)] == {"u": 15, "Q": 15}
    tot, nest, found = B.quark_triples(NF.protons()[0], (F(2, 3), F(2, 3), F(-1, 3)))
    assert (tot, nest) == (90, 90)
    assert found == {("u", "u", "X", True): 6, ("u", "Q", "d", True): 49, ("Q", "u", "d", True): 17,
                     ("Q", "Q", "Q", True): 18}
    tot, nest, found = B.quark_triples(NF.neutrons()[0], (F(2, 3), F(-1, 3), F(-1, 3)))
    assert (tot, nest) == (84, 84)
    assert found == {("u", "Q", "d", True): 40, ("u", "d", "Q", True): 26, ("Q", "Q", "Q", True): 18}


def test_cluster_orbits_and_isospin_symmetry_give_the_same_gain() -> None:
    """Guard: the symmetry group generated by the 20 mover reflections and negation partitions clusters(2..4) into
    2, 1, 1 orbits of sizes [10, 1], [20], [10]; evaluating one representative per orbit with (z, n) canonicalized
    to z <= n (W-reflection isospin symmetry) matches cluster_gain_all(z, n) for (1,1), (2,0), (0,2), (1,2), and
    isospin symmetry holds for (2,1) vs (1,2) on cluster_gain and on one 3-cluster swap spectrum."""
    assert [sorted((len(o) for o in NF.cluster_orbits(a)), reverse=True) for a in (2, 3, 4)] == [[10, 1], [20], [10]]
    assert [sum(len(o) for o in NF.cluster_orbits(a)) for a in (2, 3, 4)] == [len(NF.clusters(a)) for a in (2, 3, 4)]
    for z, n in ((1, 1), (2, 0), (0, 2), (1, 2)):
        assert abs(NF.cluster_gain(z, n) - NF.cluster_gain_all(z, n)) < 1e-12, (z, n)
    assert NF.cluster_gain(2, 1) == NF.cluster_gain(1, 2)
    pos = NF.clusters(3)[0]
    s1, s2 = NF.swap_spectrum(NF.swap_operator(pos, 1)), NF.swap_spectrum(NF.swap_operator(pos, 2))
    assert abs(s1[0] - s2[0]) < 1e-12 and abs(s1[1] - s2[1]) < 1e-12 and s1[2] == s2[2] == 0


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
