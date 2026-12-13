"""Run 2329: what two connected E8s exchange between nucleons (physics.matter.nucleon_force)."""
from __future__ import annotations

import itertools
import sys
from fractions import Fraction

from physics.matter import nucleon_force as NF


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
    assert Fraction(1) == 1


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
        assert abs(NF.vector_over_scalar_depth(1.0, math.sqrt((4 / 3) / rv)) - rv) < 1e-12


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
    root plus the electron, minus it) arrives as nothing."""
    import itertools
    from fractions import Fraction as Fr
    from physics import e8, particles as PA
    from physics.modem import screen
    for r in e8.ROOTS:
        a = screen.arrives_as(r)
        if not a["mixed"]:
            assert a["form"] == a["count"]
        p = PA.particle(r)
        assert screen.charge_image(Fr(p.Y), Fr(p.T3), p.colour) == tuple(Fr(x) for x in a["links"])
    q = [(r, PA.particle(r)) for r in e8.ROOTS if PA.particle(r).name == "Q"]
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
    beaker = screen.arrives_as(tuple(5 * x for x in NF.protons()[0]))
    assert beaker["form"] == beaker["count"] == "light"
    hydrogen = tuple(x - y for x, y in zip(NF.protons()[0], NF.protons()[0]))
    assert screen.arrives_as(hydrogen)["form"] == "nothing"


def test_carriers_on_the_tick() -> None:
    """Run 2345: nucleon number is read along the steady line (H = -b, so b(r) = 2Y on every root); the kind-changing
    passing roots lie on the two-carrier (period 2), the 20 movers on the five-carrier (period 5)."""
    from physics import e8
    from physics.machine.tick import day_vector
    from physics.modem import modulation as mod
    b = day_vector()
    H = NF.nucleon_number_direction()
    assert H == tuple(-x for x in b)
    assert all(3 * NF.nucleon_number(r) == -e8.inner(r, b) for r in e8.ROOTS)
    pr = NF.passing_roots()
    assert len(pr["keep_kind"]) == 20 and len(pr["change_kind"]) == 2
    assert all(mod.period(v) == 5 and mod.brightness(v)[5] == 2 for v in pr["keep_kind"])
    assert all(mod.period(v) == 2 and mod.brightness(v)[2] == 2 for v in pr["change_kind"])


def main() -> int:
    for t in (test_the_nucleon_roots_read_number_kind_and_charge,
              test_the_nuclear_force_is_charge_independent_and_prefers_n_equal_z,
              test_summed_over_a_nucleus_the_terms_take_the_formulas_forms,
              test_one_coupling_read_twice_forces_the_core_and_leaves_one_ratio,
              test_what_passes_rides_the_carriers_and_what_arrives_is_a_body_only_with_both_kinds,
              test_what_arrives_is_a_charge_vector_read_two_ways,
              test_carriers_on_the_tick):
        t()
        print(f"ok {t.__name__}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
