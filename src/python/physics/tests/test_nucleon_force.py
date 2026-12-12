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


def main() -> int:
    for t in (test_the_nucleon_roots_read_number_kind_and_charge,
              test_the_nuclear_force_is_charge_independent_and_prefers_n_equal_z,
              test_summed_over_a_nucleus_the_terms_take_the_formulas_forms,
              test_one_coupling_read_twice_forces_the_core_and_leaves_one_ratio):
        t()
        print(f"ok {t.__name__}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
