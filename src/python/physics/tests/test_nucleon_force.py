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


def main() -> int:
    for t in (test_the_nucleon_roots_read_number_kind_and_charge,
              test_the_nuclear_force_is_charge_independent_and_prefers_n_equal_z,
              test_summed_over_a_nucleus_the_terms_take_the_formulas_forms):
        t()
        print(f"ok {t.__name__}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
