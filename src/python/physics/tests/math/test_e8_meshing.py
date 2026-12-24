"""How E8's days mesh (run 2895): the chapter, written first.

The owner: do E7 and E6 return after 24 and 20 ticks; three day lengths one level above the clocks of 2, 3 and 5; a
year of lcm(20, 24, 30)? Facts: a layer's own tick (its simple reflections once each) returns after 12 (E6), 18 (E7),
30 (E8); 20, 24 and 30 are all E8's (math.e8.days); their common period is 120 = 4 x 30 = 5 x 24 = 6 x 20. What
commutes with a day in the Weyl group is that day's own powers. Any two of the three can share the power they have in
common (30 and 24 a third, 24 and 20 a quarter turn, 30 and 20 a fifth): a pair is built for each. Not all three at
once: the shared quarter turn would commute with the third and the fifth, so with the whole day of 30, whose powers
hold no element of order 4. Nor inside one E9 (the owner's question): its group is
E8's with shifts along delta, and dropping the shift keeps every shared power.
"""
from __future__ import annotations

import importlib
import sys

import numpy as np

from physics.tests.targets import run_module


def _m():
    return importlib.import_module("physics.math.e8.meshing")


def test_the_layers_ticks_return_after_twelve_eighteen_thirty() -> None:
    assert {n: _m().tick_order(n) for n in (6, 7, 8)} == {6: 12, 7: 18, 8: 30}


def test_the_common_period_is_a_hundred_and_twenty() -> None:
    assert _m().year() == (120, {30: 4, 24: 5, 20: 6})


def test_any_two_days_share_a_power() -> None:
    m = _m()
    assert m.SHARED == {(30, 24): 3, (24, 20): 4, (30, 20): 5}
    for (a, b), q in {(30, 24): 3, (24, 20): 4, (30, 20): 5}.items():
        u, v = m.meshed(a, b)
        assert (m.day_length(u), m.day_length(v)) == (a, b)
        s = np.linalg.matrix_power(u, a // q)
        assert m.order(s) == q and any(
            np.array_equal(s, np.linalg.matrix_power(v, (b // q) * k)) for k in range(1, q))


def test_only_a_days_own_powers_commute_with_it() -> None:
    m = _m()
    for d in (20, 24, 30):
        assert m.commutant_dimension(d) == 8                 # the field Q(zeta_d) itself
        assert m.roots_of_unity_in_field(d) == d             # its elements of finite order: the d powers of the day


def test_the_three_do_not_mesh_at_once() -> None:
    assert not _m().three_can_mesh()


def test_nor_inside_one_e9() -> None:
    """dropping the shift along delta carries E9's group onto E8's, products to products, so days that shared powers
    in E9 would share them in E8; a finite order survives the dropping (a pure shift has none)"""
    m = _m()
    assert m.dropping_the_shift_keeps_products()
    assert m.a_pure_shift_has_no_finite_order()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
