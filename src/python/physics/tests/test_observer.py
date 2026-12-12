"""Tests for physics.observer: the observer's depth, shares, counts and the light mass agree with hinge and membrane."""
from __future__ import annotations

import math
from fractions import Fraction

from .. import hinge, membrane, observer as OB


def test_depth_shares_counts_agree() -> None:
    for E, Q in ((1, 2), (3, 5), (1, 99), (7, 7)):
        o, h = OB.from_counts(E, Q), hinge.from_counts(E, Q)
        assert abs(o.u - float(h.u)) < 1e-12 and abs(o.alpha - float(h.alpha)) < 1e-12
        assert abs(o.interval - float(h.interval)) < 1e-12 and abs(o.count_ratio - Q / E) < 1e-9
        assert abs(o.angle_per_tick - float(h.alpha * h.omega)) < 1e-12
        assert abs(o.light_mass() - membrane.light_mass_from_counts(E, Q)) < 1e-12


def test_thirds_and_turns() -> None:
    t = OB.from_u(OB.THIRDS_U)
    assert abs(t.angle_per_tick - 2 / 9) < 1e-12 and abs(t.light_mass() - 8 / 9 * math.sqrt(242 / 5)) < 1e-12
    lam = OB.stretch(12)
    assert abs(lam - 1.2612309611) < 1e-9
    o = OB.after_turns(30, 12)
    assert abs(o.count_ratio - lam ** 60) / lam ** 60 < 1e-9 and abs(o.y - 30 * math.log(lam)) < 1e-12


if __name__ == "__main__":
    for name in ("test_depth_shares_counts_agree", "test_thirds_and_turns"):
        globals()[name](); print("ok", name)
