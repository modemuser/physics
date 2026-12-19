"""E16's stretch on its eight null links (observer.spacetime.stretch, run 2412)."""
from __future__ import annotations

import sys

import os

import numpy as np

from physics.math.e8 import series
from physics.modem import modulation
from physics.observer.spacetime import stretch as St

TICK = modulation.tick_nodes()     # the tick, as the modem hands it up

UP = tuple(range(10, 17))
ORDERS = {"tick, then s10..s16": TICK + UP, "tick, then s16..s10": TICK + UP[::-1],
          "s10..s16, then tick": UP + TICK, "s16..s10, then tick": UP[::-1] + TICK}


def test_forward_and_backward_sit_at_the_two_ends_of_the_links() -> None:
    """Run 2412 (CRY-NEW-206): E16's turn stretches by lambda_16 = series.stretch_exact(16) (CRY-NEW-58); with the tick
    then s10..s16, the forward-growing direction on the eight links is (lambda^-7, .., lambda^-1, 1) and the
    backward-growing one its mirror (1, lambda^-1, .., lambda^-7): forward growth piles on the far links, backward growth
    on ours (n_1 = -delta to n_4, E12's)."""
    lam, vp, vm = St.stretch_on_links(16, ORDERS["tick, then s10..s16"])
    assert abs(lam - series.stretch_exact(16)) < 1e-12
    expect = np.array([lam ** (k - 7) for k in range(8)])
    assert np.allclose(np.abs(vp), expect, atol=1e-9) and np.allclose(np.abs(vm), expect[::-1], atol=1e-9)


def test_which_end_is_ours_depends_on_the_order_above_the_stack() -> None:
    """The share of the forward-growing direction on our four links, by the order of the reflections above E9:
    1/(1 + lambda_16^4) with the tick then s10..s16, and its mirror lambda_16^4/(1 + lambda_16^4) with s16..s10 then
    the tick (about three quarters of forward growth stays on our stage, three quarters of backward growth goes to the
    other links, the hunch of run 2412). Reversed orders swap forward and backward shares. The machine fixes the tick's
    order, not this one."""
    lam = series.stretch_exact(16)
    results = {k: St.stretch_on_links(16, o) for k, o in ORDERS.items()}
    fwd = {k: St.share_on_stage(v[1]) for k, v in results.items()}
    bwd = {k: St.share_on_stage(v[2]) for k, v in results.items()}
    assert abs(fwd["tick, then s10..s16"] - 1 / (1 + lam ** 4)) < 1e-9
    assert abs(fwd["s16..s10, then tick"] - lam ** 4 / (1 + lam ** 4)) < 1e-9
    assert abs(fwd["tick, then s10..s16"] - bwd["s16..s10, then tick"]) < 1e-9
    assert abs(fwd["tick, then s16..s10"] - bwd["s10..s16, then tick"]) < 1e-9
    assert abs(bwd["tick, then s16..s10"] - fwd["s10..s16, then tick"]) < 1e-9
    assert round(fwd["tick, then s16..s10"], 3) == 0.667
    assert round(fwd["s10..s16, then tick"], 3) == 0.43
    assert fwd["tick, then s10..s16"] < fwd["s10..s16, then tick"] < 0.5 < fwd["tick, then s16..s10"] < fwd["s16..s10, then tick"]


def test_space_time_takes_its_tick_through_the_modem() -> None:
    """No module of space-time imports the machine: the tick reaches space-time only through the modem."""
    here = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "..", "observer", "spacetime")
    for f in sorted(os.listdir(here)):
        if f.endswith(".py"):
            src = open(os.path.join(here, f)).read()
            assert "physics.machine" not in src and "from physics import machine" not in src, f


def main() -> int:
    for t in (test_forward_and_backward_sit_at_the_two_ends_of_the_links,
              test_which_end_is_ours_depends_on_the_order_above_the_stack,
              test_space_time_takes_its_tick_through_the_modem):
        t()
        print("ok", t.__name__)
    return 0


if __name__ == "__main__":
    sys.exit(main())
