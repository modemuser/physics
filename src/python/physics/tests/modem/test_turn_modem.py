"""The full turn is one shared object (the owner, 15 Dec; run 2596).

The modem's part of tests/math/test_turn.py (18 Dec: math reads nothing of physics, and a test that reads the modem
stands under tests/modem); the math stays in tests/math/test_turn.py."""
from __future__ import annotations

import sys

import numpy as np

from physics.tests.targets import run_module


def test_the_counted_day_signs_included() -> None:
    """The lifted tick S on the 240 root vectors, signs included: S^DAY = 1."""
    from physics.math.counts import DAY
    from physics.modem.screen import feynman
    S = feynman.signed_tick(DAY)
    assert (np.linalg.matrix_power(S, DAY) == np.eye(len(S), dtype=np.int64)).all()


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
