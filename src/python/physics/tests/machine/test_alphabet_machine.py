"""The alphabet (physics.math.alphabet, 14 Dec): the four durations live in one place, and the package writes them by name.

The machine's part of tests/math/test_alphabet.py (18 Dec: math reads nothing of physics, and a test that reads the
machine stands under tests/machine); the math stays in tests/math/test_alphabet.py."""
from __future__ import annotations

import sys

from physics.tests.targets import run_module


def test_the_old_aliases_are_gone() -> None:
    """BODY and THIRD were second names of the year and the hour; one name each is left."""
    from physics.machine import tick
    assert not hasattr(tick, "BODY") and not hasattr(tick, "THIRD")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
