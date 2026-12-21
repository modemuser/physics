"""The day vector's sign follows the machine, not the coordinates (the sign rule of modem.stack.still_five).

The tick keeps one direction b and reverses one u2; each is fixed up to a sign. The sign was taken from the first
non-zero coordinate, which does not follow a change of the nine reflections' order: in 88 of the 256 orders b came
out opposite to the labels, and the direction that reads charge read neither +3Q nor -3Q. The sign is now taken
from the reader theta (the highest root, which every change of order keeps): <b, theta> > 0, <u2, theta> > 0.
"""
from __future__ import annotations

import os
import subprocess
import sys
import textwrap

from physics.math import e8
from physics.modem.stack import still_five as S
from physics.tests.targets import run_module

_PACKAGE_ROOT = os.path.abspath(os.path.join(os.path.dirname(__file__), *[os.pardir] * 4))

_CHECK = textwrap.dedent("""
    from physics.math import e8
    from physics.modem import kind
    from physics.modem.stack import still_five as S, two_fives as TF
    b, u2, _ = S._still()
    q = TF.charge_vector_thrice()
    bad = [r for r in e8.ROOTS if S._inner(q, r) != 3 * kind.particle(tuple(int(x) for x in r)).charge]
    print(S._inner(b, e8.THETA), S._inner(u2, e8.THETA), len(bad))
""")


def _under(order: tuple[int, ...]) -> tuple[str, ...]:
    env = dict(os.environ, PHYSICS_SET=f"reflection_order={order!r}")
    out = subprocess.run([sys.executable, "-c", _CHECK], env=env, capture_output=True, text=True, timeout=600,
                         cwd=_PACKAGE_ROOT)
    assert out.returncode == 0, out.stderr[-2000:]
    return tuple(out.stdout.split())


def test_the_default_order_reads_theta_positive() -> None:
    b, u2, _ = S._still()
    assert S._inner(b, e8.THETA) == 1 and S._inner(u2, e8.THETA) == 1


def test_under_an_order_that_broke_the_old_rule_charge_reads_three_q() -> None:
    """Under the order (0, 1, .., 8), one of the 88, the day vector and u2 have <., theta> = 1 and the direction
    that reads charge reads three times each root's charge (as the labels give it) on all 240 roots."""
    assert _under((0, 1, 2, 3, 4, 5, 6, 7, 8)) == ("1", "1", "0")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
