"""The march of a body in E_n (run 2307): a body's roots carried up to E_n by its four frames, and its day there.
Moved from physics.observer on 14 Dec (run 2426): it joins the machine's roots and day to E_n's vectors, the modem's
place.
"""
from __future__ import annotations

from physics.machine.tick import DAY  # a 30 is the day: thirty ticks
from physics.math.counts import RANK


# ---------------------------------------------------------------------------------------------------------------
# The march in the boost plane (run 2307). A body x_0 = w + sum of its roots (carried by its four frames). Its day:
#   (A) E9's march carried up: x_D = x_0 - F D delta, delta = a_9 + theta (CRY-056: (alpha, n) -> (alpha, n - f));
#   (B) E_n's own day: x_D = T_n^(30 D) x_0.

def embed(root, n: int = 12):
    """An E8 root (simple-root coordinates) as a vector of E_n."""
    import numpy as np
    return np.array(list(root) + [0] * (n - RANK), dtype=float)


def body_vector(roots, n: int = 12):
    """x_0 = w + sum of the roots: a body carried by its four frames."""
    import numpy as np
    from physics.observer.spacetime import observer_time
    return np.array(observer_time(n)[0], dtype=float) + sum((embed(r, n) for r in roots), np.zeros(n))


def march(x0, F: int, days: float, n: int = 12):
    """(A): x_0 - F D delta."""
    import numpy as np
    from physics.observer.spacetime import delta
    return np.asarray(x0, float) - F * days * np.array(delta(n), dtype=float)


def day_turns(x0, days: int, n: int = 12, order: tuple[int, ...] | None = None):
    """(B): T_n^(30 D) x_0."""
    import numpy as np
    from physics.math.e8.en import coxeter
    _, T = coxeter(n, order)
    return np.linalg.matrix_power(T, DAY * days) @ np.asarray(x0, float)
