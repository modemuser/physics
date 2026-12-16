"""Two turns of E8's Weyl group and the four images of a root under the turn of four (run 2771, out of the tick's label
file).

    turn_of_three   P = s_7 s_8 (s_7 first): order 3 [L CRY-809]
    turn_of_four    C4 = s_0 s_8 s_7 = s_theta s_8 s_7 (s_7 first): order 4 [C CRY-1468, CRY-1470]
    generations     C4^i alpha, i = 0..3 (for a matter root, its four generations)

Words of E8's reflections; reads E8 only.
"""
from __future__ import annotations

import numpy as np
from numpy.typing import NDArray

from physics.math.e8 import S, Root, act


def turn_of_three() -> NDArray[np.int64]:
    """P = s_7 s_8 (s_7 first): the turn of three on the generations; order 3 [L CRY-809]."""
    return S[7] @ S[8]


def turn_of_four() -> NDArray[np.int64]:
    """C4 = s_0 s_8 s_7 = s_theta s_8 s_7 (s_7 first): order 4 [C CRY-1468, CRY-1470]."""
    return S[0] @ S[8] @ S[7]


def generations(root: Root) -> tuple[Root, ...]:
    """The four roots C4^i alpha, i = 0..3 (for a matter root, its four generations)."""
    c4_mat = turn_of_four()
    out: list[Root] = []
    x = root
    for _ in range(4):
        out.append(x)
        x = act(c4_mat, x)
    return tuple(out)
