"""Where E_n's turn stretches: its forward and backward directions written on the null links (run 2412).

Above the stack the turn of all n reflections has a largest eigenvalue lambda_n > 1 (CRY-NEW-58): one null direction
v+ grows by lambda each step forward, another v- grows by lambda each step back. Written on the n - 8 null links
(spacetime.null_links, n_1 = -delta), after projecting away E8's part, they are mirror images falling by exactly 1/lambda
a link. Which end of the chain of links the forward direction sits on depends on the order of the reflections above the
stack (the tick's own nine come in the tick's order; the order of s_10, .., s_n is not fixed by the machine).
Space-time gets the tick through the modem: callers pass the order, built from modem.modulation.tick_nodes().

    turn(n, order)            the turn as a matrix on E_n's simple-root coordinates, reflections applied in `order`
    stretch_on_links(n, order) lambda and the link coefficients of v+ and v- (each scaled to its largest entry, +1)
    share_on_stage(coeffs, k)  the share of a direction's weight on the first k links (our stage: E12's four)
Digits (numpy eigenvectors): an exploration, no exact statement here.
"""
from __future__ import annotations

from typing import Sequence

import numpy as np

from physics.observer.spacetime import cartan, null_links



def turn(n: int, order: Sequence[int]) -> np.ndarray:
    assert sorted(order) == list(range(1, n + 1)), "each of the n reflections once"
    C = np.array(cartan(n), dtype=float)
    c = np.eye(n)
    for i in order:
        s = np.eye(n)
        s[i - 1, :] -= C[i - 1, :]
        c = s @ c
    return c


def stretch_on_links(n: int, order: Sequence[int]) -> tuple[float, np.ndarray, np.ndarray]:
    C = np.array(cartan(n), dtype=float)
    links = np.array(null_links(n), dtype=float)
    gram = links @ C @ links.T
    ev, vecs = np.linalg.eig(turn(n, order))
    out = []
    for k in (int(np.argmax(abs(ev))), int(np.argmin(abs(ev)))):
        a = np.linalg.solve(gram, links @ C @ vecs[:, k].real)
        out.append(a / a[int(np.argmax(abs(a)))])
    return float(max(abs(ev))), out[0], out[1]


def share_on_stage(coeffs: np.ndarray, k: int = 4) -> float:
    w = np.abs(np.asarray(coeffs))
    return float(w[:k].sum() / w.sum())
