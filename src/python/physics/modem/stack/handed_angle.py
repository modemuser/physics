"""The handed angle (run 2867).

The clock of five A = w^6 splits E8 into a still part and two turning planes (modem.stack.fifth_rung): on plane k it
turns by theta_k = 2 pi k / 5, k = 1, 2, so A x = cos theta_k x + sin theta_k J x there, and J = (A - cos theta_k)/
sin theta_k is the quarter turn in A's own sense. The signed angle from u to v in plane k: cos = <u, v>/(|u||v|),
sin = <J u, v>/(|u||v|), E8's form. A switch a -> b is read by the signed angles from P_k a to P_k b, k = 1, 2.
On the pentagon of family SO(10)s (modem.stack.axes_and_clocks) the switch's triangle is the odd one of its
electron's three, or one of the two alike ones, ahead of the electron (its missing corner after the electron's two in
the tick's turn of the pentagon) or behind.
Put in: nothing here.
"""
from __future__ import annotations

import math

import numpy as np

from collections.abc import Mapping
from physics.math import alphabet
from physics.cache import tick_cache

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()

Root = tuple[int, ...]


def _t(r) -> Root:
    return tuple(int(x) for x in r)


@tick_cache()
def _setup():
    from physics.machine.tick import tick_matrix
    from physics.math import e8
    from physics.modem.stack import fifth_rung as F5
    A = np.linalg.matrix_power(np.asarray(tick_matrix(), dtype=np.int64), 6).astype(float)
    C = np.asarray(e8.CARTAN, dtype=float)
    P = [np.array(q.evalf(40).tolist(), dtype=float) for q in F5.projectors()]  # number: digits
    cos = {k: float(F5.fifths_cosine(k)) for k in (1, 2)}
    J = {k: (A - cos[k] * np.eye(8)) / math.sqrt(1 - cos[k] ** 2) for k in (1, 2)}
    return A, C, P, J


def signed_angle(k: int, a, b) -> float | None:
    """the signed angle (in units of pi) from P_k a to P_k b, in A's sense; None if either part is nought"""
    A, C, P, J = _setup()
    u = P[k] @ np.array(a, dtype=float)
    v = P[k] @ np.array(b, dtype=float)
    nu, nv = math.sqrt(u @ C @ u), math.sqrt(v @ C @ v)
    if nu < 1e-9 or nv < 1e-9:
        return None
    c = (u @ C @ v) / (nu * nv)
    s = ((J[k] @ u) @ C @ v) / (nu * nv)
    x = round(math.atan2(s, c) / alphabet.half_turn(), 9)
    if abs(abs(x) - 1) < 1e-9:
        return 1.0
    return 0.0 if abs(x) < 1e-9 else x


def place(a, b) -> str:
    """odd, ahead or behind: where the switch's triangle sits beside its electron on the pentagon"""
    from physics.modem.stack import axes_and_clocks as AC
    x, y = AC.families_of(a)
    m = AC.right_corner(b)
    if (y - x) % 5 in (1, 2):
        mid = x + ((y - x) % 5) / 2
    else:
        mid = y + ((x - y) % 5) / 2
    d = (m - mid) % 5
    if d > 2.5:  # number: half a round of five
        d -= 5
    if d in (0, 2.5):  # number: half a round of five
        return "odd"
    return "ahead" if d > 0 else "behind"


def places_by_electron() -> dict:
    from physics.modem.stack import both_hands as BH
    return {_t(a): [place(a, b) for b in BH.partners(a)] for a in BH.left()}


@tick_cache()
def readings() -> Mapping:
    """(left, right) -> (place, angle in plane 1, angle in plane 2), angles in units of pi"""
    from physics.modem.stack import both_hands as BH
    return {(_t(a), _t(b)): (place(a, b), signed_angle(1, a, b), signed_angle(2, a, b)) for a, b in BH.joins()}


def distinct_per_electron() -> set[int]:
    by: dict = {}
    for (a, _), (_, x, y) in readings().items():
        by.setdefault(a, set()).add((x, y))
    return {len(v) for v in by.values()}


def by_place_and_shape() -> dict:
    """(electron's shape, place) -> the set of (angle 1, angle 2) readings"""
    from physics.modem.stack import axes_and_clocks as AC
    out: dict = {}
    for (a, _), (p, x, y) in readings().items():
        out.setdefault((AC.electron_shape(a), p), set()).add((x, y))
    return out


def ahead_and_behind_are_mirror_images() -> bool:
    """for every electron the switch ahead and the switch behind read opposite angles in both planes, and the odd
    switch reads 0 or pi in both (its own mirror image)"""
    from physics.modem.stack import both_hands as BH
    for a in BH.left():
        a = _t(a)
        r = {p: (x, y) for (l, _), (p, x, y) in readings().items() if l == a}
        if r["ahead"] != (-r["behind"][0], -r["behind"][1]):
            return False
        if any(v not in (0.0, 1.0) for v in r["odd"]):
            return False
    return True
