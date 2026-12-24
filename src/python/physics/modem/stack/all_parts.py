"""All the parts (run 2872).

The clock of five's split of E8 (modem.stack.fifth_rung: P_0 still, rank 4; P_1, P_2 the turning planes) and the whole.
A switch a -> b (modem.stack.both_hands) closes on a part at the ticks s of a day with w^s (P a) = P b (P commutes with
W), on the whole at the ticks with w^s a = b; its rate is the number of such ticks in 0..29. Places (odd, ahead,
behind) from modem.stack.handed_angle. Projectors in floating point, equality to 1e-9; the whole is exact integers.
Put in: nothing here.
"""
from __future__ import annotations


import numpy as np

from collections.abc import Mapping
from physics.cache import tick_cache
from physics.math import counts

PUT_IN: tuple[str, ...] = ()
BORROWED_LAWS: tuple[str, ...] = ()

PARTS = ("still", "plane 1", "plane 2", "whole")


def _t(r) -> tuple[int, ...]:
    return tuple(int(x) for x in r)


@tick_cache()
def _w() -> np.ndarray:
    from physics.machine.tick import tick_matrix
    return np.asarray(tick_matrix(), dtype=np.int64)


@tick_cache()
def _powers() -> tuple:
    w = _w()
    out = [np.eye(8, dtype=np.int64)]
    for _ in range(counts.DAY - 1):
        out.append(w @ out[-1])
    return tuple(out)


@tick_cache()
def _projector(part: str) -> np.ndarray:
    from physics.modem.stack import handed_angle as HA
    _, _, P, _ = HA._setup()
    return {"still": P[0], "plane 1": P[1], "plane 2": P[2], "whole": np.eye(8)}[part]


def order_on(part: str) -> int:
    p = _projector(part)
    for n in range(1, counts.DAY + 1):
        if np.allclose(_powers()[n % counts.DAY] @ p, p, atol=1e-9):
            return n
    raise AssertionError("no order")


def closing_ticks(part: str, a, b) -> tuple[int, ...]:
    a, b = np.array(a), np.array(b)
    if part == "whole":
        return tuple(s for s in range(counts.DAY) if np.array_equal(_powers()[s] @ a, b))
    p = _projector(part)
    pb = p @ b
    return tuple(s for s in range(counts.DAY) if np.allclose(p @ (_powers()[s] @ a), pb, atol=1e-9))


@tick_cache()
def rates(part: str) -> Mapping:
    from physics.modem.stack import both_hands as BH
    from physics.modem.stack import handed_angle as HA
    out: dict = {}
    for a, b in BH.joins():
        out.setdefault(_t(a), {})[HA.place(a, b)] = len(closing_ticks(part, a, b))
    return out


def distinct_rates(part: str) -> set[int]:
    return {len(set(v.values())) for v in rates(part).values()}


def orders(part: str) -> set:
    return {tuple(sorted(v, key=lambda p: v[p])) for v in rates(part).values()}


def summary() -> str:
    lines = []
    for part in PARTS:
        lines.append(f"{part} (order {order_on(part)}): " + str(sorted({tuple(sorted(v.items())) for v in rates(part).values()})))
    return "; ".join(lines)


def _form() -> np.ndarray:
    from physics.math import e8
    return np.asarray(e8.CARTAN, dtype=float)


def lengths(a, b) -> tuple:
    """((part, |P a|^2, |P b|^2) for the still part and the two planes), to 1e-9"""
    C = _form()
    out = []
    for part in PARTS[:3]:
        P = _projector(part)
        pa, pb = P @ np.array(a, float), P @ np.array(b, float)
        out.append((part, round(float(pa @ C @ pa), 9), round(float(pb @ C @ pb), 9)))
    return tuple(out)


def alignments(part: str, a, b) -> tuple[int, float]:
    """(how many ticks of a day turn P a onto the direction of P b, the best cosine)"""
    C = _form()
    P = _projector(part)
    pa, pb = P @ np.array(a, float), P @ np.array(b, float)
    na, nb = np.sqrt(pa @ C @ pa), np.sqrt(pb @ C @ pb)
    cos = [float((_powers()[s] @ pa) @ C @ pb / (na * nb)) for s in range(counts.DAY)]
    return sum(1 for c in cos if c > 1 - 1e-9), round(max(cos), 9)


def alignments_by_place() -> set:
    from physics.modem.stack import both_hands as BH
    from physics.modem.stack import handed_angle as HA
    return {(HA.place(a, b),) + tuple(alignments(p, a, b) for p in PARTS[:3]) for a, b in BH.joins()}


def why_alike() -> str:
    return ("no part closes a switch exactly (the parts' lengths differ: left electron still 4/5, planes 2 phi^-2/5 and "
            "2 phi^2/5; right electron still 6/5, planes 2/5 and 2/5); read by direction, every switch lines up six "
            "times a day on its whole plane and never on the other (best cos 36 degrees) nor on the still part (best "
            "cos sqrt(3/8)): odd, ahead and behind alike in every part: " + str(sorted(alignments_by_place())))
