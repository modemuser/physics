"""What a root carries: the two labelings, and the classes of counts.  Paper, Part I section 4.

    alpha  ->  (p_k = <alpha, a_k>, generation, (g_t)_(t<30), (E, Q)),   E + Q = 30

Old labels (CRY-213; reading B of the notes): colour is the pair (p_1, p_3) on nodes 1 and 3, weak isospin T3 = p_2/2,
hypercharge Y = c_5 - (5/6) c_4, charge Q = T3 + Y = c_2 - (4/3) c_4 + c_5 (c_k the simple-root coefficients), generation
('copy' in the runs) read from the node counts (c_6, c_7, c_8): copy 1 = (1,0,0), 2 = (1,1,0), 3 = (1,1,1), 4 = (-3,-2,-1),
the antiparticle copies -k their negatives.  Matter kinds (e, nu, u, d and conjugates) come from the sixteen of copy 1 by
five signs (tower/sixteen.py, as in runs 1912 and 1918); 128 matter roots.  The other 112 get a class name.

Tick's-frame labels (CRY-975, CRY-978; reading A): the tick splits E8 into two fives.  Five vectors c_0..c_4 (stored below as
5 c_i, from run 1826's frames.json) are cycled three at a time (colour, W^10) and exchanged two at a time (weak, W^15);
y_i = <alpha, c_i>, f_A = 2(y_0+y_1+y_2) - 3(y_3+y_4) = <alpha, b_A> with b_A = -b (sign convention of run 1826), Y = f_A/6 = -f/6, T3 = (y_3 - y_4)/2, Q = T3 + Y, colour from
w_i = y_i - mean(y_0..y_2); the other five c'_a form a ring with W c'_a = c'_(a+1), whose places give the generation
(the 'turning-five label' tl of run 1826).  Ruled out: forces in the tick's frame with generations on the seats (CRY-979).
"""
from __future__ import annotations

from collections import Counter, defaultdict
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from typing import Any

from .e8 import ROOTS, Root, inner, neg, labels_p
from .tick import counts

Fr = Fraction


@dataclass(frozen=True)
class Label:
    root: Root
    kind: str                 # old: matter name (e, nu^c, -u, ...) or class; tick frame: Q, u^c, d^c, L, e^c, W, gluon, X, ...
    generation: Any           # old: copy 1..4 / -1..-4 (None off matter); tick frame: turning-five label tl
    colour: Any               # old: (p_1, p_3); tick frame: '1', '3', '3b', '8'
    T3: Fraction
    Y: Fraction
    charge: Fraction


# ---- old labels ---------------------------------------------------------------------------------
COPYLAB: dict[int, tuple[int, int, int]] = {1: (1, 0, 0), 2: (1, 1, 0), 3: (1, 1, 1), 4: (-3, -2, -1)}


def copy_of(r: Root) -> int | None:
    t = (r[5], r[6], r[7])
    for k, lab in COPYLAB.items():
        if t == lab:
            return k
        if t == tuple(-x for x in lab):
            return -k
    return None


def _five_signs(v: Root) -> tuple[int, ...]:
    """Twice the five-wire pairing of a root of the sixteen (tower/wires.py)."""
    return (2 * v[0] - v[5], -2 * v[0] + 2 * v[2] - v[5], -2 * v[2] + 2 * v[3] - v[5],
            2 * v[1] - 2 * v[3] + 2 * v[4] - v[5], -2 * v[1] + 2 * v[4] - v[5])


def _name_of(plus: frozenset[int]) -> str:
    """Textbook name of an even choice among the five slots (0,1,2 colour; 3,4 weak). A put-in naming."""
    col = sorted(a for a in plus if a < 3)
    has3, _has4 = 3 in plus, 4 in plus
    if len(plus) == 0:
        return "nu^c"
    if len(plus) == 2:
        if len(col) == 2:
            return "u^c"
        if len(col) == 1:
            return "u" if has3 else "d"
        return "e^c"
    if len(col) == 2:
        return "d^c"
    return "nu" if has3 else "e"


@lru_cache(maxsize=None)
def _matter_table() -> dict[Root, tuple[str, int]]:
    copies = {k: [r for r in ROOTS if copy_of(r) == k] for k in COPYLAB}
    assert all(len(v) == 16 for v in copies.values())
    carrier: dict[int, Root] = {}
    for j in (2, 3, 4):
        cand = [c for c in ROOTS if all(tuple(a + b for a, b in zip(v, c)) in set(copies[j]) for v in copies[1])]
        assert len(cand) == 1
        carrier[j] = cand[0]
    table: dict[Root, tuple[str, int]] = {}
    for v in copies[1]:
        name = _name_of(frozenset(i for i, s in enumerate(_five_signs(v)) if s == 1))
        for j in (1, 2, 3, 4):
            w = v if j == 1 else tuple(a + b for a, b in zip(v, carrier[j]))
            table[w] = (name, j)
            table[neg(w)] = ("-" + name, -j)
    assert len(table) == 128
    return table


def _hyper(r: Root) -> Fraction:
    return Fr(r[4]) - Fr(5, 6) * Fr(r[3])


def old_label(root: Root) -> Label:
    """Old labels: kind, generation (copy), colour (p_1, p_3), T3 = p_2/2, Y, charge [C CRY-1435; CRY-246]."""
    p = labels_p(root)
    col, t2, Y = (p[0], p[2]), p[1], _hyper(root)
    T3 = Fr(t2, 2)
    Q = T3 + Y
    m = _matter_table().get(root)
    if m:
        kind, gen = m
    else:
        gen = None
        if col == (0, 0) and t2 == 0 and Y == 0:
            kind = "room_carrier"
        elif col != (0, 0) and t2 == 0 and Y == 0:
            kind = "gluon"
        elif col == (0, 0) and abs(t2) == 2 and Y == 0:
            kind = "W_boson"
        elif col == (0, 0) and abs(t2) == 1 and abs(Y) == Fr(1, 2):
            kind = "Higgs_10_6"
        elif col != (0, 0) and abs(t2) == 1 and abs(Y) == Fr(5, 6):
            kind = "leptoquark_3_2"
        else:
            kind = "other_triplet_or_10_6"
    return Label(root, kind, gen, col, T3, Y, Q)


def matter_roots() -> list[Root]:
    """The 128 matter roots (old labels)."""
    return [r for r in ROOTS if r in _matter_table()]


# ---- tick's-frame labels ------------------------------------------------------------------------
# 5 c_i and 5 c'_a in simple-root coordinates (run 1826, frames.json "project"); c_i: colour 0..2, weak 3..4.
CS5 = ((-1, -2, -1, -5, -5, -2, -1, -2), (-6, -7, -11, -15, -10, -7, -6, -2), (4, 3, 4, 5, 5, 3, 4, 3),
       (4, 8, 9, 15, 10, 8, 4, 3), (-1, -2, -1, 0, 0, -2, -1, -2))
CSB5 = ((2, -1, 2, 0, 0, -1, -3, -1), (-3, -1, -3, -5, -5, -6, -3, -1), (-3, -6, -8, -10, -10, -6, -3, -1),
        (2, 4, 7, 10, 10, 9, 7, 4), (2, 4, 2, 5, 5, 4, 2, -1))
X5 = (2, 2, 2, -3, -3)

_KIND: dict[tuple[str, str, Fraction], str] = {
    ("3", "2", Fr(1, 6)): "Q",
    ("3b", "1", Fr(-2, 3)): "u^c",
    ("3b", "1", Fr(1, 3)): "d^c",
    ("1", "2", Fr(-1, 2)): "L",
    ("1", "1", Fr(1)): "e^c",
    ("3b", "2", Fr(-1, 6)): "Qbar",
    ("3", "1", Fr(2, 3)): "ubar(u)",
    ("3", "1", Fr(-1, 3)): "dbar",
    ("1", "2", Fr(1, 2)): "Lbar",
    ("1", "1", Fr(-1)): "ebar",
}


def _y(root: Root, cs: tuple[tuple[int, ...], ...]) -> list[Fraction]:
    return [Fr(inner(root, c), 5) for c in cs]


def _turning_label(yp: list[Fraction]) -> tuple[Any, ...] | None:
    """Turning-five label of a root: ('1', a, sign), ('2', (a,b), sign), ('r', a, b); None for zero."""
    nz = [i for i in range(5) if yp[i] != 0]
    if not nz:
        return None
    n = sum((v * v for v in yp), Fraction(0)) - sum(yp, Fraction(0)) ** 2 / 5
    if n == 2 and sum((abs(v) for v in yp), Fraction(0)) == 2:
        return ("r", [i for i in range(5) if yp[i] == 1][0], [i for i in range(5) if yp[i] == -1][0])
    if n == Fr(4, 5):
        pos = [i for i in range(5) if yp[i] > 0]
        if len(pos) == 1 and yp[pos[0]] == Fr(4, 5):
            return ("1", pos[0], 1)
        return ("1", [i for i in range(5) if yp[i] < 0][0], -1)
    if n == Fr(6, 5):
        pos = [i for i in range(5) if yp[i] > 0]
        if len(pos) == 2:
            return ("2", tuple(pos), 1)
        return ("2", tuple(i for i in range(5) if yp[i] < 0), -1)
    return ("?", str(n))


def tick_frame_label(root: Root) -> Label:
    """Tick's-frame labels: colour a clock of three, weak a clock of two, hypercharge the day's reading Y = f/6."""
    y = _y(root, CS5)
    f = sum((a * b for a, b in zip(y, X5)), Fraction(0))
    Y, T3 = f / 6, (y[3] - y[4]) / 2
    w = [y[i] - sum(y[:3], Fraction(0)) / 3 for i in range(3)]
    wn = sum((v * v for v in w), Fraction(0))
    colour = "1" if wn == 0 else ("3b" if max(w) == Fr(2, 3) else "3") if wn == Fr(2, 3) else "8" if wn == 2 else "?"
    wk = {Fraction(0): "1", Fr(1, 2): "2", Fr(1): "3"}.get(abs(T3), "?")
    if colour == "8":
        kind = "gluon"
    elif wk == "3":
        kind = "W"
    elif colour in ("3", "3b") and wk == "2" and abs(Y) == Fr(5, 6):
        kind = "X"
    elif colour == "1" and wk == "1" and Y == 0:
        kind = "nu^c/singlet"
    else:
        kind = _KIND.get((colour, wk, Y), "?")
    return Label(root, kind, _turning_label(_y(root, CSB5)), colour, T3, Y, T3 + Y)


# ---- the classes of counts ------------------------------------------------------------------------
@lru_cache(maxsize=None)
def count_class_table() -> dict[tuple[int, int], dict[str, Any]]:
    """For each class (E, Q): number of roots, kinds by tick's-frame labels and by old labels [C CRY-1509].
    Classes: (0,30) 2, (10,20) 6, (14,16) 60, (15,15) 52, (16,14) 60, (18,12) 50, (24,6) 10."""
    out_roots: dict[tuple[int, int], int] = defaultdict(int)
    out_tf: dict[tuple[int, int], Counter[str]] = defaultdict(Counter)
    out_old: dict[tuple[int, int], Counter[str]] = defaultdict(Counter)
    for r in ROOTS:
        c = counts(r)
        out_roots[c] += 1
        out_tf[c][tick_frame_label(r).kind] += 1
        out_old[c][old_label(r).kind] += 1
    return {
        k: dict(roots=out_roots[k], tick_frame=dict(out_tf[k]), old=dict(out_old[k]))
        for k in sorted(out_roots)
    }
