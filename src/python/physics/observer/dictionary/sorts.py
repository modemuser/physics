"""What the ten sorts of pairs are called (modem.stack.halves_charge sorts the roots; the names are the observer's).

    NAMES[sort]     the name of a sort
    sort(name)      the sort that bears a name

Nothing is put in.

Side: the observer (a dictionary of names).
"""
from __future__ import annotations

from physics.modem.stack import halves_charge as h

NAMES: dict[str, str] = {
    h.S202: "right-handed charged lepton",
    h.S101_OFF: "left-handed charged lepton",
    h.S101_ON: "neutrino",
    h.S211: "quark doublet",
    h.S110: "down-type right-handed quark",
    h.S220: "up-type right-handed quark",
    h.S020: "gluon",
    h.S002: "W",
    h.S000: "neutral ring root",
    h.S011: "X-like twelve",
}
_SORTS = {name: sort for sort, name in NAMES.items()}


def sort(name: str) -> str:
    return _SORTS[name]
