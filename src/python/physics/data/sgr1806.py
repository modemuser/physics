"""SGR 1806-20's giant flare of 27 Dec 2004: the quasi-periodic oscillations in its tail, as data.

Read from registry/data/sgr1806.csv (nothing changed in the values): the frequencies in the abstracts of Israel et al.
2005 (ApJ 628, L53, RXTE) and Watts and Strohmayer 2006 (ApJ 637, L117, RHESSI), pages opened 15 Dec 2026.

    frequencies(analysis=None)   the frequencies in Hz, sorted, of one analysis or of both (each once)
    analyses()                   the analyses in the file
    reference(analysis)          the source of an analysis
"""
from __future__ import annotations

import csv
import os
from functools import lru_cache

SGR1806 = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data',
                       'sgr1806.csv')


@lru_cache(maxsize=None)
def _rows() -> tuple[tuple[str, float, str], ...]:
    with open(SGR1806) as f:
        return tuple((r['analysis'], float(r['frequency']), r['reference']) for r in csv.DictReader(f))


def frequencies(analysis: str | None = None) -> list[float]:
    return sorted({f for a, f, _r in _rows() if analysis is None or a == analysis})


def analyses() -> list[str]:
    return sorted({a for a, _f, _r in _rows()})


def reference(analysis: str) -> str:
    return next(r for a, _f, r in _rows() if a == analysis)
