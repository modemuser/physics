"""Gravity Probe B (Everitt et al., Phys. Rev. Lett. 106, 221101, 2011) and the Earth's values: frame dragging, as data.

Read from registry/data/frame_dragging.csv (nothing changed in the values): Gravity Probe B's measured frame-dragging
drift and general relativity's prediction, its orbit and guide star, and the Earth's spin, radius and mass parameter.
frame_dragging(parameter) gives (value, upper error, lower error).
"""
from __future__ import annotations

import csv
import os
from collections.abc import Mapping
from functools import lru_cache

from physics.frozen import freeze

FRAME_DRAGGING = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', '..', 'registry', 'data', 'frame_dragging.csv')


@lru_cache(maxsize=None)
def _fd() -> Mapping[str, tuple[float, float, float, str, str]]:
    with open(FRAME_DRAGGING) as f:
        return freeze({r['parameter']: (float(r['value']), float(r['err_plus']), float(r['err_minus']), r['unit'],
                                        r['reference']) for r in csv.DictReader(f)})


def frame_dragging(parameter: str) -> tuple[float, float, float]:
    """A number for the frame-dragging target (registry/data/frame_dragging.csv): Gravity Probe B's drift and orbit,
    the Earth's spin; (value, upper error, lower error)"""
    v, p, m, _, _ = _fd()[parameter]
    return v, p, m
