"""The radial grid on which an atom's own field is solved: logarithmic in r, from close to the nucleus out to r_max.

    RadialGrid(z, n, r_max)   t evenly spaced from log(1e-7 / z) to log(r_max), r = e^t; h the step in t, w = r h the
                              weight of dr (dr = r dt); integral(f) the integral of f dr
"""
from __future__ import annotations

import numpy as np


class RadialGrid:
    __frozen__ = True

    def __init__(self, z: float, n: int = 1600, r_max: float = 60.0) -> None:
        self.z = z
        self.t = np.linspace(np.log(1e-7 / max(z, 1.0)), np.log(r_max), n)
        self.h = float(self.t[1] - self.t[0])
        self.r = np.exp(self.t)
        self.w = self.r * self.h                                   # dr = r dt
        self.t.flags.writeable = False
        self.r.flags.writeable = False
        self.w.flags.writeable = False

    def integral(self, f: np.ndarray) -> float:
        """integral f dr = integral f r dt."""
        return float(np.sum(f * self.r) * self.h)
