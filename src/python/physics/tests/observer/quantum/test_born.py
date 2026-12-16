"""Run 2328: the Born rule from E8's own frames (physics.observer.quantum.born)."""
from __future__ import annotations

import math
import sys

import numpy as np

from physics.observer.quantum import born as B


def test_the_tick_keeps_only_the_sum_of_squares() -> None:
    """The tick in orthonormal coordinates is orthogonal: it keeps sum x_i^2 and no other sum |x_i|^p."""
    m = B.tick_orthonormal()
    assert np.allclose(m @ m.T, np.eye(8), atol=1e-12)
    assert B.tick_keeps(2.0)
    assert not any(B.tick_keeps(p) for p in (1.0, 1.5, 3.0, 4.0))


def test_every_frame_reading_is_a_quadratic_form() -> None:
    """E8's 120 root lines hold 2025 frames of eight orthogonal lines; the frame sums have rank 85; the readings with the
    same sum over every frame form a space of dimension 36, exactly the quadratic forms r^T M r (discrete Gleason)."""
    assert len(B.root_lines()) == 120 and len(B.frames()) == 2025
    assert int(np.linalg.matrix_rank(B.frame_matrix())) == 85
    assert B.frame_readings_dimension() == 36
    assert B.frame_readings_are_quadratic()
    psi = np.random.default_rng(2).normal(size=8)
    psi /= np.linalg.norm(psi)
    state = B.certain_reading(psi)  # psi psi^T under the observer's continuous directions (config)
    x = B.root_lines()
    for f in B.frames()[::97]:
        assert abs(sum(B.reading(state, x[i]) for i in f) - 1.0) < 1e-12


def test_certainty_needs_the_observers_continuum() -> None:
    """Certain on a root line psi and not below nothing on the lattice's lines, a reading may still depart from
    psi psi^T by 1/2 (roots), 1/(2 sqrt3) (with shell 2), 1/(2 sqrt7) (with shell 3), as the operator norm of M - psi psi^T (basis-free: the
    first version took the largest single entry, which changes with the root line taken as psi and gave sqrt3/10 for shell 3): the gap narrows and does not close
    on any finite set of lines; only every direction (the observer's continuum) forces M = psi psi^T."""
    psi = B.root_lines()[0]
    lines = B.root_lines()
    gaps = []
    for shell in (1, 2, 3):
        if shell > 1:
            lines = np.vstack([lines, B.shell_lines(shell)])
        gaps.append(B.certainty_gap(psi, lines))
    for g, want in zip(gaps, (0.5, 1 / (2 * math.sqrt(3)), 1 / (2 * math.sqrt(7)))):
        assert abs(g - want) < 1e-6
    assert gaps[0] > gaps[1] > gaps[2] > 0


def test_the_certainty_gap_does_not_depend_on_the_basis() -> None:
    """The gap is the same for every root line as psi (the Weyl group is transitive on them) and for lines and psi turned
    together by a random rotation of R^8 (any other orthonormal basis); shells 1 and 2."""
    x = B.root_lines()
    lines = np.vstack([x, B.shell_lines(2)])
    q, _ = np.linalg.qr(np.random.default_rng(4).normal(size=(8, 8)))
    for i in (0, 5, 17, 50, 100):
        assert abs(B.certainty_gap(x[i], x) - 0.5) < 1e-6
    assert abs(B.certainty_gap(x[17], lines) - 1 / (2 * math.sqrt(3))) < 1e-6
    assert abs(B.certainty_gap(q @ x[17], (q @ lines.T).T) - 1 / (2 * math.sqrt(3))) < 1e-6
    assert abs(B.certainty_gap(q @ x[5], (q @ x.T).T) - 0.5) < 1e-6


def main() -> int:
    for t in (test_the_tick_keeps_only_the_sum_of_squares, test_every_frame_reading_is_a_quadratic_form,
              test_certainty_needs_the_observers_continuum, test_the_certainty_gap_does_not_depend_on_the_basis):
        t()
        print(f"ok {t.__name__}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
