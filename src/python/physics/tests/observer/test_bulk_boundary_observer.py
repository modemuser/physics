"""The bulk and its boundary quasicrystal (run 2730, CRY-NEW-526).

The observer's part of tests/math/e8/test_bulk_boundary.py (18 Dec: math reads nothing of physics, and a test that reads
the observer stands under tests/observer); the math stays in tests/math/e8/test_bulk_boundary.py."""
from __future__ import annotations

import math
import sys

from physics.math.e8 import bulk as B, series as S
from physics.tests.targets import expected_failure, run_module


@expected_failure("the lens's step ln lambda_12 is not a step of BDF's scale symmetry on E12's tiling {9,3}: that "
                  "symmetry's scales are powers of lambda_+ = (5 + sqrt21)/2 (degree 2), and lambda_12 has degree 10")
def test_target_the_lens_step_is_a_discrete_weyl_transformation_of_e12s_boundary() -> None:
    """Target (BDF secs. VI, VII): the observer's depth step at E12, y -> y + ln lambda_12 (physics.observer,
    structural_observer: y = y0 + k ln lambda_n), is a discrete Weyl transformation of a conformal quasicrystal on the
    storey's boundary: lambda_12^a = lambda_+^b for whole a, b >= 1, lambda_+ the inflation of E12's tiling {9, 3}
    (a power of lambda_12 then lies in lambda_+'s quadratic field)."""
    from physics import observer
    step = observer.structural_observer(12, k=1).y - observer.structural_observer(12, k=0).y
    lam12 = math.exp(step)
    assert abs(lam12 - S.stretch_exact(12)) < 1e-9
    M = B.letter_inflation_matrix(9, 3)
    lam_plus = B.largest_eigenvalue(M)
    assert B.is_pisot(B.charpoly(M))
    # If lambda_12^a = lambda_+^b (a, b >= 1), then every conjugate z != lambda_12 of lambda_12 has |z|^a < 1
    # (lambda_+ is a Pisot unit, so its only other conjugate has modulus < 1), making lambda_12 Pisot too.
    assert B.is_pisot(S.salem_factor(12))
    assert any(math.isclose(lam12 ** a, lam_plus ** b, rel_tol=1e-9) for a in range(1, 25) for b in range(1, 25))


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
