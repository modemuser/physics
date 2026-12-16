"""Tests for physics.observer.quantum.real_vs_complex: Renou's test of real against complex quantum theory on the package's pairs
(CRY-854, CRY-857; established result H-012).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that
   asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**

The chapter. The target is Renou et al. (Nature 600, 625 (2021), arXiv:2101.10873): two independent sources, one
sending a pair to Alice and Bob, the other to Bob and Charlie; Bob makes a four-outcome Bell-state measurement
b = (b1, b2); Alice has three settings x, Charlie six z, each read as +-1. With S^b_xz = sum_{a,c} a c P(a, b, c | x, z),

    T_b = (-1)^b2 (S^b_11 + S^b_12) + (-1)^b1 (S^b_21 - S^b_22)
        + (-1)^b2 (S^b_13 + S^b_14) - (-1)^(b1+b2) (S^b_33 - S^b_34)
        + (-1)^b1 (S^b_25 + S^b_26) - (-1)^(b1+b2) (S^b_35 - S^b_36),          T = sum_b T_b.

Complex quantum theory reaches T = 6 sqrt2; any real quantum model (states and measurements on real spaces, independent
sources combined by the real tensor product) stays at or below the published bound (Theorem 3 there, config
renou_real_bound). The targets stated on the package's own objects:

  - Tsirelson's 2 sqrt2 for CHSH on the package's pair is already a test: tests/observer/quantum/test_singlet.py,
    test_chsh_reaches_tsirelsons_bound_on_the_singlet (not repeated here).
  - the package's pairs (observer.quantum.singlet.pair, the event of two's difference channel kept by the one i), combined with
    one shared i for all walkers (CRY-857), read along the chronon's own units (the modem's u along e_x, the rebit's
    second reading along e_z, the one i's direction e_y), reach 6 sqrt2;
  - combined over the real numbers, the same pairs, readings and Bell measurement stay at or below the real bound;
  - the two runs differ only in the field over which the two pairs are combined.

Run: python -m physics.tests.observer.quantum.test_real_vs_complex
"""
from __future__ import annotations

import math
import sys

import numpy as np

from physics.math import alphabet
from physics import config
from physics.observer.quantum import real_vs_complex as R
from physics.observer.quantum import singlet as S
from physics.tests.targets import run_module


def test_the_network_score_is_six_root_two() -> None:
    """Target (Renou et al. 2021): complex quantum theory reaches T = 6 sqrt2 in the entanglement-swapping network.
    Here from the package's pairs combined with one shared i (CRY-857), Alice reading along the chronon's three units,
    Charlie along their sums and differences, Bob in the Bell basis made of the package's pair turned by Alice's
    readings: T = 6 sqrt2 to 1e-12, with each of Bob's four outcomes seen a quarter of the time (as in the paper)."""
    assert abs(R.score("complex") - 6 * math.sqrt(2)) < 1e-12
    for b, p in R.outcome_shares("complex").items():
        assert abs(p - 1 / 4) < 1e-12, (b, p)


def test_real_pairs_stay_below_the_real_bound() -> None:
    """Target (Renou et al. 2021, Theorem 3): a real quantum model scores at most the published real bound. The same
    pairs, the same readings and the same Bell measurement, the two pairs combined over the real numbers (a real
    strategy: real states, real symmetric readings, real projectors), score at most config renou_real_bound, and
    strictly below the complex 6 sqrt2."""
    t = R.score("real")
    assert t <= config.get("renou_real_bound")
    assert t < 6 * math.sqrt(2)


def test_the_shared_i_is_what_separates_them() -> None:
    """Fact (CRY-854, CRY-857): the two runs differ only in the field of combination. The readings and Bob's
    measurement are one strategy, used by both; each pair is the package's own pair; the real combination is the
    product of the two pairs over the real numbers, and the complex one is that product kept where Bob's two chronons
    share one i (the projection (1 - L_B1 L_B2)/2), normalised. The real bound falls between the two scores."""
    pair = S.pair()
    real, cplx = R.combined("real"), R.combined("complex")
    assert np.abs(real - np.kron(pair, pair)).max() < 1e-12
    same = R.shared_i_projection()
    kept = same @ real
    assert np.abs(kept / np.linalg.norm(kept) - cplx).max() < 1e-12
    # the one strategy, whatever the field
    M = R.bob_measurement()
    assert sorted(M) == [(0, 0), (0, 1), (1, 0), (1, 1)]
    assert np.abs(sum(M.values()) - np.eye(len(pair))).max() < 1e-12
    for b, P in M.items():
        assert np.abs(P @ P - P).max() < 1e-12 and np.abs(P - P.T).max() < 1e-12
        for b2, P2 in M.items():
            if b2 != b:
                assert np.abs(P @ P2).max() < 1e-12
    # where Bob's two chronons share one i, his outcome b is the complex line of the package's pair turned by one of
    # Alice's readings, labelled by its own signs of Z x Z and X x X
    i = S.left(alphabet.CHRONON_UNITS[1])
    same_b = (np.eye(len(pair)) - np.kron(i, i)) / 2
    for b, w in R.bell_states().items():
        assert np.abs(M[b] @ same_b - R.complex_line(w)).max() < 1e-12
    for A in (*R.alice_readings(), *R.charlie_readings()):
        assert np.abs(A - A.T).max() < 1e-12 and np.abs(A @ A - np.eye(len(A))).max() < 1e-12
    assert R.score("real") < config.get("renou_real_bound") < R.score("complex")


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
