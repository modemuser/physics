"""Measured tests of quantum theory's foundations as targets (run 2755, the Answers page's low-hanging experiments).

The TARGETS, each with its source (physics.data.published):
  1. Sorkin's third-order interference is zero: below 1e-2 of the two-path term (Sinha et al. 2010), and for classical
     light 0.0 +- 3.1e-5 (Kauten et al. 2017). The walk on a net is linear and its reading is quadratic, so the
     three-slit term vanishes on the net's own amplitudes.
  2. The measured scores of the real-against-complex test: 8.09 +- 0.01 (Chen et al. 2022, superconducting) and the
     photonic witness 0.8508 +- 0.0218 (Li et al. 2022), each from the package's pairs with the experiment's
     imperfections; the package has the ideal 6 sqrt2 only (observer.quantum.real_vs_complex, CRY-854).
Run: PYTHONPATH=src/python python -m physics.tests.observer.quantum.test_foundation_bounds
"""
from __future__ import annotations

import itertools

import numpy as np

from physics.data import published as PB
from physics.tests.targets import expected_failure, run_module


def _paths(slits: tuple[int, ...], steps: int) -> np.ndarray:
    """The amplitudes on every arc of a 3-torus net after `steps` ticks, sent from the open slits (one arc each)."""
    from physics.observer.quantum import net
    nb = net.torus(3, 5)
    U = net.tick_matrix(nb)
    psi = np.zeros(U.shape[0])
    k = len(nb[0])
    for s in slits:
        psi[s * k] = 1.0
    for _ in range(steps):
        psi = U @ psi
    return psi


def _readings(psi: np.ndarray) -> np.ndarray:
    """The share read at every place: the sum over its arcs of the Born reading (observer.quantum.born.reading on the state
    psi psi^T, the line of one arc)."""
    from physics.observer.quantum import born
    M = np.outer(psi, psi)
    eye = np.eye(len(psi))
    k = 6
    return np.array([sum(born.reading(M, eye[a]) for a in range(v * k, v * k + k)) for v in range(len(psi) // k)])


def test_sorkins_third_order_interference_is_zero() -> None:
    """Target: kappa = I_ABC / (two-path interference) is zero, below 1e-2 (Sinha et al., Science 329, 418, 2010) and
    0.0 +- 3.1e-5 for classical light (Kauten et al., NJP 19, 033017, 2017). Reached: with three slits on the net
    (three places of the 3-torus) and the walk run four ticks, I_ABC = P_ABC - P_AB - P_BC - P_AC + P_A + P_B + P_C
    vanishes at every place to rounding, while the two-path terms do not."""
    slits, steps = (0, 7, 31), 4
    P = {S: _readings(_paths(S, steps)) for r in (1, 2, 3) for S in itertools.combinations(slits, r)}
    a, b, c = slits
    i3 = P[(a, b, c)] - P[(a, b)] - P[(b, c)] - P[(a, c)] + P[(a,)] + P[(b,)] + P[(c,)]
    i2 = P[(a, b)] - P[(a,)] - P[(b,)]
    scale = np.max(np.abs(i2))
    assert scale > 1e-3
    kappa = np.max(np.abs(i3)) / scale
    assert kappa < PB.limit("sinha_kappa_bound")
    assert kappa < PB.row("kauten_kappa3_classical").err_plus, kappa


@expected_failure("the package has the ideal score only (6 sqrt2 = 8.485, 40 errors above Chen's 8.09) and no model of "
                  "the experiments' imperfections; and no function gives Li's witness W")
def test_the_measured_real_against_complex_scores_are_the_packages() -> None:
    """Target: the measured scores, T = 8.09 +- 0.01 (Chen et al., PRL 128, 040403, 2022) and the witness
    W = 0.8508 +- 0.0218 (Li et al., PRL 128, 040402, 2022; real bound 0.7486), both above the real bound, come from
    the package's pairs with the one i and each experiment's imperfections, within two errors."""
    from physics.observer.quantum import real_vs_complex as R
    t = PB.row("chen_renou_T")
    assert abs(R.score() - t.value) < 2 * t.err_plus, R.score()
    w = PB.row("li_witness_W")
    assert abs(R.witness_w() - w.value) < 2 * w.err_plus


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
