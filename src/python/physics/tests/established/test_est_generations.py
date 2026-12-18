"""Established physics targets for Chapter 13 (Generations).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**
"""
from __future__ import annotations

import importlib
import sys

from physics.data import pdg
from physics.tests.targets import expected_failure, run_module


def _absent(module: str, lacks: str) -> str:
    try:
        importlib.import_module(module)
        return f"{module} exists but does not reach the target: {lacks}"
    except ImportError:
        return f"{module} does not exist: {lacks}"


@expected_failure(_absent("physics.gauge.flavor", "no unitary CKM flavor mixing matrix or dynamical neutral-current suppression"))
def test_target_H_171_gim_mechanism() -> None:
    """Target (Glashow-Iliopoulos-Maiani 1970, doi:10.1103/PhysRevD.2.1285): tree-level flavour-changing neutral
    currents vanish identically by CKM unitarity (V^dagger V = I)."""
    from physics.gauge import flavor  # type: ignore[attr-defined]
    import numpy as np
    v = np.asarray(flavor.ckm_matrix(), dtype=complex)
    assert v.shape == (3, 3)
    assert float(np.max(np.abs(v.conj().T @ v - np.eye(3)))) < 1e-12
    for q1, q2 in (
        ("d", "s"), ("s", "d"), ("d", "b"), ("b", "d"), ("s", "b"), ("b", "s"),
        ("u", "c"), ("c", "u"), ("u", "t"), ("t", "u"), ("c", "t"), ("t", "c"),
    ):
        assert abs(flavor.tree_fcnc_amplitude(q1, q2)) < 1e-15, (q1, q2)


@expected_failure(_absent("physics.gauge.flavor", "no derived three-generation CKM matrix predicting the Jarlskog invariant J"))
def test_target_H_172_kobayashi_maskawa_jarlskog() -> None:
    """Target (Kobayashi-Maskawa 1973, doi:10.1143/PTP.49.652; Jarlskog 1985, doi:10.1103/PhysRevLett.55.1039):
    three-generation CKM CP violation with Jarlskog invariant J matching PDG 2024 measurement uncertainty."""
    from physics.gauge import flavor  # type: ignore[attr-defined]
    j_obs = pdg.review("J")
    j_pred = flavor.jarlskog_invariant()
    assert abs(j_pred - j_obs.value) <= 3.0 * max(j_obs.error_positive, j_obs.error_negative)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
