"""Established physics targets for Chapter 8 (Matter on the four links).

**TEST-DRIVEN PHYSICS. Every run, every brief, every agent, no exception:**
**1. The test list comes FIRST, as the chapter: the published and measured TARGETS, each a test that states the target.**
**2. Run it, see it RED. Then write the physics in the package until it turns green.**
**3. A target not reached stays an EXPECTED FAILURE (tests/targets.py) stating the target. Never a passing test that asserts the miss. It turns green, and its mark goes, when the target is reached.**
**4. Every brief to an agent opens with these four lines, copied verbatim.**
"""
from __future__ import annotations

import importlib
import sys

from physics.tests.targets import expected_failure, run_module


def _absent(module: str, lacks: str) -> str:
    try:
        importlib.import_module(module)
        return f"{module} exists but does not reach the target: {lacks}"
    except ImportError:
        return f"{module} does not exist: {lacks}"


@expected_failure(_absent("physics.observer.quantum.qft", "no local Lorentz-invariant interacting QFT from the walk"))
def test_target_H_166_cpt_theorem() -> None:
    """Target (Lueders 1957, doi:10.1016/0003-4916(57)90032-5): CPT invariance of any local, Lorentz-invariant
    interacting dynamics built from the walk (equal particle-antiparticle mass and lifetime)."""
    from physics.observer.quantum import qft  # type: ignore[attr-defined]
    assert qft.cpt_invariant(qft.interacting_hamiltonian())


@expected_failure(_absent("physics.observer.quantum.qft", "exchange sign on identical chronons is assumed in observer.quantum.exchange, not derived from microcausality and SO+(3,1)"))
def test_target_H_167_spin_statistics_theorem() -> None:
    """Target (Pauli 1940, doi:10.1103/PhysRev.58.716): spin-statistics connection forced by Lorentz invariance and
    microcausality (integer spin commutes at space-like separation, half-integer spin anticommutes)."""
    from physics.observer.quantum import qft  # type: ignore[attr-defined]
    assert qft.commutator_at_spacelike(spin=0.0) == 0
    assert qft.anticommutator_at_spacelike(spin=0.5) == 0


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
