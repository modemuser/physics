"""The targets of a proton collision (run 2715), stated before its physics: none is reached today.

Each test states a published or measured target and calls the package where the collision's physics will live; the
mark says what the package lacks. The modules named here do not exist yet; the names are a proposal for the work:

    physics.math.kind.quarkonium   levels(flavour) -> {PDG id: mass in MeV}; string_tension() -> GeV^2: the
                                   quark-antiquark pair held by a potential that rises with separation
    physics.machine.collision      lightest_wake() -> (the woken body's particles, its mass over the proton's);
                                   charged_multiplicity(sqrt_s_gev) -> the mean number of charged bodies leaving
    physics.math.kind.structure    gls(q2_gev2) -> int_0^1 F3 dx, the proton's valence structure seen by a neutrino

The targets, each with a clean published number:
    charmonium        eta_c(1S), J/psi, chi_c0, chi_c1, chi_c2 (1P), psi(2S): the PDG's masses (data.pdg)
    bottomonium       Upsilon(1S), (2S), (3S), chi_b0, chi_b1, chi_b2 (1P): the PDG's masses (data.pdg)
    string tension    between the two charmonium fits of Barnes, Godfrey and Swanson 2005 (data.bgs2005): 0.1425
                      GeV^2 (nonrelativistic), 0.18 GeV^2 (Godfrey-Isgur), about 0.72 to 0.91 GeV/fm
    lightest wake     the lightest body a collision wakes is a pion: m_pi0/m_p, the PDG's (data.pdg)
    multiplicity      the mean charged multiplicity of hadronic W and Z decays, the PDG's <N(charged)> at sqrt s = M_W
                      and M_Z (data.pdg): it grows with the energy
    three hard points the Gross-Llewellyn Smith integral in six bins of Q^2, CCFR 1998 (data.ccfr1998)

Dropped, with no clean published number: jets as whole hadrons (the free-quark searches give limits only; the PDG's
summary table carries no value for node S027) and Bjorken scaling of F2 itself (the SLAC papers of 1969, Bloom et
al. and Breidenbach et al., show it in figures; the GLS integral above is the number kept for the proton's inside).
That every body the package reads is a whole turn of colour is guarded in test_raster_guards.
"""
from __future__ import annotations

import importlib
import math
import sys

from physics.data import bgs2005, ccfr1998, pdg as M
from physics.tests.targets import expected_failure, run_module

CHARMONIUM = {"M026": "eta_c(1S)", "M070": "J/psi(1S)", "M056": "chi_c0(1P)", "M055": "chi_c1(1P)",
              "M057": "chi_c2(1P)", "M071": "psi(2S)"}
BOTTOMONIUM = {"M049": "Upsilon(1S)", "M052": "Upsilon(2S)", "M048": "Upsilon(3S)", "M076": "chi_b0(1P)",
               "M077": "chi_b1(1P)", "M078": "chi_b2(1P)"}
MULTIPLICITY = {"S043": "S043CHG", "S044": "S044CHG"}        # W and Z: <N(charged)>, at sqrt s = their masses
MEV_PER_GEV = 1000


def _absent(module: str, lacks: str) -> str:
    """the reason, read off the package: whether the module exists, and what the physics lacks"""
    try:
        importlib.import_module(module)
        return f"{module} exists but does not reach the target: {lacks}"
    except ImportError:
        return f"{module} does not exist: {lacks}"


def _within(ours: float, measured: float, err: float) -> bool:
    return abs(ours - measured) <= err


def _pdg_within(ours: float, pdgid: str) -> bool:
    m = M.mass(pdgid)
    return _within(ours, m.value, max(m.error_positive or 0, m.error_negative or 0))


# ------------------------------------------------------------------------------------------------ quarkonium

@expected_failure(_absent("physics.math.kind.quarkonium", "no potential between a quark and an antiquark, none "
                          "rising with separation, so no levels of c-cbar"))
def test_target_the_charmonium_levels_are_the_pdgs() -> None:
    """Target (PDG, data.pdg): the package's c-cbar levels eta_c(1S), J/psi, chi_c0, chi_c1, chi_c2 (1P) and psi(2S)
    each within the PDG's error of its mass."""
    from physics.math.kind import quarkonium  # type: ignore[attr-defined]
    levels = quarkonium.levels("c")
    assert all(_pdg_within(levels[pid], pid) for pid in CHARMONIUM)


@expected_failure(_absent("physics.math.kind.quarkonium", "no potential between a quark and an antiquark, none "
                          "rising with separation, so no levels of b-bbar"))
def test_target_the_bottomonium_levels_are_the_pdgs() -> None:
    """Target (PDG, data.pdg): the package's b-bbar levels Upsilon(1S), (2S), (3S), chi_b0, chi_b1 and chi_b2 (1P)
    each within the PDG's error of its mass."""
    from physics.math.kind import quarkonium  # type: ignore[attr-defined]
    levels = quarkonium.levels("b")
    assert all(_pdg_within(levels[pid], pid) for pid in BOTTOMONIUM)


@expected_failure(_absent("physics.math.kind.quarkonium", "no string tension: nothing in the package pulls a quark "
                          "and an antiquark harder the farther they part"))
def test_target_the_string_tension_is_the_charmonium_fits() -> None:
    """Target (Barnes, Godfrey and Swanson 2005, data.bgs2005): the package's string tension, the slope of the
    quark-antiquark potential at large separation, lies between the two published charmonium fits, 0.1425 GeV^2 (the
    nonrelativistic model) and 0.18 GeV^2 (Godfrey-Isgur)."""
    from physics.math.kind import quarkonium  # type: ignore[attr-defined]
    lo, hi = sorted(bgs2005.value(k)[0] for k in ("string_tension_nr", "string_tension_gi"))
    assert lo <= quarkonium.string_tension() <= hi


# ------------------------------------------------------------------------------------------------ the collision

@expected_failure(_absent("physics.machine.collision", "the raster wakes a fused chronon only on a step back, never "
                          "by energy, so no threshold and no lightest wake"))
def test_target_the_lightest_wake_is_the_pion() -> None:
    """Target (PDG, data.pdg): the lightest body a collision on the raster wakes is a quark and an antiquark of a
    whole turn of colour, and its mass over the proton's is the PDG's m_pi0/m_p within the error."""
    from physics.machine import collision  # type: ignore[attr-defined]
    from physics.math.kind import invariants as I
    particles, ratio = collision.lightest_wake()
    pi0, p = M.mass("S009"), M.mass("S016")
    measured = pi0.value / p.value
    err = measured * math.hypot((pi0.error_positive or 0) / pi0.value, (p.error_positive or 0) / p.value)
    assert len(particles) == 2 and I.is_colourless(particles) and I.baryon(particles) == 0
    assert _within(ratio, measured, err)


@expected_failure(_absent("physics.machine.collision", "no collision makes bodies, so no charged multiplicity at "
                          "any energy"))
def test_target_the_charged_multiplicity_grows_as_the_pdgs() -> None:
    """Target (PDG, data.pdg): the mean number of charged bodies leaving a quark-antiquark pair made at sqrt s = M_W
    and at M_Z is the PDG's <N(charged)> of hadronic W and Z decays, each within its error (19.39 and 20.76: it grows
    with the energy)."""
    from physics.machine import collision  # type: ignore[attr-defined]
    for boson, prop in MULTIPLICITY.items():
        n = M.value(prop)
        sqrt_s = M.mass(boson).value / MEV_PER_GEV
        assert _within(collision.charged_multiplicity(sqrt_s), n.value, n.error_positive or 0)


# ------------------------------------------------------------------------------------------------ inside the proton

@expected_failure(_absent("physics.math.kind.structure", "no structure function: the proton is three quark roots "
                          "with no distribution in x"))
def test_target_the_gls_integral_is_ccfrs() -> None:
    """Target (CCFR 1998, Table III, data.ccfr1998): the package's int_0^1 F3(x, Q^2) dx is the measured
    Gross-Llewellyn Smith integral in each of the six bins of Q^2 (1.26 to 12.59 GeV^2), within its statistical and
    systematic errors in quadrature."""
    from physics.math.kind import structure  # type: ignore[attr-defined]
    for q2, gls, stat, syst in ccfr1998.gls():
        assert _within(structure.gls(q2), gls, math.hypot(stat, syst)), q2


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    sys.exit(main())
