"""What a white dwarf's core and cooling need: the gaps run 2748 named, as targets (rule 1: a gap a report names becomes
targets the same turn).

Run 2748 reached Sirius B, Procyon B and the Montreal radii at 20 000 K, but its core is 1.5 to 2.3 times too cool and
its cooling ages 3 to 4 times too short. Its own limits name the missing physics: every layer fully ionised (no bound-free
opacity), no electron conduction, a carbon core where the stars have carbon and oxygen, and cooling by the ions' heat only
(no neutrinos, no latent heat of freezing). Each is a measured or published table to reach; the data rows marked below
are not yet in physics.data and the run that turns them green fetches them from the source.
"""
from __future__ import annotations

from physics.tests.targets import expected_failure, run_module


def _wd():
    from physics.observer.matter import white_dwarf
    return white_dwarf


@expected_failure("no bound-free opacity: every layer is fully ionised in observer.matter.white_dwarf; OPAL's Rosseland means "
                  "(Iglesias and Rogers 1996) are not yet in physics.data")
def test_bound_free_opacity_is_opals() -> None:
    """Rosseland mean opacity of a hydrogen and of a helium envelope at log T = 5 to 7 and log R = -4 to 0 against OPAL
    (Iglesias and Rogers, ApJ 464, 943 (1996)), within 10 per cent."""
    from physics.data import opal  # type: ignore[attr-defined]
    wd = _wd()
    for (x, logt, logr), kappa in opal.rosseland_means().items():
        assert abs(wd.rosseland_opacity(x, logt, logr) / kappa - 1) < 0.10  # type: ignore[attr-defined]  # tolerance: 10% covers OPAL grid interpolation and radiative-opacity EOS differences (physics.data.opal not yet fetched)


@expected_failure("no electron conduction in the degenerate core; Cassisi et al. 2007's conductive opacities are not "
                  "yet in physics.data")
def test_electron_conduction_is_cassisis() -> None:
    """Conductive opacity of degenerate carbon and oxygen against Cassisi, Potekhin, Pietrinferni, Catelan, Salaris
    (ApJ 661, 1094 (2007)), within 15 per cent."""
    from physics.data import cassisi2007  # type: ignore[attr-defined]
    wd = _wd()
    for (z, logrho, logt), kappa in cassisi2007.conductive_opacities().items():
        assert abs(wd.conductive_opacity(z, logrho, logt) / kappa - 1) < 0.15  # type: ignore[attr-defined]  # tolerance: 15% covers theoretical uncertainty of Coulomb-scattering conductive opacities across partial degeneracy (physics.data.cassisi2007 not yet fetched)


@expected_failure("no neutrino cooling: plasmon and pair neutrino losses are not in observer.matter.white_dwarf; Itoh et al. "
                  "1996's rates are not yet in physics.data")
def test_plasma_neutrino_losses_are_itohs() -> None:
    """The plasmon-decay neutrino emissivity of a hot carbon-oxygen core (log rho = 5 to 7, T = 1e7 to 1e8 K) against
    Itoh, Hayashi, Nishikawa, Kohyama (ApJS 102, 411 (1996)), within 10 per cent."""
    from physics.data import itoh1996  # type: ignore[attr-defined]
    wd = _wd()
    for (logrho, logt), q in itoh1996.plasmon_emissivity().items():
        assert abs(wd.plasmon_neutrino_emissivity(logrho, logt) / q - 1) < 0.10  # type: ignore[attr-defined]  # tolerance: 10% covers Itoh et al. (1996) analytic-fit accuracy vs numerical phase-space integrals (physics.data.itoh1996 not yet fetched)


@expected_failure("no freezing of the core: the one-component plasma's melting at Gamma = 175 and its latent heat are "
                  "not in the cooling; Gaia's Q branch (Tremblay et al. 2019) is not yet in physics.data")
def test_the_core_freezes_on_gaias_q_branch() -> None:
    """A carbon-oxygen core crystallises at the coupling Gamma = Z^2 e^2/(a k T) = 175 (Potekhin and Chabrier 2000),
    releasing latent heat ~ k T a nucleus; the pile-up it causes is the Q branch of Gaia DR2 (Tremblay et al., Nature 565,
    202 (2019)): the package's crystallisation magnitude M_G for 0.9 to 1.1 solar masses within 0.2 mag."""
    from physics.data import gaia_q_branch  # type: ignore[attr-defined]
    wd = _wd()
    for mass, mg in gaia_q_branch.onset().items():
        assert abs(wd.crystallisation_magnitude(mass) - mg) < 0.2  # type: ignore[attr-defined]  # tolerance: 0.2 mag covers Gaia DR2 Q-branch colour-magnitude width and C/O profile uncertainty (physics.data.gaia_q_branch not yet fetched)


@expected_failure("the core is carbon only; the carbon-oxygen profile of a 0.61 solar-mass core is not computed")
def test_the_core_is_carbon_and_oxygen() -> None:
    """The central oxygen mass fraction of a 0.61 solar-mass white dwarf is 0.596 (+0.134/-0.096 across the Kunz et al.
    2002 12C(alpha,gamma)16O rate limits, 0.500 to 0.730; Salaris et al. 2010, ApJ 716, 1241, arXiv:1005.1791, Fig. 3
    vector EPS). Earlier wording said 'about 0.7' (closer to profile 1, Salaris et al. 1997 with Caughlan et al. 1985)."""
    from physics.data import published
    r = published.row("salaris10_wd_061_central_o")
    x_o = _wd().central_oxygen_fraction(0.61)  # type: ignore[attr-defined]
    assert r.value - r.err_minus <= x_o <= r.value + r.err_plus, (x_o, r)


def main() -> int:
    return run_module(globals())


if __name__ == "__main__":
    raise SystemExit(main())
