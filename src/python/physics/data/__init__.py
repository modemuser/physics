"""The data modules: measured values as their sources print them, read from registry/data (procedure, rule 3).

Every measured number the package compares with comes from a module here, one module a source:

    codata                CODATA 2022 (NIST): the recommended values of the constants
    codata_transitions    CODATA 2022, Table XI: hydrogen's and deuterium's measured transition frequencies
    pdg                   the Particle Data Group: the API's summary values and the 2024 Review's tables
    nist                  the NIST Atomic Spectra Database: levels and ionization energies
    aznabaev2018          Aznabaev, Bekbaev and Korobov 2018: helium's nonrelativistic levels (published, computed)
    hydrogen_molecule     Hölsch et al. 2019 & NIST WebBook (Huber & Herzberg 1979): H2 and H2+ D_0, R_e, omega_e
    hf_limits             Lehtola 2019 (Table 3, finite-element): nonrelativistic Hartree-Fock limits for He, Be, Ne, Ar
    bethe_logs            Jentschura & Mohr 2005 / CODATA 2022 Table V: hydrogenic Bethe logarithms ln k_0(n, l)
    baiko2001             Baiko, Potekhin & Yakovlev 2001 Table I: Madelung constants K_M of bcc, fcc, hcp Coulomb crystals
    quark_masses          Huang & Zhou 2021 (Table 2), Bazavov et al. 2018: the six quark masses at one scale, and their ratios
    iaea                  the IAEA's LiveChart: ground states and levels of the nuclides
    planck                Planck 2018 VI: the cosmological parameters; the microwave sky's dipole (Planck 2018 I,
                          Planck 2013 XXVII) and its monopole T0 (FIRAS, Fixsen 2009)
    gwtc                  GWTC-1: the gravitational-wave remnants
    gpb                   Gravity Probe B and the Earth's values: frame dragging
"""
