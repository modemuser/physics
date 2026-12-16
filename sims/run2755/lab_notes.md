# Run 2755: the Answers page corrected from its evidence, and its low-hanging experiments as targets

Test-driven physics: the chapter is the targets. Every experiment the three evidence files rate S (small) became a
test in the module of its subject, each stating its target and source, measured values read at source into
registry/data/published.csv and served by physics.data.published (new). Record CRY-NEW-550. No physics module changed.

## Searched first

Inputs read whole: the three evidence files of the private answers folder (A, B, C) (verdicts and
corrected texts for the 46 questions, with the S/M/L/XL experiments). For each experiment, whether a test already
states the target: tests/established (Planck's w, test_the_equation_of_state_is_plancks, kept as is),
atoms/test_alpha_from_the_hinge (1/alpha(0) at one loop within the budget 0.03; the tighter target is new here),
nuclei/test_few_body (run 2371, the light nuclei at m c^2/24: kept; the no-pin target with the day is new),
particles/test_pmns_turn and test_mass_law_guesses (the angles and splittings: kept; delta_CP's NuFIT range and the sum
below DESI are new). `scripts/registry.py find`: "proton decay" gives CRY-NEW-216, CRY-NEW-205, CRY-2091 (the
meeting rule keeps B; no lifetime against Super-K); "shadow photon", "helium nucleosynthesis", "interference third",
"quasar dipole", "strong CP theta": no record. `scripts/seen.py` with the same words: nothing on these targets.
Every record id the corrected page cites was checked to exist with a status that allows its mark's letter.

New relative to them: the measured rows (72, each with its doi or edition) and the 33 tests below; the Answers page re-marked
from the evidence's verdicts with every mark naming a record.

## Predictions (before the tests ran)

- Green from existing code: the EHT shadows (b_c = 3 sqrt3 M is the package's light circle), Bailey's muon and
  Botermann's Doppler (the lens and clock are exact Lorentz), Chou's 33 cm (the Schwarzschild clock), the pure inverse
  square (green_falloff(3)), D = 4 for GW170817, Sorkin's kappa = 0 (linear walk, quadratic reading), the proton
  above Super-K at the weak-strong meeting, colour allowing LHCb's exotics, no gluino partner in E8.
- Red: anything needing the link length (GRB dispersion, cavity anisotropy), an expansion law (Omega_K), a source
  count (quasar dipole), a decay channel list (neutron), the package's own neutron step (0.27 MeV, so Y_p far off),
  the deuteron at the day's scale (21 per cent low), theta-bar (order one), the screened 1/alpha(0) within the PDG's
  0.008 (one loop: 0.022 off).
- Unsure: delta_CP of the turn's construction against NuFIT's 3 sigma range.

## Results

Green (18): spacetime/test_relativity_bounds: Sgr A* 53.3 muas against 48.7 +- 7.0 (shadow) and 51.8 +- 2.3 (ring);
M87* 37.9 against 42 +- 3; Bailey 64.44 mus; Botermann; Chou 4.1e-17; no Yukawa term above 38.6 mum; D = 4; guard (a
turn above E9 keeps every distance, C^T A C = A for n = 10..13). quantum/test_foundation_bounds: Sorkin's kappa_3 below
Kauten's 3.1e-5. particles/test_particle_bounds: tau_p = 3.8e36 yr above 2.4e34; sum m_nu = 0.054 eV below 0.064;
delta_CP = 281.4 degrees inside both NuFIT 3 sigma ranges (124 to 364, 96 to 422); T_cc+ and P_c+ colourless with
charge +1; only the six gluons carry a colour octet. nuclei/test_bbn_targets: two guards (Y_p = 0.2500 from the
measured step; T_D = 0.105 MeV from the measured binding). spacetime/test_cosmology_bounds: the rows guard.
laws/test_established_reached: the source guard.

Expected failures (15), each stating its target: GRB quadratic dispersion (LHAASO E_QG,2 > 6.9e11 GeV) and cavity
anisotropy (Nagel) wait for the link length; Renou/Chen/Li scores wait for an imperfection model; the proton at every
meeting (7e22 yr); theta-bar 0.13 to 2.5 rad against 1e-10; the neutron's one way out; colour's averaging scale;
Y_p from the package's step 0.270 MeV (Y_p = 0.74); the deuterium bottleneck from the package's deuteron (1.76 MeV,
T = 0.083 against 0.105 MeV); the light nuclei with no pin; 1/alpha(0) = 137.058 against 137.036 +- 0.008 (PDG's
running error); Omega_K (no expansion law); the quasar dipole 0.01554 (no source count); baryon number moved by
radiation (no world count); every established result filled (43 of 208).

Predictions failed: none of the green ones; delta_CP came in green (inside 3 sigma, 2.7 sigma above 212 at 1 sigma).

The page: 44 answers re-stated by the verdicts; 16 states moved. Not yet to in part: quantum and gravity one theory,
black-hole information, holography, the masses, the nuclear force, non-locality beyond entanglement. Open to in part:
the heaviest element. In part to not yet: gravity's weakness. Open to not yet: dark energy and dark matter of one
order, dark matter, the neutron lifetimes, the proton, confinement, strong CP (theta-bar computed and missed), the muon's
moment (restated: since 2025 measurement and the lattice-based Standard Model agree), exotic hadrons (colour allows
LHCb's states, now a green test). Every mark names a record (39 bare marks before); the opening says what L, C, P, O
mean; the author block links the site; "Kept for later layers" says the solid's first layer has begun.

## Slips

- The Coxeter isometry guard was first written C A C^T: the package's element acts on columns, so C^T A C.
- Two passing docstrings stated misses (delta_CP at 1 sigma, the splittings); test_targets' guard caught them as
  misses written as passes; reworded to state the target only.
- Secrest's matter dipole from the kinematic formula: the paper prints ~0.007 only, no digits; the test waits for a
  function rather than typing it.
- Lambda_QCD with three flavours is not in PDG 2024; the row is PDG 2018's.
