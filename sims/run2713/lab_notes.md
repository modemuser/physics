# Run 2713: a compact star as a solid of end nuclei, squeezed by its own gravity

## Searched first

- registry.py find: chandrasekhar, neutron star, tidal, degeneracy, magnetar, Tolman Oppenheimer, mass radius,
  white dwarf; seen.py: neutron star radius, white dwarf degeneracy.
- Found: CRY-NEW-506 (run 2712: the end of the table, Maxium (146, 240), the bcc crystal at contact, a uniform
  Newtonian ball of 16.4 km at 1.44 suns); CRY-140 (open, old map: the uniform-sphere energy argument for M_Ch in
  Lean, demoted to a top-down template); CRY-445/446/447 (parked archives of the same); COS-014, COS-015 (parked: a
  star at rest, the heaviest star the push can hold); QUA-110 (parked: the push of like bodies that cannot share a
  place); CRY-1232, CRY-1275 (uniform bodies at the limit, M/R = 4/3 in the isotropic radius); spacetime.jacobson
  (run 2605: Einstein's equation from delta Q = T dS on the package's clock and ruler, no matter source, a ball only
  as a test source).
- Nothing on: the Fermi counting of a gas of electrons as a pressure, white dwarfs, Sirius B, the interior equation
  with pressure, a mass-radius curve, J0740+6620, tidal deformability, the crust's shear modulus, magnetar QPOs.

New relative to CRY-NEW-506: pressure (electrons counted by the sixteen's two modes; the Coulomb lattice by Ewald's
sum), the interior equation derived from the package's Einstein tensor with a perfect-fluid source, the white dwarf
check, the full mass-radius curve with the count's hard core at contact, the tidal Love number, the stability of
Maxium against electron capture in the electron sea, and the torsional modes of a whole-solid star.
New relative to CRY-140: done on the package's objects (counting of momenta on the periodic net, the walk's
dispersion's far view), not a uniform-sphere energy estimate.

## What is tested, and why

The idea (CRY-NEW-506): a compact star is a solid of Maxium nuclei in a sea of electrons, squeezed by its own gravity.
To test it the package needs a pressure, an interior equation and the star's numbers against what is measured.
The machinery is checked first on white dwarfs, where the same equations with electrons are textbook and measured.

Targets (each a test; sources read from the papers, DOIs checked at api.crossref.org, numbers in physics.data):
0. Chandrasekhar's limit M_Ch = (sqrt(3 pi)/2) omega_3 (hbar c / G)^(3/2) / (mu_e m_u)^2 (Chandrasekhar 1931 ApJ 74,
   81; 1935 MNRAS 95, 207) as the largest mass of the package's white dwarfs (carbon-12, mu_e = A/Z); Sirius B
   (Bond et al. 2017, ApJ 840, 70: M = 1.018 +- 0.011, R = 0.008098 +- 0.000046 R_sun) on the curve.
2. The hydrostatic balance from the package's Einstein tensor and a perfect fluid is Tolman-Oppenheimer-Volkoff's
   (Tolman 1939, Phys. Rev. 55, 364; Oppenheimer and Volkoff 1939, Phys. Rev. 55, 374), Newton's in the slow limit.
3. NICER: J0030+0451 (Miller 2019, Riley 2019) and J0740+6620 (Riley 2021 ApJL 918 L27: 12.39 +1.30 -0.98 km at
   2.072 +0.067 -0.066; Miller 2021 ApJL 918 L28: 13.7 +2.6 -1.5 km at 2.08 +- 0.07); the maximum mass at least
   Fonseca 2021's 2.08 - 0.07 (ApJL 915 L12); GW170817's Lambda_1.4 = 190 +390 -120, 90 per cent (Abbott et al.
   2018, PRL 121, 161101).
4. The fundamental torsional mode (l = 2, n = 0) at SGR 1806-20's lowest QPO, 18 Hz (Israel et al. 2005 ApJ 628
   L53: 18, 30, 92.5 Hz; Watts and Strohmayer 2006 ApJ 637 L117: 18, 26, 30, 92.5, 626.5 Hz).

## Predictions (before computing)

- Chandrasekhar: the package's largest white dwarf (mu_e = 2) 1.45 to 1.46 suns (Newtonian structure with the full
  electron gas; 5.83 / mu_e^2), within 0.5 per cent of the formula. With the general-relativistic balance a little
  lower (unstable before the limit), within 2 per cent.
- Sirius B: the ideal zero-temperature curve at 1.018 suns gives R about 0.0078 R_sun (about 4 per cent below the
  measured 0.008098, far outside the internal 0.6 per cent): expected failure; the reason heat (25 000 K) and the
  hydrogen layer, not in the package. The lattice energy shrinks it by a further 1 to 2 per cent.
- The Maxium crystal: at contact the electrons' Fermi momentum p_F c about 200 MeV, pressure about 3e32 Pa, the
  lattice's (Madelung) pressure about -12 per cent of it; P / (rho c^2) about 0.02: electrons cannot hold a 1.4-sun
  star of it. Electrons alone hold at most M_Ch(mu_e = 386/146) about 0.84 suns.
- Past contact: the count forbids two end nuclei sharing roots (fusing 2N = 480 > 240): a hard core, incompressible at
  the contact density 1.54e17 kg/m^3. The package says nothing more; the pressure stops there and the core is the
  count's hard core (infinite sound speed: a reading the package does not exclude, but it breaks causality).
- Star with the hard core: R(1.4 suns) 17 to 20 km (16.4 km core plus an electron-held envelope of a few km), against
  NICER's 12.7 to 13.0: expected failure. Maximum mass about 9 suns (incompressible: 2M/R -> 8/9 at R about 30 km):
  the 2.08 target reached, J0740's radius at 2.08 about 19 km against 12.4 and 13.7: expected failure.
- Lambda_1.4 several thousand (compactness about 0.12): expected failure against 190 +390 -120.
- Torsional l = 2 of a whole-solid star: about 100 to 300 Hz, not 18: expected failure.
- Stability of Maxium in the electron sea: Maxium + e -> (145, 240) + n needs mu_e above about
  m_n - m_p + S_p = 2.1 MeV; at contact mu_e is about 200 MeV: the package's own chart says the core cannot be Maxium.
  The deep matter drips neutrons (Gibbs per nucleon above m_n c^2 at mu_e of tens of MeV).

## Results (physics.nuclei.star; tests/nuclei/test_star.py: 15 ok, 5 expected failures)

The pressure, from counts.
- Two modes a place (quantum.fermions: nilpotent, anticommuting): two electrons a momentum.
- The momenta 2 pi m / n of a periodic net inside |k| < k_F, two each, per place: g k_F^3 / (6 pi^2) within 0.3
  per cent at n = 96 (k_F = 1/2 to 3/2).
- The walk's dispersion cos w = cos m cos qx cos qy cos qz (spacetime.net's own formula, checked on its box) is
  w^2 = m^2 + q^2 in the far view (relative error 4e-6 at m, q of 1e-2, falling as the square).
- The gas, x = p_F / (m c): n = g x^3 / (6 pi^2 lambda^3), eps = (g m c^2 / ((4 pi)^2 lambda^3)) [x (2x^2 + 1)
  sqrt(1 + x^2) - asinh x], P = n mu - eps = (g m c^2 / (6 pi^2 lambda^3)) int_0^x t^4 / sqrt(1 + t^2) dt; equal to
  quadrature of the count, to n^2 d(eps/n)/dn, and to the slow (2/5 n p_F^2/2m) and fast (eps/3) limits.
- The Coulomb lattice by Ewald's sum, E / ion = C Z^2 e^2 / a: C = -0.8959293 (bcc), -0.8958736 (fcc). Strained at
  fixed volume: c44 = 0.18277, c' = 0.02449, mu_eff = (2c' + 3c44)/5 = 0.11946 n Z^2 e^2 / a (Ogata and Ichimaru's
  0.1194; Horowitz and Hughto 2008 quote it).

The interior equation (derived, not borrowed as a law). spacetime.jacobson.einstein_tensor on
-e^(2 Phi) dt^2 + dr^2/(1 - 2m/r) + r^2 dOmega^2, the coupling turn/eta = 8 pi (run 2605), source
T^a_b = diag(-eps, p, p, p), nabla_a T^a_r = 0:
    dm/dr = 4 pi r^2 eps,   dPhi/dr = (m + 4 pi r^3 p) / (r (r - 2m)),   dp/dr = -(eps + p) dPhi/dr
= Tolman-Oppenheimer-Volkoff exactly (sympy); lowest order in 1/c^2: dp/dr = -rho G m / r^2 (Newton). Target hits.
What is borrowed: the perfect-fluid source (a crowd of counts at rest seen from far), and Jacobson's principle as
before (config law_clausius_local_horizon). Outside, the package's N^2 = 1 - 2M/R (Birkhoff).

White dwarfs (carbon-12, mu_e = A/Z = 2).
- Newtonian largest mass 1.4562974 suns; Chandrasekhar's (sqrt(3 pi)/2) omega_3 (hbar c/G)^(3/2) / (mu_e m_u)^2 =
  1.4562975 (omega_3 = 2.018236 from Lane-Emden in the test), 5.825 / mu_e^2: REACHED (1e-7). (The "1.44" of the
  brief is the older rounding; 5.83/4 = 1.457.)
- With the interior equation: largest 1.4166 suns (2.7 per cent lower; the balance turns unstable first).
  With the lattice, Newtonian: 1.4237.
- Sirius B at 1.018 suns: electrons and lattice 0.007569 R_sun, electrons alone 0.008004 (0.008122 at 1.007, so the
  electrons-alone curve passes inside the box); measured 0.008098 +- 0.000046. Expected failure (6.5 per cent small
  with the package's full matter; heat 25 369 K and the hydrogen layer are not in the package).

The star of end nuclei (Maxium, Z = 146, N = 240; bcc lattice in the electron gas).
- At contact (R = 8.78 fm, rho = 1.54e17 kg/m^3, a = 9.98 fm): x = 391, mu_e = 200 MeV, P = 2.45e32 Pa,
  P/eps = 0.017; the lattice's pressure -12.6 per cent of the electrons'.
- Electrons and lattice alone: the largest star 0.664 suns (x_c = 28).
- Past contact: the count forbids two end nuclei sharing roots (fusing needs 2N = 480 > 240): the hard core, eps held
  at contact for every higher pressure.
- With it: R = 23.3 km at 1.34 suns, 23.2 at 1.40, 1.44 and 2.07; the core 13.8 km (1.34), 14.1 (1.40), 16.8 (2.07);
  an electron-held envelope of 6 to 9 km (surface density about 1e7 kg/m^3, where the lattice cancels the electrons).
  NICER: expected failure (23 km against 12.4 to 13.7).
- Largest mass 8.94 suns at 30.1 km, 2M/R = 0.877 (Buchdahl's 8/9 the bound): J0740's 2.08 - 0.07 REACHED.
- Love number: k2 = 0.060, C = 0.089, Lambda_1.4 = 7175 (GW170817: 190 +390 -120): expected failure.
- Torsional l = 2, n = 0 of the whole-solid star (Aki-Richards toroidal equation; Lamb's uniform sphere
  kR = 2.5011 checked): 213 Hz local, 193 Hz from far (sqrt(1 - 2M/R)); SGR 1806-20's lowest 18 Hz: expected failure.
- The end nucleus in the electron sea (the package's own chart): Maxium + 2e -> (144, 240) + 2n opens at
  mu_e = 1.71 MeV; at the centre mu_e = 200 MeV: expected failure. The chart's equilibrium nucleus, least
  (M c^2 + Z mu_e)/A over the 7430 held nuclides: Ni-62 (mu_e 0.5 to 2 MeV), Ca-48 (5), Ge-82 (10), Ni-78 (20); never
  the end nucleus; neutron drip of the equilibrium matter at mu_e = 24.3 MeV.

Against the predictions: Chandrasekhar within 0.5 per cent HELD (1e-7); GR white dwarfs within 2 per cent FAILED
(2.7); Sirius B 4 per cent small FAILED in size (6.5 with the lattice); P/eps 0.02 HELD (0.017); lattice -12 per
cent HELD; electrons alone 0.84 FAILED (0.66: the lattice and GR); R(1.4) 17 to 20 km FAILED (23.2: the envelope is
thicker than guessed); largest about 9 suns at 30 km HELD; Lambda several thousand HELD; torsion 100 to 300 Hz HELD;
capture about 2 MeV HELD (1.71, two protons at once); drip at tens of MeV HELD (24.3).

## Slips

- P = n mu - eps loses every digit in the slow gas (n mu and eps cancel to x^5): P is summed as
  int t^4 / sqrt(1 + t^2); the derivative check runs from x = 0.3 up for the same reason.
- Hinderer's k2 formula cancels to C^5: at C = 1e-4 it gave 1.5e-4 in floats; it takes mpmath numbers (fifty
  digits give 0.7500 for the uniform ball).
- The table's interpolant derivative was rebuilt at every call (the Love run took minutes); end_capture called the
  E8 closures at every nuclide (count_capacity is not cached): hoisted.
- A first count test at n = 48 missed by 7.5 per cent at k_F = 1/2 (too few momenta across): n = 96.

## Limits

- Zero temperature; no electron screening of the lattice, no exchange or correlation of the electrons; no magnetic
  field. The hard core has infinite sound speed (breaks causality); the package gives nothing past contact but the
  count's no.
- The torsional mode is Newtonian on the relativistic profile, read from far by the surface clock; the shear modulus
  in the hard core is the Coulomb crystal's (what hard spheres at contact resist is not in the package).
- Composition: the star is all end nuclei by the idea under test; the package's chart says otherwise (above).
- The equilibrium nucleus leaves out the lattice energy; the chart's two fitted numbers were set on A up to about 270.

## Borrowed, for the ledger (not in config: this run does not edit config.py)

- the perfect-fluid source T^a_b = diag(-eps, p, p, p) (used by nuclei.star.interior_equations);
- Hinderer's tidal equation and k2 formula (ApJ 677, 1216, 2008) (nuclei.star.star with love=True, love_k2);
- the Newtonian toroidal equation (Aki and Richards) and the surface clock for its frequency (end_star_torsion).

## Next run's targets

- The outer crust: the chart's equilibrium sequence (Ni-62, Ca-48, Ge-82, Ni-78 ...) against Baym, Pethick and
  Sutherland 1971 (ApJ 170, 299) and the sequences from measured masses (Fe-56, Ni-62, Ni-64, Ni-66, Kr-86, Se-84,
  Ge-82, Zn-80, Ni-78/Ni-80, Mo-124, Kr-118 at the drip; numbers to be read at source); the drip at mu_e near 26 MeV
  and 4e14 kg/m^3; the lattice in the Gibbs energy.
- The star with that matter and a free-neutron gas past the drip (the same counting with m_n): Oppenheimer and
  Volkoff's 0.7 suns as the machinery's check, then what pushes nucleons apart in the core (NICER, J0740, GW170817).
- The crust alone (its thickness, about 1 km in the textbook) and its torsional modes against 18, 26, 30 Hz.
