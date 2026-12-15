# Run 2716: beta equilibrium in dense matter, as established targets (the outer crust, the drip, uniform matter)

## Searched first

- The coordinator: registry.py find neutron star crust (CRY-1232, CRY-1275, CRY-1570, CRY-1875: none on the crust);
  seen.py neutron star crust (the static Hamiltonian, uniform bodies at the limit: none on the crust); registry.py
  find and seen.py electron capture drip: nothing. No record on beta equilibrium, neutron drip, the crust's sequence
  or deuteron crystals.
- Nearest: CRY-NEW-506 (run 2712: the end of the table, Maxium), CRY-NEW-507 (run 2713, the star:
  `star.equilibrium(mu_e)`, least (M c^2 + Z mu_e)/A over the chart's 7430 held nuclides at fixed mu_e, the lattice
  left out: Ni-62, Ca-48, Ge-82, Ni-78; `star.drip_mu_e()` = 24.3 MeV; `star.end_capture()`).

New relative to CRY-NEW-507: the Gibbs energy at fixed pressure with the bcc lattice in it (the transitions where
pressure and Gibbs energy are equal, as BPS), the sequence nuclide by nuclide against published tables, the machinery
checked with measured masses, the drip's mu_e and density against BPS, the deuteron crystal as a guard on the owner's
idea, and uniform n + p + e matter past the drip.

## What is tested, and why

Rule 22: established physics is the target list. The owner's idea (squeezed matter becomes a crystal of deuterons) is
tested through these targets, not as a target of its own.

Targets (sources: DOIs checked at api.crossref.org; numbers read from the papers into physics.data):
1. The outer crust's sequence of equilibrium nuclei, lattice in the Gibbs energy:
   - Baym, Pethick and Sutherland 1971 (ApJ 170, 299, doi:10.1086/151216) as recomputed with the same Myers-Swiatecki
     masses by Ruester, Hempel and Schaffner-Bielich 2006 (PRC 73, 035804, doi:10.1103/PhysRevC.73.035804), Table II:
     Fe-56, Ni-62, Ni-64, Se-84, Ge-82, Zn-80, Ni-78, Fe-76, Mo-124, Zr-122, Sr-120, Kr-118 (drip). BPS's own pages
     past the first are behind a human check at ADS; their first page gives the drip at 4.3e11 g/cm^3 and Fe-56 up to
     8e6 g/cm^3, then Ni-62.
   - the modern sequence from measured masses (Ruester 2006 Table VII, AME 2003 first, BSk8 beyond): Fe-56, Ni-62,
     Ni-64, Ni-66, Kr-86, Se-84, Ge-82, Zn-80 (measured part), Zn-82, Pd-128, Ru-126, Mo-124, Zr-122, Sr-120, Kr-118.
   Figure of merit: the longest common subsequence of the package's sequence and the table's, over the table's length.
   The machinery check: with measured masses (data.iaea, the chart where none is measured) the measured part.
2. The neutron drip: mu_e = 26.19 MeV, rho = 4.32e11 g/cm^3 (Ruester Table II, BPS's masses); BPS's 4.3e11 g/cm^3.
3. The deuteron crystal (a guard on the idea, a fact of the package's numbers): g_d = (M_d c^2 + mu_e + (4/3) E_L)/2
   with its bcc lattice is never the lowest Gibbs energy a nucleon, from the electron's rest energy to past the drip.
4. Uniform n + p + e matter in beta equilibrium (mu_n = mu_p + mu_e, n_p = n_e): the ideal gases' x_p at n_0 = 0.16
   fm^-3 near 1/200 (a fact); the target Akmal, Pandharipande and Ravenhall 1998 (PRC 58, 1804,
   doi:10.1103/PhysRevC.58.1804): x_p of the A18+dv+UIX* matter, read in the text (0.073 at 0.204 fm^-3, the low-density
   phase at its transition) and from Tables VI (corrected) and VII at 0.16 fm^-3 through E_sym = E_PNM - E_SNM.

## Predictions (before computing)

- The chart's sequence at fixed pressure with the lattice: close to run 2713's at fixed mu_e: Ni-62 first (no Fe-56),
  then Ti-50 or Ca-48, Ge-80 or Ge-82, Zn-78 or Zn-80, Ni-78, Ni-80, then a heavy N = 82 or larger nucleus near the
  drip. Figure of merit against BPS 3 or 4 of 12 (Ni-62, Ge-82 or Zn-80, Ni-78); against Table VII 3 or 4 of 15:
  expected failures.
- With measured masses the machinery gives the measured part of Table VII whole: Fe-56, Ni-62, Ni-64, Ni-66, Kr-86,
  Se-84, Ge-82, Zn-80 in order (8 of 8), each takeover within 0.1 MeV in mu_e (the IAEA's file is AME 2020, not 2003).
  Fe-56 to Ni-62 at mu_e = 0.95 MeV.
- The drip with the chart and the lattice: mu_e 24.5 to 25.5 MeV (the lattice raises the electrons' mu_e at a given
  pressure), against 26.19: expected failure (tolerance 0.5 MeV, the spread of the published tables, 26.09 to 26.29).
  Density at the drip 3 to 4e11 g/cm^3.
- The deuteron crystal: never the lowest. Its margin least at the lowest mu_e: g_d - g_eq about 7.6 MeV a nucleon
  ((M_d + m_e)/2 = 938.06 against Fe-56's 930.4); against free neutrons g_d < m_n c^2 only for mu_e < 2 m_n - M_d =
  3.52 MeV, where the iron group is about 7 MeV a nucleon cheaper. The gap widens with mu_e (slope 1/2 against Z/A).
- Ideal n + p + e at 0.16 fm^-3: x_p between 0.0040 and 0.0055 (the textbook's 1/200). APR's x_p at 0.16 from its
  tables (E_sym about 34 MeV): 0.04 to 0.06; at 0.204: 0.073 read. The package's ideal gases: expected failure (an
  order of magnitude low).

## Results (physics.nuclei.crust; tests/nuclei/test_crust.py: 10 ok, 4 expected failures)

The construction. At fixed pressure P, for each nucleus (Z, N) of mass M:
    P = P_e(x) + n_N E_L / 3,   E_L = C Z^2 alpha hbar c / a,   a = (3 Z / (4 pi n_e))^(1/3),   C = star.madelung('bcc')
    g = (M c^2 + Z mu_e + (4/3) E_L) / A,   mu_e = m_e c^2 sqrt(1 + x^2)
the equilibrium nucleus is the least g; a takeover is g_a(P) = g_b(P); the drip is min g = m_n c^2.
- The lattice coefficient per cubic constant (n a^3 = 2): C (8 pi / 3)^(1/3) = -1.8196167 against the published
  -1.81962 (Ruester eq. 4): REACHED (3e-6).
- Without the lattice the Gibbs minimum is star.equilibrium's (to 1e-9 MeV) and the drip star.drip_mu_e's (24.323).

The machinery with measured masses (data.iaea where measured, the chart elsewhere), against Table VII (AME 2003 first):
    Fe-56 0.951 (0.95)  Ni-62 2.612 (2.61)  Ni-64 4.337 (4.34)  Ni-66 4.465 (4.46)  Kr-86 5.646 (5.64)
    Se-84 8.573 (8.38)  Ge-82 11.419 (11.43)  Zn-80 15.35 (14.61, set by BSk8's Zn-82 in the table)
  (mu_e in MeV at the top of each layer; the table's in brackets). The measured part whole and in order, 8 of 8; six of
  seven takeovers within 0.02 MeV; Se-84 to Ge-82 at 8.57 against 8.38: EXPECTED FAILURE (tolerance 0.1 MeV). The
  0.19 MeV needs Ge-82 0.21 MeV more bound in the table's masses than in the IAEA file (mass excess -65415.1 +- 2.2
  keV): AME 2003's Ge-82 revised since is the likely cause (a reading, not checked at source).
- BPS's first page: Fe-56 first, Ni-62 next, above about 8e6 g/cm^3: Fe-56's top at 8.09e6 g/cm^3 with measured
  masses: REACHED.

The package's chart (its own masses), lattice in:
    Ni-62 2.82, Ti-50 2.93, Ni-64 3.59, Ge-74 4.24, Ge-76 6.26, Ge-78 8.24, Ge-80 10.04, Ge-82 12.33, Zn-78 12.49,
    Zn-80 16.14, Ni-78 19.75, Ru-126 20.39, Mo-124 22.81, Mo-126 23.55, Zr-122 24.81, Mo-130 25.49, Ba-182 25.78 (drip)
- Against BPS (Table II, 12): in common in order Ni-62, Ni-64, Ge-82, Zn-80, Ni-78, Mo-124, Zr-122: 7 of 12,
  17 layers against 12: EXPECTED FAILURE. No Fe-56 (the chart puts Ni-62 lowest at the lowest mu_e), the N = 50 run
  comes as germanium isotopes before it, the N = 82 run starts at Ru-126 and the drip nucleus is Ba-182 (N = 126)
  against Kr-118.
- Against Table VII (15): 7 of 15 in order (Ni-62, Ni-64, Ge-82, Zn-80, Ru-126, Mo-124, Zr-122): EXPECTED FAILURE.
- The drip: mu_e = 25.78 MeV, rho = 4.09e11 g/cm^3, P = 7.25e28 Pa (7.25e29 dyn/cm^2), n_b = 2.45e-4 fm^-3, nucleus
  Ba-182; BPS 26.19 MeV (Table II), 4.3e11 g/cm^3 (abstract): REACHED at the tolerances set before computing
  (0.5 MeV, 10 per cent): 0.41 MeV low, 5 per cent low. Said plainly: 0.41 MeV is outside the published tables' own
  spread (26.09 to 26.29), and the nucleus at the drip is not BPS's. The lattice moves the drip from 24.32 to 25.78.

The deuteron crystal (the guard on the owner's idea), g_d = (M_d c^2 + mu_e + (4/3) E_L)/2 (M_d measured), at 400
pressures from mu_e = m_e c^2 to twice the drip's pressure:
- NEVER the lowest. Least margin over min(g_eq, m_n c^2): 7.67 MeV a nucleon, at the lowest pressure (g_d = 938.06
  against the chart's Ni-62 at 930.39); largest 13.25 at twice the drip. Against the free neutron alone it is cheaper
  only below mu_e = 3.534 MeV (2 m_n c^2 - M_d c^2 = 3.517 by hand, the lattice adds 0.017), where the iron group is
  7.7 MeV a nucleon cheaper. The deuteron costs (M_d + mu_e)/2 and gains half its electron for every nucleon: slope 1/2
  in mu_e, against Z/A = 0.30 to 0.45 for the equilibrium nuclei, so the gap only widens.

Uniform matter, ideal n + p + e (two modes a momentum, each species its own mass; n_p = n_e, mu_n = mu_p + mu_e):
- x_p = 0.0027 (0.08 fm^-3), 0.0049 (0.16), 0.0060 (0.204), 0.0086 (0.32); at 0.16: mu_e = 56.2 MeV,
  mu_n = 996.1 MeV. The textbook's 1/200: fact HELD.
- APR's x_p: 0.054 at 0.16 (from Tables VI, VII: E_sym = 17.94 + 16.00 = 33.94 MeV, 4 E_sym (1 - 2x) = mu_e = mu_mu,
  computed in the test), 0.073 at 0.204 (read): EXPECTED FAILURE, the package an order of magnitude low (no symmetry
  energy of interacting nucleons in the package).

Against the predictions: chart sequence 3 or 4 of 12 FAILED (7 of 12, better); Table VII 3 or 4 of 15 FAILED (7);
the measured part whole and in order HELD, every takeover within 0.1 MeV FAILED (Se-84 0.19); Fe-56 to Ni-62 at
0.95 HELD (0.951); drip 24.5 to 25.5 MeV FAILED (25.78: the lattice moves it more than guessed); density 3 to 4e11
FAILED (4.09e11); deuteron never lowest HELD, least margin 7.6 HELD (7.67), 3.52 MeV HELD (3.53); ideal x_p 0.0040
to 0.0055 HELD (0.0049); APR's 0.04 to 0.06 at 0.16 HELD (0.054).

## Slips

- The first scan (3000 pressures) took 12 s for the chart; 800 gives the same layers and takeovers to 3e-11 MeV, 400
  misses one: 1000 kept.
- The drip's tolerance was written as "the published spread"; the spread is 0.2 MeV and the tolerance 0.5: the words
  were corrected, the number kept as set before computing.

## Limits

- Zero temperature; no electron screening, exchange or correlation; the bcc lattice for every nucleus; no
  deformation input beyond what the chart's masses carry. The chart's masses past the measured ones carry its two
  fitted numbers (set on A up to about 270).
- The deuteron crystal is compared at the same pressure with one nucleus at a time (no mixtures, no neutron gas
  beside it); past the drip the comparison is with the free neutron at rest, a lower bound on the neutron gas's mu_n.
- Uniform matter: ideal gases, no muons in the package's (APR's target includes them), no interactions.

## Borrowed

Nothing new: the counting, the lattice and the chart are run 2713's; BPS's construction (least Gibbs energy at fixed
pressure, the lattice's (4/3) E_L) is thermodynamics of the package's pieces. No Setting added or changed.
