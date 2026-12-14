# Run 2565: the rotation sheet, second round: the world in links, and the tesseract's rhyme with E8

A review of the rotation sheet (run 2561) asked whether the Planck sizes in decimals make sense and whether something
is missing. The Planck sizes are what an observer measures for one link. Missing was the other direction: measured
things in link units, pure numbers, the numbers the machine has to explain. Module `physics/rotation_sheet.py`, tests
`tests/test_rotation_sheet.py`, builder `tools/rotation_sheet.py`, page `sheets/rotation.pdf` (one A3 page).

## Searched first
- `registry.py find Planck units hierarchy`: CRY-356 (open: the dimensionless cosmological constant Lambda l_P^2),
  CRY-353 (open: v_EW / M_Pl), CRY-582 and CRY-597 (Newton's constant in steps), CRY-NEW-346 (put in: alpha_G = alpha(u)
  2^-120, 2^-127 at the hinge), CRY-NEW-348 (Planck 2018's parameters in the data), CRY-NEW-349 and CRY-NEW-352 (the
  universe's count, N alpha_G^2 = 1920 = 16 beth), BOD-055 and QUA-132 (old map: the heaviest body in Planck lengths,
  hbar as the unit of turn).
- `seen.py world in links Planck hierarchy`: CRY-445 and CRY-1572 (unrelated showcases); nothing on measured values
  over Planck sizes as one table.
- In the package: `modem.projection.gravitational_coupling` and `fine_structure` (the couplings at the hinge,
  `thermo.modem_information.HINGE_U`), `modem.tick_laws.universe_count`, `spacetime.cosmos.hubble`,
  `tests/modem/test_modem.py::test_gravity_is_the_charge_halved_once_per_tick_of_the_body` (alpha_G against CODATA,
  1.0049). E8's roots: `physics.e8.ROOTS`, coefficients on the simple roots (Bourbaki); no orthonormal form in the
  package until now (`e8.lattice.theta_series` enumerates E8 = D8 + glue directly, not the package's roots).
- New relative to run 2561 and CRY-NEW-346/349: the measured values over their Planck sizes gathered on the rotation
  sheet with their formulas and tests, the machine's law beside the four that have one; the Hubble time in Planck
  times read as 2 N alpha_G^(1/2), so that with N alpha_G^2 = 16 beth and alpha_G = 2^-127 it is the machine's
  2 x 16 beth x 2^(3 x 127/2); the package's E8 roots put in orthonormal coordinates and counted by form.

## Predictions (before the code)
1. m_e/m_P ~ 4e-23, m_p/m_P ~ 8e-20, alpha_G ~ 6e-39 and the machine's 2^-127 within half a per cent (test_modem:
   1.0049), so m_p/m_P within a quarter of a per cent of 2^-63.5.
2. e / sqrt(eps_0 hbar c) = sqrt(4 pi alpha) ~ 0.30; the machine's alpha_em = 1/128 at the hinge gives sqrt(4 pi/128),
   about 3.4 per cent high (the 6.6 per cent of alpha, halved by the root).
3. T_CMB/T_P ~ 2e-32; 1/(H0 t_P) ~ 8e60; t0/t_P a little below it; Lambda l_P^2 ~ 3e-122.
4. The Hubble time from spacetime.cosmos is 2 N alpha_G^(1/2) in Planck times (with t_P = l_P/c and G m_p/(c^2 l_P) =
   m_p/m_P); with the machine's 2^-127 it lands within one per cent of Planck 2018 (alpha_G's 0.49 per cent to the
   power 3/2).
5. The package's 240 roots, by Bourbaki's simple roots in orthonormal coordinates (Gram matrix = e8.CARTAN), are 112 of
   the form +-e_i +- e_j and 128 corners (+-1/2)^8 with an even number of minus signs.

## Results
1. Held: m_e/m_P = 4.19e-23, m_p/m_P = 7.69e-20 against the machine's 2^-127/2 = 7.67e-20 (measured/machine 1.0024);
   alpha_G = (m_p/m_P)^2 = G m_p^2/(hbar c) = 5.91e-39 against 2^-127 = 5.88e-39 (1.0049). The proton over the electron
   is CODATA's proton-electron mass ratio (1e-9).
2. Held: e/q_P = 0.303 = sqrt(4 pi alpha) (1e-9); the machine's sqrt(4 pi alpha_em), alpha_em = (1 - u^2)/beth = 2^-7,
   is 0.313; measured/machine 0.9665.
3. Held: T_CMB/T_P = 1.92e-32, 1/(H0 t_P) = 8.46e60, t0/t_P = 8.07e60 (the Julian year and the giga prefix are
   definitions, units.JULIAN_YEAR_S, units.PREFIX), Lambda l_P^2 = 3 Omega_Lambda (H0 t_P)^2 = 2.89e-122 (Planck 2018
   Table 2, Omega_Lambda).
4. Held: 1/(H t_P) of cosmos.hubble with the measured alpha_G equals 2 N alpha_G^(1/2) (1e-9); with alpha_G = 2^-127 and
   N alpha_G^2 = 16 beth (config, put in) the machine's Hubble time is 8.52e60, measured/machine 0.9926.
5. Held: the Gram matrix of BOURBAKI_E8 is e8.CARTAN; the 240 roots in orthonormal coordinates are all of squared length
   2, 112 whole (exactly the +-e_i +- e_j of D8) and 128 half (exactly the corners of the 8-cube with an even number of
   minus signs). D4's 24 roots are exactly the +-e_i +- e_j of four dimensions, and the even and odd half links together
   exactly the 16 corners (+-1/2)^4. In four dimensions a corner has squared length 1 (a short root of F4), in eight 2
   (as long as the roots): that is why the corners join the roots in E8 and stand apart in D4.

## The page
- A section "The world in links" under the big table: 8 rows, columns: the pure number with its formula, measured, the
  machine's law, machine, measured/machine, the test that checks it (test_masses_in_links, test_gravity_in_links,
  test_charge_in_links, test_cosmos_in_links). Machine laws: alpha_G^(1/2) = 2^-127/2; alpha_em 2^-beth = 2^-127
  (halvings put in); sqrt(4 pi alpha_em) with alpha_em = (1 - u^2)/beth = 2^-7; 2 N alpha_G^(1/2) with N alpha_G^2 =
  16 beth (put in). The exponents on the page are read off the Fractions, not typed.
- Beside the figure, one paragraph: the 16 half links are the corners of the tesseract, D4's roots +-e_i +- e_j, and
  E8's 240 roots the same construction one level up (the counts 112 and 128 printed from `e8_forms()`).
- To keep one A3 page: figure scale 5.4 to 4.9 cm, margins 1.4 to 1.2 cm, the big table's row stretch 1.3 to 1.08.
  Rendered at 60 dpi and read: one page, no collisions.

## Tests
- Red first: the six new tests and the widened typed-number test failed on the missing names (CODATA_READ, world,
  e8_roots); then all 15 green. `test_nothing_measured_is_typed` now allows four CODATA reads by name (eps_0, the
  electron and proton masses, the elementary charge) and still forbids any other.
- `test_config` green (no typed constant); `test_sides` green (the new imports: modem.projection,
  thermo.modem_information, spacetime.cosmos, spacetime.measured, e8).

## Slips
- The first build ran to two pages; the spacing above fixed it.
- A first draft typed the hinge as a fraction in a test; replaced by `thermo.modem_information.HINGE_U`.

## Limits
- The electron mass, the CMB temperature, the age and Lambda l_P^2 have no machine law in the package; their rows show
  the measured pure number only (CRY-356 stays open for Lambda).
- The machine's alpha_G and N are put in (config "gravity_halvings", "universe_combinations"); the charge's alpha_em at
  the hinge is 3.4 per cent off in e/q_P (6.6 per cent in alpha), as in test_modem.
- `tests/run_all.py` was not touched; the test module already has its line there (run 2561), so the new tests run with it.
