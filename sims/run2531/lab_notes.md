# Run 2531: the first cosmological data; the universe's counts against 2^254 (cells: area x holons, gravity x einstein)

Searched first: CRY-NEW-344..347 (alpha_G = 2^-127 put in; the horizon where the inversion meets itself; S = A/4).
New data: Planck 2018 (Paper VI, Table 2, TT,TE,EE+lowE+lensing+BAO): registry/data/planck2018.csv, fetched by
fetch_cosmology.py (one GET of astropy's 12-parameter table), read by physics.spacetime.measured.
Units: the megaparsec from the exact au (149597870700 m) and the parsec's definition (648000/pi au).
Tested and predicted (before running):
- A flat universe's Hubble sphere is a hole: its mass M = rho_c (4/3) pi R_H^3 with rho_c = 3H^2/(8 pi G) has
  r_s = 2GM/c^2 = R_H = c/H, for every H (exact).
- With Planck's H0 (CODATA G, c, m_p): M in proton masses N = c^3/(2 G H0 m_p) = 5.5e79 = 2^265.6; baryons
  Omega_b N = 2^261.3; the horizon's information S = A/(4 l_P^2) = 2.25e122 nats = 2^406.7 bits; S equals the hole
  of N protons, 4 pi N^2 alpha_G (an identity once r_s = R_H).
- Against (1/alpha_G)^2 = 2^254: the total count is 2^11.6 above, the baryons 2^7.3 above.

Results (tests/spacetime/test_cosmology.py; reader new, so red first: the module was missing):
- The Hubble sphere of a flat universe is a hole, r_s = c/H, for every H (sympy, exact).
- Slips in my predictions (mental arithmetic): N = 2^264.893 (I said 265.6), baryons 2^260.541 (261.2), the
  horizon's bits 2^406.973 (406.7); the gaps over (1/alpha_G)^2 = 2^254 are 2^10.907 and 2^6.555 (I said 11.6, 7.2).
  And I guessed Omega_m = Omega_b + Omega_c + neutrinos; the table has Omega_m = Omega_b + Omega_c to 1e-5.
- The horizon's information equals the hole of N protons, 4 pi N^2 alpha_G, to 1.4e-7 (CODATA's own rounding).
Reading: the universe's matter is 2^265 protons' worth, its horizon 2^407 bits; neither is 2^256 (the total is
2^10.9 above Dirac's 2^254, the baryons 2^6.6 above).
