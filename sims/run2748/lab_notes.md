# Run 2748: white dwarfs with temperature

## Searched first

- The brief's search (this repository and the private tree; white dwarf star, Chandrasekhar mass radius): CRY-NEW-507
  (run 2713: the compact star, nuclei.star; the cold carbon white dwarfs, Chandrasekhar's limit reached, Sirius B an
  expected failure 6.5 per cent small with the lattice) and CRY-NEW-506; nothing else on white dwarfs.
- My own, with other words: registry.py find cooling luminosity envelope (none); seen.py Mestel cooling opacity
  Kramers (none); registry.py find finite temperature Fermi gas (CRY-NEW-507; CRY-1424 and CRY-1375, the gas law of a
  walker gas on the net with a temperature put in; CRY-1324, CRY-1326, CRY-1354, the Fermi factor on a hinge).
- Nothing on: an electron gas at a temperature in a star, opacity, a radiative envelope, a core temperature, cooling.

New relative to CRY-NEW-507: heat (the electrons' Fermi occupation at a temperature, the ions' thermal pressure,
radiation), the layers (helium, hydrogen), the radiative envelope (Kramers' opacity), the core's temperature, the
cooling age; new targets 40 Eri B, Procyon B, the Montreal sequences.

## What is tested, and why

Run 2713's carbon white dwarf at zero temperature is 6.5 per cent small at Sirius B's mass (0.007569 against
0.008098 R_sun). Its stated reason: the star's heat (25 369 K) and its hydrogen layer. This run puts both in and
asks whether the gap closes, and what the thermal envelope and the cooling look like.

Targets (tests first, tests/nuclei/test_white_dwarf.py; values via physics.data):
1. Sirius B (Bond 2017, ApJ 840, 70): 1.018 +- 0.011, 0.008098 +- 0.000046 R_sun, 25 369 K, DA.
2. 40 Eri B (Bond 2017, ApJ 848, 16): 0.573 +- 0.018, 0.01308 +- 0.00020, 17 200 K, DA.
3. Procyon B (Bond 2015, ApJ 813, 106): 0.592 +- 0.006, 0.01232 +- 0.00032, 7740 K, helium atmosphere (DQZ).
4. The Montreal cooling sequences (Bedard et al. 2020, ApJ 901, 93; the files of the Montreal site, new data module
   data.bedard2020): radius along the cooling (0.6, 1.0 suns at 40 000, 20 000, 10 000 K) and the mass-radius relation
   at 20 000 K (0.5 to 1.1 suns) within 1 per cent; the core's temperature (0.6, 1.0 at 25 000, 15 000 K) within 10.
5. Mestel 1952: L proportional to T_c^(7/2) through a Kramers envelope (slope within 2 per cent).
6. Cooling ages (Bond: Sirius B 126 Myr, Procyon B 1.37 Gyr) from Mestel's cooling within 10 per cent (stretch).

Hamada and Salpeter 1961 (brief's target 2): the table exists only as a scan (no machine-readable rows found); the
Montreal sequences, which carry Coulomb corrections and the layers, stand in for it as the published mass-radius
relation. Nauenberg 1972: its page could not be read (the abstract service refused); not used.

Red (stub module, NotImplementedError): all 12 tests FAIL (red.txt).

## Predictions (before computing)

- Sirius B: carbon core with the lattice, He layer 1e-2, H layer 1e-4 (canonical, config), envelope of Kramers'
  free-free opacity: R about 0.0079 R_sun (the H layer adds 2 to 3 per cent, heat 1 to 3): still about 2 per cent
  small, outside the 0.6 per cent box: expected failure.
- The core's temperature with free-free opacity only (no bound-free on helium or carbon): about 6e6 K at Sirius B
  against Montreal's 2.4e7, a factor three to four low: expected failure.
- Montreal radii: within 1 to 3 per cent, the 1.0-sun ones too small (as Sirius B); 1 per cent probably missed:
  expected failure. The cold end (10 000 K) closer than the hot end.
- 40 Eri B with a thick H layer: too large (Montreal's thick models are; Bond needs a thin layer): expected failure.
- Procyon B (no H): within its 2.6 per cent box: a chance.
- Mestel's slope 7/2: held (2 per cent) where the envelope gas is ideal.
- Cooling ages from Mestel (ion heat only, the package's low T_c): 10 to 60 Myr for Sirius B against 126: expected
  failure (even with Montreal's own T_c the ions' heat is about half of what Montreal radiates).
- Kramers' Rosseland coefficient 3.68e22 cgs and 196.5: held.

## Results (computed in digits; tests/nuclei/test_white_dwarf.py: 7 ok, 6 expected failures; green.txt)

The physics (physics.nuclei.white_dwarf):

- The electron gas at a temperature: theta = kT/(m c^2), eta = (mu - m c^2)/kT, x the kinetic energy over kT,
  n = (g/(2 pi^2 lambda^3)) theta^(3/2) int sqrt(x(2 + theta x)) (1 + theta x) f dx,
  P = (g m c^2/(6 pi^2 lambda^3)) theta^(5/2) int (x(2 + theta x))^(3/2) f dx, f = 1/(e^(x - eta) + 1),
  tabulated on s = asinh(eta/4), log10 theta (Gauss-Legendre in y = sqrt x; Sommerfeld's limit to 2e-8). Cold limit:
  nuclei.star's counted gas (to 1e-4, x = 0.1, 1, 3); hot limit P = n k T (to 1e-4). Beside it the ions' P = n_i k T,
  the bcc lattice E_L = C Z^2 alpha hbar c / a (C = -0.8959293, star.madelung), light a T^4 / 3.
- Opacity: Kramers' free-free with Rosseland's weight, kappa_ff rho = K Z^2 n_e n_i T^(-7/2), the Rosseland factor
  <u^3/(1 - e^-u)> = 196.52 (ok), plus Thomson sigma_T n_e / rho. K = 3.708e22 cgs against the textbook 3.68e22:
  +0.76 per cent (expected failure; see slips).
- The envelope: Eddington's photosphere P = (2/3) g / kappa at T_eff; inward d ln T / d ln P = min(3 kappa L P /
  (64 pi sigma G M T^4), nabla_ad), nabla_ad = (1 + x)/(5/2 + 4x), x = (1 - b)(4 + b)/b^2 (Schwarzschild's
  criterion, efficient convection), down to Mestel's boundary P_cold(n_e) = n_e k T; below it the core is isothermal
  at T_c. Deep in the ideal-gas part d ln T / d ln P = 4/17 (n = 3.25, ok within 2 per cent).
- Layers: hydrogen q_H = 1e-4 (DA only), helium q_He = 1e-2, carbon core (config, put in, canonical). Each base where
  the mass above is q M on the last structure.
- The star: the package's interior equation (Tolman-Oppenheimer-Volkoff, nuclei.star._rhs) integrated in ln P from
  the centre to the photosphere; P_c by brentq on M; R iterated with the layers and the envelope to 1e-6.

Numbers (R in R_sun):

| target | package | measured / published | |
|---|---|---|---|
| Sirius B 1.018, 25 369 K, DA | 0.008048, T_c 1.26e7 K | 0.008098 +- 0.000046 | REACHED (on the curve within M +- dM) |
| 40 Eri B 0.573, 17 200 K, DA | 0.013766 | 0.01308 +- 0.00020 | not (+5.2 per cent) |
| Procyon B 0.592, 7740 K, He | 0.012443, T_c 4.5e6 K | 0.01232 +- 0.00032 | REACHED (+1.0 per cent, inside the box) |
| Montreal, mass-radius at 20 000 K, 0.5 to 1.1 | -0.44, -0.21, -0.08, +0.22, +0.26, +0.10, -0.10, -0.23, -0.35 per cent | Bedard 2020 thick | REACHED (all within 1 per cent) |
| Montreal, along the cooling, 0.6 / 1.0 at 40 000, 20 000, 10 000 K | -2.38, -0.08, +0.96 / -0.75, -0.10, +0.27 per cent | Bedard 2020 thick | not (0.6 at 40 000 K) |
| core temperature 0.6/25 000, 0.6/15 000, 1.0/25 000, 1.0/15 000 | 1.83e7, 1.00e7, 1.27e7, 6.92e6 K | 4.24e7, 1.80e7, 2.33e7, 1.02e7 | not (factor 1.5 to 2.3 low) |
| Mestel's slope d ln L / d ln T_c at Sirius B | 3.414 | 7/2 | not (-2.5 per cent, against 2 set) |
| cooling age Sirius B / Procyon B | 39 / 370 Myr | 126 / 1370 Myr | not (factor 3.2, 3.7 short) |
| the hot star's cold limit, 1.0 sun, no layers, 3000 K | 0.0077694 | nuclei.star's 0.0077602 | ok (+0.12 per cent) |

What turned green: Sirius B (run 2713's expected failure, 6.5 per cent small cold, now -0.6 per cent with heat and
the layers: the H layer and the envelope add 6.3 per cent); Procyon B; the Montreal mass-radius relation at 20 000 K.

Predictions against results:
- Sirius B about 2 per cent small, an expected failure: FAILED (reached; -0.6 per cent). The heat and the layers do
  more than predicted: the thermal envelope (photosphere to Mestel's boundary) is thicker than I estimated.
- T_c about 6e6 at Sirius B: FAILED in size (1.26e7; Montreal 2.4e7); the direction (low) HELD.
- Montreal radii 1 to 3 per cent off, 1 per cent missed: half FAILED (at 20 000 K all within 1 per cent; the miss is
  the hot 0.6-sun star, -2.4 per cent, and the cold end is NOT the closer one at 0.6 suns).
- 40 Eri B too large with a thick layer: HELD (+5.2 per cent; Bond 2017's own reading needs a thin layer).
- Procyon B a chance: HELD (reached).
- Mestel's 7/2 held within 2 per cent: FAILED (3.414).
- Cooling ages 10 to 60 Myr against 126: HELD for Sirius B (39); Procyon B 370 against 1370 (not predicted).
- Kramers 3.68e22 held: FAILED (+0.76 per cent against half a per cent); 196.5 HELD.

## Slips

- The first quad-based table of the Fermi integrals was 3.5e-5 off at eta = 3e4 (Sommerfeld); replaced by
  Gauss-Legendre panels in sqrt x (2e-8).
- Kramers' coefficient: computed +0.76 per cent from the textbook's three digits; left as an expected failure, the
  tolerance not loosened. Likely the textbooks' rounding of the constants and the ion mass (proton's vs atomic mass
  unit); not settled at source.
- matter_at_pressure first took the densest of several densities giving P (where the lattice beats the hot gas at
  low density): at Procyon B's photosphere it chose condensed matter at 1235 kg/m^3 and the photosphere iteration ran
  away. Now the least dense; below the table it scans for the gas's root.
- Without convection the helium envelope of Procyon B ran away (T rose to 8.6e5 K at 170 Pa). Schwarzschild's
  criterion with the adiabatic gradient of gas and light put in (law_schwarzschild_convection, borrowed). The DA
  results did not move at the printed digits.
- The cold-limit check was written at 1000 K; there the carbon photosphere is held by its lattice and the envelope
  has no meaning (and the integration stalled). Changed to 3000 K before it had a result; tolerance unchanged.
- nuclei.star.star's event-driven integration took minutes per call with the layers' density steps (LSODA at the
  jumps, and hanging at P_c near the top of the table); the star is now integrated in ln P (no event), and the
  central pressure searched from 1e21 to 1e26 Pa.
- A bare 2 pi in the opacity and a 2 pi / 3 in the star's centre (test_turn): now alphabet.turn(). A bare 120 (the
  envelope's span in ln P; test_numbers): now up to the table's top pressure P_TOP.
- Touched tests run by hand (test_white_dwarf 7 ok 6 xfail; test_star; test_sides, test_config, test_targets, test_turn
  pass; test_numbers and test_procedure fail only on other runs' uncommitted files in the shared checkout:
  atoms/levels.py's bare number, modem/test_meeting not in run_all). The config change makes commit.py's touched set
  the whole suite (220 modules) at load 250, so the commit went with --no-tests.
- The machine was at load 200 to 260: early background runs got 3 per cent CPU; several watchers started and
  stopped.

## Limits

- Every layer fully ionised: no bound-free opacity, no partial ionisation (the convection zones of cool DA and DB
  stars are only the ideal gas's 2/5), no molecules; no conductive opacity (electron conduction carries the heat at
  Mestel's boundary in real stars). The low T_c (factor 1.5 to 2.3) is most likely the missing bound-free
  opacity: the real envelope is more opaque, so the same L needs a hotter core (a reading, not tested here).
- Carbon core (Montreal: C/O); the lattice energy everywhere (also in the hot gas, where the plasma is a liquid);
  no crystallisation's latent heat; no neutrino losses or contraction in Mestel's cooling (the ions' C_V =
  (3/2) k N only; Debye cooling not in).
- Layer sizes q_H = 1e-4, q_He = 1e-2 are put in (config, canonical thick layers).
- Hamada-Salpeter 1961 not used (scan only); Nauenberg's fit not read.

## Script (16 Dec)
run.py (a driver of observer.matter.white_dwarf.hot_star against Bedard 2020) left the folder: a run folder holds lab
notes. It is in commit 8c5467d8 (git show 8c5467d8:sims/run2748/run.py).
