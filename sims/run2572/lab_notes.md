# Run 2572: the measured levels, and E(4+)/E(2+) against the chart's closures

Code: `src/python/physics/nuclei/measured.py` (two new readers), `src/python/physics/nuclei/rotor.py`; tests:
`src/python/physics/tests/nuclei/test_rotor.py`. Exploring, one round; guides are marked as guides.

## The question

Run 2571 (CRY-NEW-385, `modem/angular_momentum.py`) built E8's su(2)s from the roots; any su(2) Casimir gives a rotor
band E_J = J(J+1)/(2I), so E(4+)/E(2+) = 10/3 and E(6+)/E(2+) = 7, and identical spin-1 bosons give the even band
J = 0, 2, 4. The package's nuclei (run 2567, CRY-NEW-382: H-118 in part, H-119 broken) have no excitations, and
`nuclei.measured` read ground states only (run 2571 left an owed test for it). Here:
1. readers for the measured levels: `levels(Z, N)` and `first_level(Z, N, J, parity)`;
2. R42 = E(4+_1)/E(2+_1) over all even-even nuclides with a measured first 2+ and 4+, against the three textbook laws
   (rigid rotor J(J+1): 10/3; harmonic vibrator, phonon count: 2; gamma-soft rotor tau(tau + 3): 5/2) and against the
   package's own structure, the closures of `config.chart_closures` (0, 2, 6, 8, 14, 20, 28, 50, 82, 126, 184, 258)
   as `nuclei.chart` uses them;
3. what an excitation law in the package would need: which quantity sets the moment of inertia I, and whether the
   package has it.

## Searched first

`registry.py find rotational band`, `find 2+ excitation`, `seen.py rotor`, and a grep for R42 in the registry:
- CRY-1943 (run 2181, 9 Dec): the measured table, computed in the run folder, not the package: 673 even-even nuclides
  with a 0+ ground state and a 2+, 619 with a 4+; median R42 by the textbook magic numbers 2, 8, 20, 28, 50, 82, 126:
  doubly magic 1.26 (8), one magic 1.64 (115), neither and one two away 2.23 (182), both four or more away 2.66 (368);
  along a chain the magic member has the lower R42 in 174 of 187. Tentative J-pi taken for the first 2+ where lowest.
- H-119 (established, broken): first 2+ energies, B(E2) and R42 at and away from closures.
- CRY-NEW-382 (run 2567): no nuclear excitation with angular momentum, no quadrupole operator in the package.
- CRY-NEW-385 (run 2571): the rotor law and the even band from two spin-1 bosons, in the package.
- The other hits (CRY-409, BOT-164, the walk's bands) are not about nuclear levels.

New relative to CRY-1943: the readers are in the package (CRY-1943's parsing stayed in its run); the closures are the
package's own (with 6 and 14, the tetrahedra 8 and 20, and no 126 split), not the textbook's; the measure is a rank
correlation against the chart's own open-layer filling, stated below, besides the binned medians; the excitation law's
needs are read off the package's pile and raster.

## How the readers treat the file (`registry/data/iaea_levels.csv`)

- Energies in keV in the file, returned in MeV. Levels with an `energy_shift` (energies above an unknown level, "+X")
  are left out: their energy is not an excitation energy.
- J-pi: "2+" is firm; "(2+)" and "(2)+" are tentative (firm = False) and keep J = 2, parity +; a list of candidates
  ("2+ 3+", "(1 2)+", "3/2- (9/2-)", "2-&4-") has J = None and keeps the parity only when every candidate has the same;
  "+" alone has J = None; "1" alone has parity None; "GE 9/2", "(3/2 TO 7/2)" and blanks have J = None.
- `first_level(Z, N, J, parity, firm=False)`: the lowest level whose J-pi is that single candidate; tentative
  assignments count unless `firm=True` (as CRY-1943 counted them).

## Predictions (written before computing)

- The readers: Er-166 (Z 68, N 98) has 2+_1 at 80.58 keV, 4+_1 at 264.99 keV (seen in the file while writing the parser),
  so R42 = 3.289; Pb-208 R42 below 2; Sn isotopes (Z = 50) near 2 or below.
- Counts: about 620 even-even nuclides with first 2+ and 4+ (CRY-1943: 619); with firm assignments only, about 450.
- Distribution: two humps, one near 2.2 to 2.5 and one sharp just below 10/3 (A 150 to 190, A above 225); the rotor
  value 10/3 is an upper edge: almost nothing above 3.34, except a few light nuclei (A below 40) and odd tentative rows.
  Share below 2 (below the vibrator): about 15 per cent; share within 0.1 of 10/3: about 20 per cent.
- Closures, the binned medians: with a kind at a package closure (Z or N in chart_closures) the median R42 is below 2
  (about 1.7; the extra closures 6 and 14 add light nuclei that are not textbook magic and may pull it up); with both
  kinds open and both layers at least a quarter filled the median is near 3.
- The rank measure: Spearman's rho between R42 and D = d(Z) + d(N), d the distance to the nearest package closure, about
  +0.6; between R42 and X = x(Z) x(N), x = 4 f (s - f)/s^2 the chart's own impurity of the open layer (s seats, f
  filled, `nuclei.chart._seats`), about +0.5 (X is zero for any closure, near one at double mid-shell; light nuclei with
  small layers are mid-shell after few nucleons and are not rotors, which weakens it).
- Of the nuclides with R42 >= 3.2 (near the rotor) none has a kind at a package closure.
- Moment of inertia: the package has no deformation, no quadrupole and no collective coordinate; it has the pile of
  helium-4 units on the raster with twelve neighbours, two nucleons a pixel, and a length, the raster's unit
  u = 3 sqrt5 hbar/(m c) (`modem.tick_laws.walk_scale`). A rigid moment of inertia of the pile is I = m sum r^2 over
  nucleons at the A/2 pixels nearest a centre; as a guide, E(2+) rigid = 3 hbar^2 / I. Predicted: the pile is denser
  than nuclear matter (two nucleons a cell of 2 u^3), so I is below the textbook rigid sphere and E(2+) rigid above it;
  for the deformed rare earths (R42 >= 3.2) the measured E(2+) is about twice the textbook rigid value, so measured over
  pile-rigid near 1 to 1.5. A guide, not a law: a sphere has no collective rotation in quantum mechanics.

## Results


Computed, one round (the numbers come from `nuclei.rotor` on the IAEA files; the tests hold them).

The readers (tests `test_levels_reads_energy_spin_parity_and_order`, `test_ambiguous_spin_parity_is_parsed_as_stated`,
`test_shifted_levels_are_left_out_and_tentative_ones_are_optional`): 3339 nuclides with levels. Of the 194,983 rows,
44,887 have no J-pi; of the parsed texts 41,922 + 2,965 rows are firm single J (with and without parity), 64,066
tentative single J with parity, 16,229 a parity only. Er-166: 2+_1 80.58 keV, 4+_1 264.99 keV, R42 = 3.289 (as
predicted). Run 2571's owed test is now a test that the reader is there and gives Er-166 within 1/10 of 10/3.

The laws: R42 = J(J+1) at 4 over 2 = 10/3 (rotor, from `modem.angular_momentum.rotor_ratio`); phonons 2/1 = 2
(vibrator); tau(tau + 3) at tau = 2 over tau = 1 = 10/4 = 5/2 (gamma-soft).

R42 over the even-even nuclides with a 0+ ground state, a 2+ and a 4+ (tentative J-pi counted, as CRY-1943):

| | all | firm only |
|---|---|---|
| nuclides | 619 | 441 |
| quartiles | 2.014, 2.347, 2.837 | 2.001, 2.363, 2.864 |
| below 2 (vibrator) | 150 (24 %) | 110 (25 %) |
| nearest vibrator / gamma-soft / rotor | 244 / 228 / 147 | 173 / 160 / 108 |
| within 0.1 of 10/3 | 84 (14 %) | |
| above 10/3 + 0.01 | 8 | 3 |

The histogram has two humps: 56 and 63 nuclides a tenth at 2.2 and 2.3, a trough of 15 and 16 at 2.7 and 2.8, then
51 and 41 at 3.2 and 3.3, and the edge: one nuclide between 3.4 and 3.5. Above the rotor: Be-8 3.746 (firm), Be-10
3.492, Be-12 6.259, Ca-50 4.398 (the last three with a tentative 4+), and four actinides within two per cent:
U-240 3.347, Pu-244 3.391 (firm), Pu-246 3.343, Rf-256 3.364. The nuclides nearest the rotor by A: 160 to 180 (44),
220 to 260 (40), 140 to 160 (18), and ten light ones (A <= 40: Be-8, Be-10, Be-12, C-12, Mg-24, Ne-32, Mg-34, Mg-36,
Mg-38, Si-32).

Against the chart's closures (config.chart_closures = 0, 2, 6, 8, 14, 20, 28, 50, 82, 126, 184, 258):

| measure | all (619) | firm (441) |
|---|---|---|
| median R42, Z or N at a closure | 1.678 (114) | 1.687 (76) |
| median R42, x(Z) x(N) >= 1/2 | 2.924 (251) | 2.929 (180) |
| Spearman rho, R42 against d(Z) + d(N) | +0.646 | +0.697 |
| Spearman rho, R42 against x(Z) x(N) | +0.727 | +0.750 |
| nearest the rotor and at a closure | 6 of 147 | 3 of 108 |

Median R42 by D = d(Z) + d(N): D 0 to 3: 1.88 (51); 4 to 7: 2.12; 8 to 11: 2.14; 12 to 15: 2.28; 16 to 19: 2.40;
20 to 23: 2.82; 24 and more: 3.29 (101). By X = x(Z) x(N) in fifths: 1.85, 2.33, 2.53, 2.80, 3.28.

Along the chains (Z fixed or N fixed), the member at a closure against its neighbours two away, how often the
closure's R42 is the lower: 8: 11 of 13; 20: 16 of 23; 28: 36 of 37; 50: 49 of 51; 82: 52 of 53; 126: 10 of 10;
together 174 of 187, the count of CRY-1943 for the textbook magic numbers. At the chart's 6: 4 of 9; at 14: 11 of
21; together 15 of 30, chance. Median R42 with a kind at 6: 2.35 (5), at 14: 2.34 (12), against 1.39 at 82 and 1.19
at 126. C-12 (Z = N = 6, doubly closed in the chart) has R42 = 2.996, nearest the rotor; Si-28 (14, 14) 2.596. Of the
six near-rotor nuclides at a closure four sit at 6 or 14 (Be-10, Be-12, C-12, Si-32), one at 28 (Si-42, 2.93, the
N = 28 collapse) and one at 20 (Ca-50, tentative 4+).

The moment of inertia of the pile (a guide). pile_moment(A) = sum over nucleons of r_perp^2 (two a pixel, the A/2
pixels nearest a pixel at the centre, averaged over three axes), u = 3 sqrt5 hbar/(m c) = 1.41 fm; E(2+)_rigid =
3 hbar^2 / (m u^2 pile_moment(A)): 0.0816 MeV at A = 166 (Er-166 measured 0.0806), 0.044 MeV at A = 238.
Measured / pile-rigid: nuclides nearest the rotor (147): median 1.10, quartiles 0.94, 1.34; with R42 > 3.2 (96):
median 1.03, quartiles 0.89, 1.16; by A: up to 60 (13) median 0.64 and spread 0.23 to 1.74; 60 to 150 (21) 1.07;
150 to 200 (73) 1.17; above 200 (40) 1.10, quartiles 1.02, 1.17. Er-166 0.99, U-238 1.01, Yb-174 1.02, Gd-156 0.98.

Against the predictions:
- readers, Er-166, Pb-208 and Sn: held. Counts 619 and 441: held.
- two humps: held. Share below 2: 24 per cent, not 15: missed. Within 0.1 of 10/3: 14 per cent, not 20: missed.
- nothing heavy above 3.34: missed by four actinides, up to 1.7 per cent above 10/3 (Pu-244 firm); kept as
  `test_owed_the_rotor_is_passed_by_a_few_actinides`.
- median at a closure about 1.7: held (1.68). Mid-shell near 3: held (2.92).
- rho against D about +0.6: held (+0.65). Against X about +0.5: higher than predicted (+0.73): the chart's own
  impurity of the open layers orders R42 better than the plain distance.
- no near-rotor nuclide at a closure: missed, six of 147, four of them at the chart's 6 and 14.
- measured / pile-rigid between 1 and 1.5: held, and for the well-deformed (R42 > 3.2) closer to 1 than predicted.

## What an excitation law in the package would need

The law: E_J = J(J+1) hbar^2/(2 I) on the even band J = 0, 2, 4, ... (the Casimir of an su(2),
`modem.angular_momentum`; two identical spin-1 bosons give that band), and R42 = 10/3. Its one number is I.
- The package has: the pile (A/2 pixels of the raster with twelve neighbours, the chart's spread S(k)), a length
  (u = 3 sqrt5 hbar/(m c), `modem.tick_laws.walk_scale`), the nucleon's mass (CODATA), so a rigid I, computed here;
  and the chart's impurity of the open layers x(Z) x(N), which orders R42 with rho = +0.73.
- It does not have: a deformation. The pile is the most compact set of pixels at every A, so it is a sphere and has
  no collective rotation in quantum mechanics; R42 between 2 and 10/3 needs a shape that is round at the closures and
  grows out of round with x(Z) x(N). Needed: `rotor.deformation(Z, N)` from the open layers (held as
  `test_owed_no_deformation_in_the_package`); with it the quadrupole moment and B(E2) (H-119's other half), and the
  softness that separates vibrator (2), gamma-soft (5/2) and rotor (10/3).
- And the moment of inertia's size: the measured rotors sit at the pile's rigid value to within a few per cent (A
  above 150), while textbook nuclei rotate with about half the rigid moment of a sphere at nuclear density; the pile is
  about twice as dense as that (two nucleons a cell of 2 u^3, 1/u^3 = 0.36 nucleons a cubic fm, against the textbook
  0.16). The two factors nearly cancel; whether the pile's density is the reason, or the cancellation is in the
  numbers only, is open: a lead, kept with its test.
- The chart's closures 6 and 14 show no sign in R42 (15 of 30 along the chains, C-12 near the rotor); the closures
  8, 20, 28, 50, 82, 126 do (174 of 187). An excitation law built on the chart's layers would inherit the 6 and 14:
  held as `test_closure_chains_the_textbook_closures_hold_and_6_and_14_do_not`.

## Slips

- A first draft of the parser split "(2)+" into a J with no parity and a parity with no J, and so lost every "(2)+";
  fixed before any count (the group-parity form is read first). "1/2(+)" (a tentative parity) also needed its own
  rule.
- A first draft of a test asserted a meaningless bound on a shifted nuclide's levels; replaced by a count against the
  file's unshifted rows.

## Limits

- First 2+ and 4+ are the lowest of that J-pi, tentative assignments included unless firm=True; the evaluators'
  jp_order is read but not used to pick them. A 4+ below the 2+ would give R42 < 1: none occurs (min 1.058).
- Levels above an unknown level ("+X") are left out entirely.
- The pile's moment uses a pixel at the centre and ties in distance broken by coordinates; the chart's own S(k) tries
  four centres. The average over three axes stands in for a sphere's I.
- The vibrator and gamma-soft laws are comparators, not used to compute anything; they are not registered in config as
  borrowed laws.

## Tests

`python -m physics.tests.nuclei.test_rotor`: 12 tests, all pass (red first: the module and the readers absent).
`modem.test_angular_momentum` (the owed reader test turned into a holding one), `test_sides`, `test_numbers`,
`test_config`: pass.
