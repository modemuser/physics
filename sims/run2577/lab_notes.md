# Run 2577: a deformation from the package's own pieces, and E(2+) for every even-even nuclide

Code: `src/python/physics/nuclei/deformation.py`; tests: `src/python/physics/tests/nuclei/test_deformation.py`.
Exploring, one round; a candidate with a constant taken from the data is a guide and says so.

## The question

Run 2572 (CRY-NEW-386, `nuclei/rotor.py`): R42 = E(4+)/E(2+) over 619 even-even nuclides has a vibrator hump and a
rotor hump; it is near 2 at the chart's closures and rises with the chart's open-layer impurity X = x(Z) x(N),
x = 4 f (s - f)/s^2 (Spearman +0.73); the pile's rigid moment, E_rig(A) = 3 hbar^2 / I_pile(A), gives the heavy rotors'
E(2+) within a median 1.03. The package's nucleus is a sphere, so H-119 (first 2+ energies) is broken
(`test_owed_no_deformation_in_the_package`). Here: build a deformation from the package's pieces and turn it into
E(2+) and R42 for every even-even nuclide; compare with the measured levels by region.

## Searched first

`registry.py find deformation`, `find quadrupole moment`, `find moment of inertia`, `find B(E2)`; `seen.py deformation`,
`seen.py beta2`:
- CRY-1943 (run 2181): the measured table; 410 even-even nuclides with B(E2; 2+_1 -> 0+_1) in Weisskopf units, read
  in the run folder (`registry/data/iaea_gammas.csv`, column b_e2), not in the package.
- CRY-2024 (run 2211): the closest pile of helium-4 units has a shape, often forced, but it does not track the
  nucleus: r = -0.10 against the B(E2) beta over A = 20 to 240 (spherical where nuclei are deformed, deformed where
  they are spherical). The most touching pairs does not select the shape.
- CRY-2025 (run 2211): the shell's own U(3) gives the shell model's leading SU(3) irreps; beta about half the B(E2) beta;
  borrowed selector (largest C2).
- CRY-2032, CRY-2033, CRY-2052, CRY-2053 (runs 2209 to 2217): the shell-correction minimum of the walk's shells with
  a textbook liquid drop: rare earths beta2 about 0.28, actinides 0.23; about twenty put-ins; outside the package.
- CRY-NEW-386 (run 2572): the starting point above.
Nothing in the package computes a deformation, a quadrupole moment or an excitation energy (grep: no beta2, no
quadrupole outside config and thermo).

New relative to these: CRY-2024 asked which pile has the most touching pairs (a shape from binding); here the shape is
set by the chart's open layers (how far each kind has filled its layer), not by the pairs; and the shape is turned into
an excitation energy for all 619 nuclides, which none of the earlier records did.

## The candidates (fixed before computing)

The pieces: X(Z, N) = x(Z) x(N) and the open layers' seats (`nuclei.chart._seats`, `rotor.layer_impurity`); the pile
(A/2 pixels of the raster with twelve neighbours, `rotor._pixels_by_distance`), its rigid moment
I_pile(A) and E_rig(A) = 3 hbar^2/I_pile (`rotor.pile_moment`, `rotor.rigid_two_plus`, u = 3 sqrt5 hbar/(m c));
the rotor law R42 = 10/3 and the vibrator's 2 (`rotor.law_ratio`).

(a) The re-packed pile. The core: the (Z_c + N_c)/2 pixels nearest a centre, Z_c and N_c the closures below Z and N.
    The open shell of pixels: the next (s_Z + s_N)/2. The valence pixels (A/2 minus the core) are placed in that shell
    nearest an axis (poles first): a prolate pile when the shell is partly filled, the compact pile when it is full.
    Its mass quadrupole Q0 = sum over nucleons of (2 z^2 - x^2 - y^2), less the compact pile's own (so the tie-breaks
    of the raster's equal distances drop out), and beta = sqrt(5 pi)/5 Q0/(A <r^2>) (a uniform ellipsoid, R0^2 =
    5/3 <r^2>). E(2+) from its rigid moment about an axis perpendicular to the symmetry axis.
(b) beta proportional to X: beta_b = X beta_1, beta_1 the re-packed pile's beta with the open shell half filled (the
    constant from the raster, not from the data). The moment between the irrotational and the rigid:
    I = I_irr + X (I_rig - I_irr), I_irr = (45/(16 pi)) beta^2 I_rig (the textbook's irrotational flow of a uniform drop,
    a borrowed law), I_rig = I_pile: the open layers' impure share rotates rigidly, the rest as a fluid.
(c) The vibrator-rotor interpolation by X alone: R42 = 2 + (10/3 - 2) X; E(2+) = E_rig(A)/X (the impure share of the
    pile carries the rotation), up to the vibrator's ceiling (below).

The closures: (b) and (c) give an infinite E(2+) where X = 0 (a kind at a closure). Any candidate needs a vibrator's
ceiling there, an energy the package does not hold. As a GUIDE (a constant from the data, said so): the ceiling is
taken as E_rig(A) times the median of measured E(2+)/E_rig over the nuclides with X = 0; reported separately from the
structural parts, and the comparison is also given over the nuclides with X > 0 only.

## Predictions (written before computing)

- (a) rigid: E(2+) within 30 per cent of E_rig everywhere (the deformation changes I_perp only at order beta); so it
  holds for the rotors (median measured/predicted near 1.0 for A > 150, as run 2572) and misses the closures by a
  factor 10 to 70 (Pb-208: measured 4.1 MeV against E_rig about 0.05 MeV); overall rms of ln(E_pred/E_meas) about
  1.5, share within a factor 2 about 30 per cent. beta_a at half fill about 0.3 to 0.5; against the B(E2) beta
  (a guide, read outside the package) a correlation below 0.3, like CRY-2024, because (a) deforms at a single
  closure (Sn, Pb isotopes) where nuclei are round.
- (b): at mid-shell beta about 0.3, I between 0.1 and 1 of I_rig; rotors within a factor 1.5 in about 60 per cent;
  between, the X dependence makes E(2+) fall by the right trend; rms about 0.8 over X > 0.
- (c): R42 rms against the measured about 0.35 (the spread inside each X bin is about that); E(2+) over X > 0: the
  trend right, factor 2 in about half; it misses where one kind is two from a closure (X small, E(2+) predicted far
  too high: X = 0.06 gives 16 E_rig, measured about 5 to 10 E_rig).
- None of the three reaches the light nuclei (A < 40) within a factor 2 in most cases; C-12 and the chart's 6 and 14
  stay odd (run 2572).
- B(E2) and quadrupole moments: registry/data/iaea_gammas.csv has b_e2 (W.u.) and iaea_levels.csv an
  electric_quadrupole column, but nuclei.measured has no reader for either: the comparison in the package is owed.

## What was done to the plan before the numbers (said plainly)

- The closures: the vibrator's ceiling by the data's median (a guide) was dropped before any score was computed, for a
  structural rule: x~(n) = x(n) in an open layer, and at a closure c, x~(c) = x(c + 2), the impurity of the next layer
  with one pair lifted into it (8 (s - 2)/s^2 for a layer of s seats). Before fixing it, four nuclides were estimated
  by hand with it and with the pair-hole variant (both layers opened: x(c - 2) + x(c + 2)): Pb-208 2.4 MeV against
  0.45 MeV for the variant (measured 4.09), Sn-116, O-16, Ca-40. So the choice of the one-pair rule saw four measured
  values: it is not blind. It carries no number.
- (b) uses X~ (with the closure rule) in place of X, so that it has a value at the closures, and the irrotational
  moment is written exactly for a uniform ellipsoid, I_irr/I_rig = ((a^2 - b^2)/(a^2 + b^2))^2 = delta^2 (for small
  deformation (45/(16 pi)) beta^2, the form in the plan).
- An exploration of the measured E(2+)/E_rig against X (before the module): median (E_meas/E_rig) X over the bins
  X in (0, 0.1], (0.1, 0.25], (0.25, 0.5], (0.5, 0.75], (0.75, 1]: 0.54, 0.93, 1.21, 1.16, 0.97. This is the guide
  that E_rig/X is the law's shape where X > 0; the law itself was written before (candidate c).

## Results

Computed (`nuclei.deformation`, 675 even-even nuclides with a 0+ ground state and a measured 2+, tentative J-pi
counted; 619 of them with a 4+). E_rig(A) = 3 hbar^2/I_pile(A), I_pile = m u^2 sum r_perp^2 over the pile, u = 3 sqrt5
hbar/(m c).

The four candidates, ln(E_pred/E_meas): rms, median; shares within a factor 1.5 and 2; R42 rms:

| candidate | n (infinite) | rms | median | 1.5 | 2 | R42 rms |
|---|---|---|---|---|---|---|
| a, rigid: 3 hbar^2/I_perp of the re-packed pile | 675 (0) | 1.394 | -0.998 | 0.231 | 0.367 | 1.095 (10/3) |
| a, irrotational: 3 hbar^2/(delta^2 I_perp) | 675 (59) | 2.992 | +2.837 | 0.027 | 0.056 | 1.095 (10/3) |
| b: I = I_rig (delta_b^2 + X~ (1 - delta_b^2)), delta_b = X~ delta_1 | 675 (11) | 0.527 | -0.055 | 0.569 | 0.818 | 1.095 (10/3) |
| c: E_rig(A)/X~, R42 = 2 + (4/3) X | 675 (11) | 0.526 | -0.047 | 0.569 | 0.819 | 0.454 |
| c, X > 0 only | 532 (0) | 0.466 | -0.046 | 0.630 | 0.880 | 0.382 |

Candidate c by region (n; rms; median; within 1.5; within 2; R42 rms):

| region | n | rms | median | 1.5 | 2 | R42 rms |
|---|---|---|---|---|---|---|
| light, A < 40 | 63 (11 infinite) | 0.838 | +0.363 | 0.365 | 0.508 | 0.869 |
| closures, a kind at a chart closure, A >= 40 | 100 | 0.652 | -0.152 | 0.350 | 0.650 | 0.561 |
| rare earths, A 150 to 189, X > 0 | 125 | 0.378 | -0.097 | 0.664 | 0.968 | 0.250 |
| actinides, A >= 222, X > 0 | 57 | 0.451 | +0.353 | 0.596 | 0.842 | 0.450 |
| between | 330 | 0.478 | -0.104 | 0.633 | 0.870 | 0.403 |

The same for candidate a, rigid: light 0.782, +0.144, 0.317, 0.698; closures 2.207, -2.188, 0.020, 0.080; rare
earths 1.106, -0.588, 0.408, 0.544; actinides 0.407, -0.177, 0.842, 0.895; between 1.375, -1.191, 0.106, 0.233.
Candidate a, irrotational: median +3.61 (rare earths), +3.59 (actinides): a factor 37 too stiff.
Candidate b equals c to within 3.5 per cent at every nuclide (delta_b^2 is at most a few hundredths of X~).

Candidate c, Spearman's rho of E_pred against E_meas: +0.906 (664 finite); of R42_pred against R42_meas: +0.727
(the same as run 2572's X, since R42_pred is linear in X). By X bins, median ln(E_pred/E_meas): X = 0 (with the
lifted pair) -0.07 (132); (0, 0.1] +0.61 (26); (0.1, 0.25] +0.07 (105); (0.25, 0.5] -0.19 (129); (0.5, 0.75] -0.15
(148); (0.75, 1] +0.04 (124). Single nuclides: Er-166 0.0896 against 0.0806 MeV, U-238 0.0699 against 0.0449,
Gd-156 0.131 against 0.089, Sn-120 0.638 against 1.171, O-16 5.06 against 6.92, Ca-40 1.55 against 3.90, Pb-208 2.40
against 4.09, Sn-132 2.94 against 4.04, Ni-56 4.53 against 2.70, Si-28 2.14 against 1.78.

The worst of c: He-6 and Be-6 (X~ = 1 at A = 6, E_rig 23 MeV against 1.7 to 1.8), Be-8 13.4 against 3.03 MeV,
Mg-40 3.0 against 0.50, Zn-82, Te-136, Sn-134 (one kind two from a closure, X = 0.04 to 0.08: 3.9 to 5.5 times too
high), Zr-96 and Zr-98 (4.6 and 5.2 times too low: the textbook subshell at 40 is not a chart closure). Infinite: the
eleven nuclides with a kind at 6 (He-8, Be-10, C-10 to C-20, O-14, Ne-16, Mg-18): the chart's layer 6 to 8 has two
seats, so one lifted pair closes it again and x~(6) = 0.

The re-packed pile's deformation (candidate a): delta and beta at mid-shell: Er-166 0.151, 0.168; Gd-156 0.162, 0.181;
U-238 0.141, 0.157; Sn-120 (Z at a closure) 0.364, 0.438; zero at the double closures (no valence pixel); Mg-24 zero
(four valence pixels in a shell of six: the axis-first choice is the compact pile's own). With the shell half filled
(delta_1): 0.13 (Er, Gd), 0.165 (U, Pb), 0.25 (Sn), 0.11 (O), 0.235 (Ca), 0 (C).

B(E2) and quadrupole moments, a GUIDE computed outside the package (nuclei.measured has no reader for them; the
conversion is textbook and typed in a scratch script: B(E2) up = 5 B(E2) down, 1 W.u. = 0.0594 A^(4/3) e^2 fm^4,
beta = 4 pi/(3 Z R0^2) sqrt(B up/e^2), R0 = 1.2 A^(1/3) fm). 410 even-even nuclides with B(E2; 2+_1 -> 0+_1):
- beta of the re-packed pile (a) against the B(E2) beta: Pearson +0.08, Spearman +0.10, median ratio 0.69; it deforms
  the tin isotopes (0.18 to 0.44 against 0.10 to 0.12 measured) and leaves the light nuclei round (0 against a median
  0.35). As CRY-2024: no tracking.
- beta_b = X~ beta_1: Pearson +0.35, Spearman +0.54, median ratio 0.38 (too small by a factor 2.6).
- X itself against the B(E2) beta: Spearman +0.65.
- Candidate c's E(2+) against B(E2) in W.u.: Spearman -0.904 (the measured anticorrelation of energy and strength
  carried by X~ alone).
- Q(2+_1) in the levels file: 129 even-even nuclides, 101 negative (prolate in the rotor's sign); of the 121 with a
  prolate re-packed pile, 97 negative.

Against the predictions:
- (a) rigid: rms about 1.5 and 30 per cent within 2: held (1.39, 37 per cent); rotors near 1: held for the actinides
  (84 per cent within 1.5), missed for the rare earths (median 0.56, 41 per cent within 1.5: the region holds transitional nuclides with X below 1,
  whose E(2+) is above E_rig, and the re-packed pile's I_perp is about 9 per cent above I_pile at Er-166); closures too low by 10 to 70: held (median factor 9, Pb-208 73).
- beta_a 0.3 to 0.5 at half fill: missed (0.13 to 0.25); correlation with the B(E2) beta below 0.3: held (+0.10).
- (b): I between 0.1 and 1 of I_rig, about 60 per cent of the rotors within 1.5: held (67 per cent of the rare
  earths); rms about 0.8 over X > 0: better (0.47). That b adds nothing to c was not predicted.
- (c): R42 rms about 0.35: missed (0.454 over all, 0.382 over X > 0); E(2+) factor 2 in about half: better than
  predicted (82 per cent, 88 over X > 0); too high where one kind is two from a closure: held (median factor 1.8;
  predicted about 2 to 3).
- Light nuclei mostly beyond a factor 2: held for c (51 per cent within 2), missed for a rigid (70 per cent within 2).
- (a) irrotational: not predicted in number; a factor 17 too stiff over all.

## What it rests on

Candidate c, the one that works: the chart's closures (config `chart_closures`, a put-in already in the ledger), the
open-layer impurity x = 4 f (s - f)/s^2 (the chart's own, nuclei.chart.layers), the pile and its rigid moment (the
raster with twelve neighbours, two nucleons a pixel, u = 3 sqrt5 hbar/(m c) from the day, the nucleon's mass from
CODATA), the rotor law J(J + 1) (modem.angular_momentum) and the vibrator's phonon count 2 (comparator turned into an
end of the interpolation). Two choices made here, each a rule with no number: (1) the rotating share of the pile is
X~ = x~(Z) x~(N); (2) at a closure the kind's impurity is that of one pair lifted into the next layer. R42 linear in X
between 2 and 10/3 is a third choice, with no number. No constant from the data. No new put-in for config.
Borrowed, used by a_irrotational and b only: the irrotational moment of a uniform ellipsoid (I_irr/I_rig =
((a^2 - b^2)/(a^2 + b^2))^2), and for the reported beta the uniform ellipsoid's Q0 = 3/sqrt(5 pi) A R0^2 beta with
R0^2 = 5/3 <r^2>: not in config's ledger of borrowed laws (config not edited by this run).

## Slips

- A first test listed Mg-24 among the prolate piles; its re-packed pile has no quadrupole beyond the compact one. The
  test was changed to state the miss (`test_owed_the_light_piles_are_too_coarse_to_deform`).
- A median taken as the upper middle of an even list in a test; replaced by statistics.median.

## Limits

- The re-packed pile's core is the compact pile's first (Z_c + N_c)/2 pixels, which cut the raster's shells of equal
  distance by the coordinate tie-break; the compact pile's own quadrupole is subtracted, the rest of that cut is not.
- Proton and neutron valence pixels are not told apart in (a): its open shell fills by (f_Z + f_N)/(s_Z + s_N), so it
  deforms where one kind is closed (the tin isotopes).
- One axis (z) and axial shapes only; no triaxiality, no gamma softness: R42 = 5/2 is not a candidate's outcome.
- E_meas is the lowest 2+ with tentative J-pi counted (as run 2572); 2+ states that are not the collective one (light
  nuclei, some closures) are compared as they are.
- The B(E2) and Q comparison is outside the package, a guide; the reader is owed in nuclei.measured.

## Tests

`python -m physics.tests.nuclei.test_deformation`: 12 tests, all pass (red first: the module absent; then the band
tests written after the numbers were seen). Owed tests state the misses: the closures 6 to 8 layer, one kind two from a
closure, the actinides, the doubly closed, Zr-96/98, R42 below 2 at the closures, Mg-24's pile, the B(E2)/Q reader.
`test_numbers` (no new bare number), `test_config`: pass. `test_sides` fails on another module's imports
(particles.hand_pairing, outside this run); nothing of nuclei.deformation in its failure. `test_rotor`: 12 pass;
its `test_owed_no_deformation_in_the_package` asserts `not hasattr(rotor, "deformation")` and still passes: it should
now point at `nuclei.deformation` (not edited here).
