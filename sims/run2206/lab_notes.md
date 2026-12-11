# run2206: a Strutinsky shell correction from the walk's control B, added to the nuclear chart's binding formula

Short answer from this run: **not with this term.**
The walk's spherical shell correction, scaled by one fitted number and added to the formula of `src/python/physics/nucleus.py`
(CRY-1869), does not improve the binding (mean miss 1.687 -> 1.699 MeV, rms 2.213 -> 2.204). The fitted scale comes out
close to zero. The half-lives barely move (rho 0.859 -> 0.863). The same term does help the textbook five-term formula
(2.506 -> 2.148 MeV), so the shell correction carries some real signal. The chart's formula already holds most of what a
spherical shell term can add, and what is left at 50 and 82 is not this term's shape. Everything here is a GUIDE.

## Searched first

- `registry.py find shell correction Strutinsky` and `find shell gap magic Woods-Saxon`, `find nuclear binding half-life`;
  `seen.py Strutinsky shell`, `seen.py magic shell`. No Strutinsky record exists on either map.
- Read: CRY-1869 (the formula, a fit; ~15 adjusted things), CRY-1912 (the chart and half-lives), CRY-1993, CRY-2012 to
  CRY-2014 (control B in the share well; closures 2, 8, 20, 28, 50, 82 at g_v/g_s = 0.8), and
  `holodeck/scenes/nuclear-chart/notes.md`.
- Important before predicting: the formula already carries closure terms. These are `layers()` with closures 2, 6, 8, 14,
  20, 28, 50, 82, 126, 184, and `inner()` up to 28. A Strutinsky term partly double-counts them.

## Tested

1. **Solver.** `solver.py` is a cheap partial-wave solver for control B: run 2185's four-component step with m = pi/4,
   the no-pair projection on the positive band, and a Gauss-Legendre momentum grid (Nystrom) with 0 < k < 0.8 (run 2200's
   cut). The free spinor in partial wave kappa is (a j_l, b j_lbar), with a^2 = (1 + <X>)/2 and b^2 = (1 - <X>)/2. Both
   <X>(k) and w(k) are direction averages of the step's own band, computed from model_B. Found on the way:
   <X> = 1 - k^2 + ..., whereas Dirac's M/E gives 1 - k^2/2, so the step's lower component is sqrt2 times Dirac's. The
   lower component's phase is constant (cos m = sin m), so it cancels in the matrix elements.
   **Check:** at R = 24, a = 2.4, D = 0.10, r_v = 0.8, the levels from 1s to 1h11/2 equal run 2200's 3D box levels
   (`res_N50_L96_q0.8_ws_24_2.4_D0.1_rv0.8.json`) to about 1e-5. Examples: 1s -0.08408 against -0.08408; 1p1/2 -0.06803
   against -0.06803; 1g9/2 -0.01993 against -0.01991 to -0.01997, where the box's cubic splitting is 6e-5. The levels are
   the same at nk = 48, 72 and 100.
2. **Spectra.** For every (Z, N) with 2 <= Z <= 120 and 2 <= N <= 180: well R = r0 A^(1/3) with r0 = 24/100^(1/3);
   a = 2.4; D = 0.10 (1 -+ 0.647 I) for neutrons and protons, I = (N - Z)/A; r_v = 0.8. Protons get the Coulomb field of a
   uniform sphere, Z alpha_fs / r. Because hbar = c = 1 in the walk's units (kinetic mass tan m = 1, speed 1), no extra
   number enters. Partial waves run to l = 15, with 56 k points and 320 r points.
3. **Strutinsky.** The smoothing is a Gaussian times the order-6 curvature polynomial L_3^(1/2)(u^2), with width
   gamma = 1.1 hw(A) and hw(A) = 0.018 (100/A)^(1/3) read off run 2200's shell centroids. The continuum is handled in
   Kruppa's way: subtract the smoothed spectrum of the reference (free for neutrons, Coulomb alone for protons) on the same
   grid. lambda~ is the first upward crossing of the subtracted count. dE = sum of the lowest levels (2j + 1 each) minus
   the smooth sum, per kind.
4. **Binding.** B_new = the no-loss rule of nucleus.py applied to payout_less_cost - c dE, with ONE fitted c (least
   squares on all 2540; PAIR and UNIT kept). Also the tie c = 938.92 MeV (the walk's kinetic mass taken as the nucleon's;
   no fitted number).
5. **Half-lives.** `make_nuclear_chart.lifetimes()` and `half_life_numbers()`, imported unchanged, with the three clock
   numbers refitted the same way.
6. **Control (not asked).** The textbook five terms plus c dE, six numbers fitted, against the five alone.
7. **Candidate chart.** The chart's own `build()` with its module globals swapped: CALC, DIFF, LIFE and MODE from the
   fitted c. Output: `nuclear_chart_candidate.svg`. Nothing in paper/ was written.

## Predicted (predictions.md, written before any binding or half-life was computed) against found

| | predicted | found | |
|---|---|---|---|
| P0 solver | within 3e-4 of run 2200 | about 1e-5 | held |
| P1 unit | tied shells about 2x too strong; fitted c 300 to 600 MeV | tied Pb-208 dE = -18.8 MeV (FRDM's microscopic energy of Pb-208 is about -12 to -13 MeV, from memory); fitted c = **13.7** MeV per walk unit | failed: c is near zero, not 300 to 600 |
| P2 mean / rms | 1.45 to 1.60 / 1.9 to 2.1 | **1.699 / 2.204** | failed: no gain |
| P2 N or Z = 50 | +2.70 -> about +1.5 | +2.61 | failed |
| P2 N or Z = 82 | +1.92 -> about +1.0 | +1.84 | failed |
| P2 A > 208 | -1.90 -> about -1.0 | -1.74 | failed (small move in the right direction) |
| P2 150 to 208 worse | 0.94 -> 1.2 or worse | 1.04 | direction held, smaller |
| P3 textbook + dE | 2.506 -> 1.7 to 2.0 | 2.148 (rms 3.54 -> 3.05); c = 167 MeV per walk unit | held in direction, weaker than predicted |
| P4 half-lives | rho 0.85 to 0.87; beta +-10; stable +-10 | 0.863; 1842 (+4); 160 (+2) | held (no real change) |
| P5 plateau | Pb-208 and Sn-132 within 1.5 MeV (tied) for gamma 1.0 to 1.3 hw | Pb-208 -20.0 to -16.4 (3.6 MeV); Sn-132 -18.9 to -16.7 (2.2) | failed: a poor plateau |

## Results (numbers in out.txt)

**Binding, measured less calculated, MeV (mean |miss| and mean signed)**

| region | n | before | after, fitted c = 13.7 | after, tied c = 938.9 |
|---|---|---|---|---|
| all: mean / rms | 2540 | 1.687 / 2.213 | 1.699 / 2.204 | 11.0 / 14.0 |
| N or Z = 50 | 55 | 2.70, +2.70 | 2.61, +2.61 | 4.95, -2.95 |
| N or Z = 82 | 62 | 2.35, +1.92 | 2.32, +1.84 | 5.61, -3.66 |
| A > 208 | 376 | 2.23, -1.90 | 2.20, -1.74 | 13.4, +9.16 |
| 150 <= A <= 208 | 704 | 0.94, +0.70 | 1.04, +0.89 | 15.3, +13.8 |
| 100 <= A < 150 | 628 | 1.82, +1.30 | 1.83, +1.41 | |
| N = 126 | 14 | 1.13, -1.07 | 1.28, -1.26 | |

- Sn-100 is +6.78 before and +6.41 after; Sn-132 +6.38 and +6.12; Pb-208 -0.25 and -0.52.
- With the tie, the doubly magic nuclei swing to large over-binding (Sn-100 -18.6, Pb-208 -19.1) and the open-shell
  nuclei to large under-binding (spherical dE up to +0.040 walk units, about +37 MeV tied).

**Half-lives (all 2282 unstable; beta direction of 1863; measured-stable called stable of 241)**

| | before | after, fitted c | after, tied c |
|---|---|---|---|
| rank correlation, all | 0.859 | 0.863 | 0.499 |
| rank correlation, beta decayers | 0.830 | 0.831 | 0.515 |
| beta direction | 1838 | 1842 | 1684 |
| stable called stable | 158 | 160 | 112 |
| unstable called stable | 49 | 47 | 124 |
| clock a; b, c | 5.41; 0.96, -31.4 | 5.41; 0.99, -32.6 | 5.70; 0.01, 0.6 |

**Control: the textbook five terms.** 2.506 / 3.537 alone; with c dE, 2.148 / 3.049 (c = 167 MeV per walk unit). The
term moves its 100 to 149 region from about 1.8 to 1.38, its 50s to +1.43 and its 82s to +1.68. Light nuclei get worse
(A < 16: 5.74).

**Diagnostics, added after the fit was seen (post hoc).**
- The correlation of the formula's residual with -dE is +0.16 overall, +0.45 in the rare earths (150 to 190) and -0.29
  above 208. At N or Z = 50, 82, 126 it is only +0.16.
- dE is negative (closed-like) on 460 of 2540 nuclei and above +0.01 on 1184. The spherical term is mostly positive; it
  is large mid-shell, where real nuclei deform.
- Linear least squares outside the rule: c alone gives 1.700 / 2.202; c plus a constant (two fitted numbers) gives
  1.682 / 2.184; a constant plus A without shells gives 1.691 / 2.210. Even with an offset the shell term is worth less
  than 0.01 MeV of mean miss.

## Reading

- The formula's +2.7 MeV at 50 and +1.9 at 82 are not the shape of a spherical Strutinsky correction from this well. The
  formula's own closure terms already carry the closures, and the remainder at 50 and 82 hardly correlates with dE
  (r = 0.16).
- The walk's shells are real. They help a formula that has no closures (the textbook's, by 0.36 MeV mean).
- Not chased (one round): with deformation missing, the spherical term is too positive mid-shell, which is the standard
  reason a spherical Strutinsky term is never used alone. The large-gap closed shells (Sn-100 dE = -25 MeV tied, where
  FRDM-like values are about -10 to -13, from memory) say the well's gaps are about twice too strong at the tie.
- **Answer to us:** the chart should not be updated with this term; the candidate svg is drawn so it can be seen, and it
  looks like the present chart.

## Slips

- The first Fermi-level root bracket failed, because the subtracted count is not monotonic far into the continuum. Fixed
  by taking the first upward crossing.
- The first version subtracted the free spectrum for protons too, and failed near the proton drip line. Fixed by using the
  Coulomb-only reference.
- A label string was too short for l = 15. All three slips were fixed before any binding was computed.

## Limits

- Spherical only: no deformation energy, no pairing in the shell sum (the formula's own pairing kept). The second is the
  main limit for the rare earths and actinides.
- 251 of the 2540 measured nuclei have the sharp filling above 0 (in the pseudo-continuum, mostly proton-rich and heavy,
  where Coulomb and the isospin term lift the levels). For them dE is less meaningful.
- 9128 of the 21,659 grid cells (|I| > 0.64, far from any measured nucleus) found no Fermi crossing and were given dE = 0.
  No measured nucleus is among them.
- The plateau is poor (P5). gamma = 1.1 hw is a convention and hw(A) is scaled from one well. The well (r0, a, D, r_v) is
  run 2200's, not refitted. The isospin term and the Coulomb radius are textbook put-ins.
- The no-pair projection is on the step's free spinors, as control B; the walk A4 was not run here. CRY-1993 and
  CRY-2014 have A4 within 3e-4 of B where checked.

## Fitted numbers and put-ins (this run's own)

- **Fitted:** c (one number).
- **Put in:** r0 and a (run 2200); D = 0.10; r_v = 0.8; the isospin term 33/51; Coulomb as a uniform sphere of radius R;
  gamma = 1.1 hw; hw_100 = 0.018; order 6; the continuum subtraction; the cut q < 0.8 and lmax = 15.
- **Tie (alternative, no fit):** 938.92 MeV per walk unit.
- **Inherited:** CRY-1869's PAIR and UNIT and its ~15 adjusted things, and CRY-1912's three clock numbers, refitted as
  there.

## NEW relative to earlier records

- Relative to **CRY-1869 and CRY-1912**: the first shell correction from a computed single-particle spectrum, added to the
  chart's formula. It does not improve the binding or the half-lives. Their 1.687 MeV and rho 0.859 stand as the chart's
  numbers.
- Relative to **CRY-1993 and CRY-2012 to CRY-2014** (closures as level gaps in one well or in each closure's own well):
  this run gives the level sums of every nucleus. It also finds two new properties: the step's lower component is sqrt2
  times Dirac's (<X> = 1 - k^2), and a radial no-pair solver reproduces the 3D control B to about 1e-5.
- Relative to **CRY-1869's yardstick** (five terms 2.506; with a seven-number closure term 2.011): the walk's shell
  correction with one number gives 2.148, between the two.
