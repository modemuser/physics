# Run 2712: where the table of nuclei ends, what sticks to the last one, and a ball of them

## Searched first

- registry.py find: drip, heaviest, crust, neutron star, oganesson, superheavy.
- Found: CRY-NEW-382 (run 2567, physics.nuclei.established): the chart's neutron border for He to Mg (4, 6, 8, 10,
  10, 14, 16, 16, 20, 20, 22), exact at O only, and a prediction beyond Al (Ca 42, Fe 52, Sn 112, Pb 184, U 206); the
  chart closes at 184 (the two-neutron gap of the even elements 110 to 124 peaks there). Its drip target
  (tests/nuclei/test_established_nuclei.py::test_target_H110_the_drip_line_is_the_measured_one) reads the drip from
  the masses (S_n, S_2n); it stays as it is.
- CRY-1868 (the closure count on E8, ending 184 = 240 - 56), CRY-1871 (no closure at 184 decided; masses end at 160
  neutrons, alpha energies at 177; with the end of the layer at 184 the chart's Q_alpha for N = 170 to 177 misses by
  +0.02 MeV on average, 0.39 mean miss), CRY-1884, CRY-1897, CRY-1869, CRY-1870, CRY-NEW-442 (the chart: two fitted
  numbers, median 0.13 per cent on 2539 IAEA nuclides).
- slots.carrier_closures on the first eight places: 2, 6, 8, 14, 20, 28, 40, 50, 70, 82, 112, 126, 168, 184, 240:
  the layers by the count end at 184, and the 56 movers (the centre, named by no place) close the root system at 240.
- No record on: the end of the table, the proton drip, the existence of oganesson-294 as a target, two end nuclei
  fusing or touching, a crystal of nuclei, a ball of it.

New relative to CRY-NEW-382: the proton side, the drip read from what was observed (the decay modes in the IAEA file),
the end of the whole table (Z, N, A), the separations at the end, fusing and touching, the ball.

## What is tested, and why

1. The end of the table. By the count each kind fills one E8: layers to 184, then the 56 central roots to 240; beyond
   240 of a kind no root is left. By the chart a nuclide holds as one when no proton, neutron or deuteron falls off:
   P(Z, N) > B(Z - 1, N), P(Z, N) > B(Z, N - 1), P(Z, N) > B(Z - 1, N - 1) + B(d) (P = payout_less_cost, B = binding).
   Z_max, N_max, A_max = the largest Z, N, A held, with N and Z capped by the count.
2. At the last nucleus: S_p, S_n, S_d, S_alpha; fusing two of them (the count first, then the chart's 2A); two
   touching (the raster's push between two balls of pixels, the chart's PAIR for every touching pair of units).
3. A body-centred lattice of end nuclei at contact, R = sqrt(5/3) r_ch read from the IAEA's measured charge radius:
   density, and the radius of a uniform 1.4 solar-mass ball (Newtonian), against NICER.

Targets (each a test): oganesson-294 exists (IAEA); the last bound isotopes of He to Ne (IAEA decay modes) on both
sides; the measured alpha energies of the heaviest chains to N = 177 (IAEA qa column).

## Predictions (before computing)

- Z_max set by the chart (the push: proton drip meets neutron drip), 150 to 200; N_max set by the count at 240 (the
  chart's neutron border passes 240 before the proton drip closes the table); A_max about 400 to 440.
- Og-294 held by the chart: yes (the chart's border for U is 206 neutrons; 176 is well inside).
- Light drip lines: the neutron border as CRY-NEW-382 (exact at O only); the proton side closer (the push is
  counted), exact for 3 to 5 of He to Ne.
- Q_alpha to N = 177: within 0.5 MeV on average, not within 0.1 MeV each (CRY-1871: mean miss 0.39).
- Q_alpha across N = 184 (a prediction, not a target): a jump of 1.5 to 3 MeV between N = 184 and 186 for Z = 114 to
  120, smaller than polonium's measured jump across 126.
- At the end: S_n or S_p just above zero (by definition), S_d positive, S_alpha negative (Q_alpha > 0, as every
  heavy nucleus): an alpha does not stick, a proton/neutron/deuteron barely.
- Fusing two end nuclei: forbidden by the count (2N > 240); the chart's P(2Z, 2N) below 2B by hundreds of MeV.
- Touching: the push at contact some thousands of MeV, the pull a few PAIR (tens of MeV): they do not stick alone;
  they need the electron sea, a crystal.
- Ball: density about 0.68 times nuclear saturation (BCC packing at contact), about 1.5e17 kg/m^3, independent of A;
  radius of a 1.4 solar-mass ball about 16 km, above NICER's 12 to 13 km.

## Results (physics.nuclei.end_of_table; tests/nuclei/test_end_of_table.py: 7 ok, 5 expected failures)

1. The end. Each kind's roots end at count_capacity() = 240 (layers to 184, then the 56 movers). Held as one nucleus
   (S_p, S_n, S_d > 0 on the chart, every nucleon a root):
       Z_max = 146, N_max = 240, A_max = 386, the last nucleus (Z, N) = (146, 240).
   N_max is set by the count: at Z = 130 the chart's own neutron border is 304, far past 240. Z_max is set by the
   chart's push at the count's last neutron: the proton border rises about 2.4 neutrons a proton (Z = 130: N >= 200;
   140: 221; 146: 238), and at Z = 147 it passes 240. Odd Z drop out first (145 and 147 hold nothing at N <= 240).
   With the count's own end of the last layer (chart_closures ending 184, 240 in place of 184, 258, by
   config.override, not changed in config): the same Z_max, N_max, A_max (146 holds only at N = 240; S_p 0.23 MeV).
   The chart alone, with no count: held to Z = 288, N = 730, A = 1018 (Z = 282, 284, 286, 288 hold; odd Z above 282
   and every Z from 289 on do not); the spread's table reaches A = 1040, so this is inside it.
2. At the last nucleus (146, 240), MeV: S_p = +0.83, S_n = +6.86, S_d = +5.08, S_alpha = -16.16 (Q_alpha = 16.2).
   A proton barely sticks, a neutron and a deuteron stick, an alpha does not (Og-294 on the chart: S_alpha = -11.25,
   measured Q_alpha 11.87 +- 0.03).
   Fusing two: the count forbids it (2N = 480 > 240, 2Z = 292 > 240); the chart, asked anyway, gives
   P(292, 480) - 2 P(146, 240) = -2035 MeV and does not hold (292, 480) at all.
   Touching (no root in common): push UNIT x 2 Z^2 x <g(x - y)/g(0)> between two balls of A/2 = 193 pixels, least over
   all touching placements: 1521 MeV (the textbook's Z^2 e^2 / 2R with R = 8.78 fm gives about 1750); pull PAIR x 24
   touching pairs of helium-4 units (two piles of 96 units, the placement with most contacts): 127 MeV. Net -1395 MeV:
   alone they push apart, by twelve times the pull. They can only sit together held by something else: the electron
   sea and gravity (the crust).
3. The crystal: R = sqrt(5/3) r_ch (A / 248)^(1/3), r_ch of curium-248 (5.869 fm, the heaviest IAEA charge radius):
   r0 = 1.206 fm, R(386) = 8.78 fm. Body-centred at contact: rho = (pi sqrt3 / 8) A m_u / (4 pi R^3 / 3) =
   1.54e17 kg/m^3 for any A (0.68 of the nuclear density 2.26e17). A uniform Newtonian ball of it,
   R_ball = (3 M / 4 pi rho)^(1/3): 16.4 km at 1.44 suns (Miller 2019's mass), 16.1 km at 1.34 (Riley 2019's), against
   NICER's 13.02 +1.24 -1.06 and 12.71 +1.14 -1.19 km: about 3 km (25 per cent) too large.

Targets:
- Og-294 inside the end: REACHED (green; 118 <= 146, 176 <= 240, held with S_p 1.89, S_n 8.64, S_d 8.09 MeV).
- Neutron drip He to Ne (last bound seen, IAEA decay modes and masses), chart/seen: 4/6, 6/8, 8/10, 10/14, 10/16,
  14/16, 16/16, 16/22, 20/24: exact at O only; the chart's border is short by 2 to 6 everywhere else (as CRY-NEW-382).
  Expected failure.
- Proton drip Li to Ne, chart/seen: 3/3, 3/3, 4/3, 4/3, 6/5, 5/5, 7/8, 7/7: exact at Li, Be, O, Ne (4 of 8); one
  neutron off at B, C, N, F. Expected failure.
- Alpha energies (42 IAEA Q_alpha with error < 0.1 MeV, N = 161 to 177): chart less IAEA mean -0.05 MeV, mean miss
  0.37, largest +0.84 (Z = 108, N = 162). Expected failure (target: each within 0.1).
- Polonium across 126: chart 3.17, IAEA 3.55 MeV. Expected failure (0.38 short).
- NICER: expected failure (16.4 and 16.1 km against 13.0 and 12.7).

Prediction (not a target), Q_alpha across N = 184 on the chart: for every even Z from 110 to 122 the step
Q_alpha(186) - Q_alpha(184) is the only clear rise of the two-neutron steps N = 176 to 192, of size 0.42, 0.82, 1.27,
0.79, 1.08, 2.17, 2.66 MeV (Z = 110 ... 122), growing with Z; polonium's (chart) is 3.17.

Against the predictions: Z_max 146 (predicted 150 to 200: FAILED, a little low); N_max = 240 by the count (held);
A_max 386 (predicted 400 to 440: FAILED); Og-294 held (held); proton drip 3 to 5 exact (held, 4); neutron drip as
CRY-NEW-382 (held); alpha mean miss under 0.5 (held, 0.37), not each within 0.1 (held); the 184 jump 1.5 to 3 MeV for
Z = 114 to 120 (FAILED in part: 0.8 to 2.2; at 116 and 118 below 1.5); S_alpha < 0 at the end (held), S_p, S_n, S_d > 0
(held, S_p only 0.83); fusing forbidden by the count and below by hundreds of MeV (held, 2035); touching: pull 'a few
PAIR, tens of MeV' (FAILED: 24 pairs, 127 MeV) but the push wins by twelve times (held); density 1.5e17 (held), ball
about 16 km (held).

## Slips

- labels.nucleus has elements only to oxygen: polonium is found by its symbol in the IAEA file (data.iaea.element_z).
- Beryllium-6 is written in the IAEA file as an alpha emitter; its two protons are unbound by the masses. The bound
  isotopes are read by the decay mode AND, where the masses give them, S_p, S_n, S_2p, S_2n > 0.
- The first search for touching placements looped over 15 000 shifts with a full distance matrix each: replaced by an
  occupancy grid over the shell of shifts that can touch.
- A first draft of the 184 prediction test asked the jump to exceed 1 MeV for Z = 114 to 120; at 116 it is 0.79. The
  test now states what the chart shows (the step at 184 is the largest of its neighbours) with the band seen.

## Limits

- The count's end (a kind fills one E8's 240 roots) is a reading of CRY-1868's picture, not forced; the deuteron
  as unit gives the same end (one proton root and one neutron root each).
- The chart has no fission and no shell above its closures; the end is where nucleons and deuterons fall off, not
  where a nucleus lives long. Every nucleus near the end goes by alpha (Q_alpha 12 to 16 MeV).
- The chart's two fitted numbers (PAIR, UNIT) and its ratios were set on nuclei up to A of about 270; the end at 386
  is far outside the fitted range.
- Touching: the push is on the pixels' raster, the pull on the units' raster, each at its own best placement for
  sticking (least push, most contacts); no electrons, no deformation, no exchange between the two.
- The ball: Newtonian, uniform, no pressure, no neutron gas between the nuclei, nuclear mass A m_u.

## Next run's targets (the full star; the numbers below from memory, to be read at their sources first)

- NICER J0740+6620 (Miller 2021, ApJL 918, L28; Riley 2021, ApJL 918, L27): radius at 2.07 to 2.08 suns.
- The mass-radius line with pressure and gravity (Tolman-Oppenheimer-Volkoff), the largest mass (J0740's 2.08 suns,
  J0348+0432's 2.01).
- The crust: the sequence of nuclei with depth (iron-56, nickel-62, ... to the neutron drip, as Baym, Pethick and
  Sutherland 1971), the density of neutron drip (about 4e14 g/cm^3), the crust's thickness (about 1 km).
- The crust's shear modulus against the magnetar giant-flare oscillations (SGR 1806-20: 18, 26, 30, 92.5 Hz, ...;
  Israel 2005, Strohmayer and Watts 2006).
- The touching push in the electron sea (the lattice's Madelung energy) against the crust's binding.
