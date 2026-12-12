# Run 2297: the screen's three sub-screens: the carriers 2, 3, 5 as membranes (module physics.membrane)
Tom (12 Dec): "the screen has three layers, three focusing layers, to 2, 3 and 5 ... like an LCD screen with three
colours to each pixel" (not colour in the quark sense); the lens array looks at the three staggered screens. And:
"you could draw the membrane around anything and it would miraculously work" (WAL-021).
Searched: WAL-021 (a region at rest is one meeting place, V = (2/Q) sum in, any region, any net); run 2163 / CRY-1893
(the tick W splits R^8 into Z b + A1 + A2 + A4, Gram determinants 30, 2, 3, 5, E8 over their sum cyclic of order 30,
a root's class its day sum mod 30; the three clocks give the tick three LABELS f mod 2, 3, 5; E8's own Coxeter element
c, not the tick, keeps nested rasters sqrt2, sqrt3, sqrt5); run 2295 (the electron's copies on tick rings of lengths
5, 6, 10, 15); run 2293 (the day's matrix at a frequency).
Put in: nothing new; the tick (standard order) as in physics.tick. The reading of the four parts as an LCD's steady
backlight and three sub-screens is Tom's picture.
## What the module states (exact)
The tick's projectors are the day averaged with Ramanujan's sums: P_d = (1/30) sum_t c_d(t) W^t, d = 1, 2, 3, 5,
c_1 = 1, c_2(t) = (-1)^t, c_3(t) = 2 if 3 | t else -1, c_5(t) = 4 if 5 | t else -1. A root's brightness on sub-screen
d is |P_d a|^2; they add to 2; the steady one is f^2/30. A root's tick period is the lcm of the d it lights.
The day's mass matrix seen by carrier d: D_d = sum_t c_d(t) W^-t M W^t (integers); D_1 is run 2282's day.
## Predictions
1. Brightness of the copies: e_1 (period 5): steady + five only; e_2 (6): steady + two + three; e_4 (10): two + five;
   e_3 (15): three + five.
2. The five-sub-screen is the screen we modelled (physics.holonnet's screen and hidden planes): its dark roots are the
   holonnet's 20 roots at hidden length 0, if the planes agree.
3. Seen by each carrier, the mass matrix has different copies heavy; summed as intensities (K = sum_d D_d^T D_d) the
   spread grows over run 2282's 1 : 1.3 : 3.3 but stays below ten; no lepton pattern.

## Results (`out.txt`, `out_b.txt`, `out_c.txt`; module tests all pass, CORE_SLOW included)
- Exact (tests): the projectors are the day weighted by Ramanujan's sums, ranks 1, 1, 2, 4; brightnesses add to 2; the
  steady one is f^2/30; a root's tick period is the lcm of the carriers it lights, for all 240 (periods 2: 2, 3: 6,
  5: 30, 6: 12, 10: 40, 15: 90, 30: 60 roots); the carrier days add to 30 M.
- (1) HELD: e_1 lights steady + five (period 5); e_2 steady + two + three (6); e_4 steady + two + five (10); e_3
  steady + three + five (15). Partners: -e^c_4 period 6, -e^c_2 10, -e^c_1 and -e^c_3 15: copies 2 and 4 are matched
  crosswise (e_2 with -e^c_4, e_4 with -e^c_2), which is why the 2-4 link stood out in runs 2288-2291.
- (2) HELD: the five-dark roots are exactly holonnet's 20 roots at hidden length 0. The screen we modelled until now
  (screen plane + hidden plane) is the five-sub-screen; the two- and three-sub-screens were never modelled.
- (3) Per carrier, old labels (heaviest/each): 2: 1 : 1.47 : 13 : 15; 3: 1 : 1.27 : 4.7 : 0; 5: 1 : 1.09 : 3.5 : 4.8;
  mixed 6: 20.20, 2.82, 0.140, 0 = 1 : 7.15 : 144 : massless; 10: 1 : 2.2 : 6.1 : 13; 15: 1 : 1.07 : 5.9 : 9.2;
  30: 1 : 1.14 : 2.2 : 3.0. At carrier 6 ONE heavy state stands alone for the first time in this series: e_2 with
  -e^c_4, the two copies whose period is 6 (entry 20); middle e_4, light e_3, e_1 massless. In general a pair of copies
  is heaviest at the carrier equal to its shared period (6: 20, 10: 24, 15: 16).
  Tick frame: only carriers 1, 2, 5, 10 see the electron at all (3, 6, 15, 30 give exactly zero); carrier 2 = the
  steady day, carrier 10 = carrier 5: 1 : 1.22 : 1.30 : 2.5 : 4.0.
  Summed as intensities (on the right-handed side): old 1 : 1.07 : 1.49 : 2.24, tick 1 : 1.23 : 1.27 : 2.3 : 3.7.
  Prediction 3 HELD for the sums (no hierarchy); not predicted: the single heavy state at carrier 6.
- A family read from its period is NOT consistent across kinds (`out_c.txt`): the leptons' four copies have one period
  each (e: 5, 6, 15, 10; e^c: 15, 10, 15, 6; nu: 10, 15, 30, 5), the quarks' copies mix periods by colour. The old
  labels are not adapted to the tick.
## Verdict
The membrane picture is now a module: the tick's steady part and three sub-screens, exact. It shows that only one of
the three sub-screens was ever modelled. Seen by one carrier, the mass matrix can have one heavy state alone (carrier
6: 1 : 7.15 : 144), resonant with the copies whose ring has that period; the hierarchy is not reached (leptons
1 : 16.8 : 3477), and adding the sub-screens as intensities washes it out.
