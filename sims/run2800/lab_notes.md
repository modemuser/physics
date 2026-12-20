# Run 2800: does antimatter fall? (20 Dec 2026)

## Searched first

`registry.py find` on antimatter, antihydrogen, antiparticle, equivalence principle, opposite root.
Found: ONE-204 (run backward, a chronon is its antiparticle run forward in the mirror hand), ONE-446 (C times P
commutes with the tick on the screen), CRY-769 (the equivalence principle for every mass, in Lean). No record sets an
antiparticle's fall against a measurement. New here: the two branches of the massive walk dropped in the package's
clock, against ALPHA-g.

**Tested, and why.** The owner asked whether antimatter falls in the framework. Answered first by reasoning (the fall reads
the clock at a place, not a charge; counts are never negative); this run does it properly.

**Targets (written first, tests/observer/spacetime/test_antimatter.py).**
- ALPHA-g: antihydrogen falls towards the Earth with (0.75 +- 0.13 (statistical + systematic) +- 0.16 (simulation)) g;
  no gravity has probability 2.9e-4; repulsive gravity of 1 g is ruled out (less than 1e-15). Anderson et al., Nature
  621, 716-722 (2023), doi:10.1038/s41586-023-06527-1. Read 20 Dec 2026 in the open-access full text (PMC10533407);
  the abstract gives no number, the main text does. Rows in registry/data/published.csv.
- The weak equivalence principle: the acceleration does not depend on what falls.
- CPT: equal masses, so the walk's phases come in pairs +-omega.

## Predictions

Before running.
1. Every phase of the massive walk has its opposite at every momentum. HELD.
2. Both branches fall towards the lower clock, with a ratio of 1 within 1e-3. HELD in sign; the ratio FAILED at
   first (0.960 at m = 0.2), see slips; after the slip was mended it holds to 1e-12.
3. The acceleration is g N m/tan m. HELD within one per cent for a packet 48 places wide (0.9936, 0.9981, 0.9989 of
   it at m = 0.2, 0.5, 0.9); a packet 24 places wide falls 2.2 per cent slower at m = 0.2, and at m = 0.05 a packet 48
   wide falls 6.4 per cent slower. The shortfall is the packet's spread of momenta.
4. The ratio 1 lies within ALPHA-g's error. HELD: 1 against 0.75 +- 0.21 (errors in quadrature), 1.2 sigma.

**Seen red.** The test module failed on import (no module physics.observer.spacetime.antimatter). Then two of six
tests failed (the ratio and the walk's weight) until the slip below was mended. Now 6 ok.

**What was done.** One line of the net, the walk's step U(k) = [[cos m e^(-ik), -i sin m], [-i sin m, cos m e^(ik)]]
(cos omega = cos m cos k), its generator H0 = i log U, and the clock as the share of ticks a place gets:
H = sqrt(N) H0 sqrt(N) with N = 1 + g (x - x0), g = 2e-4 a place, 512 places, 200 ticks. A packet at rest on the
positive part of H's spectrum (the particle) or the negative part (the antiparticle), mean place fitted by a parabola.

## Results


| m | particle x'' | antiparticle x'' | ratio - 1 | x''/(g m/tan m) |
|---|---|---|---|---|
| 0.05 | -1.870295e-4 | -1.870295e-4 | 9.5e-13 | 0.93593 |
| 0.2 | -1.960667e-4 | -1.960667e-4 | -8.0e-14 | 0.99362 |
| 0.5 | -1.827077e-4 | -1.827077e-4 | -6.1e-15 | 0.99814 |
| 0.9 | -1.426854e-4 | -1.426854e-4 | 1.9e-13 | 0.99892 |

Both fall towards the lower clock, alike to every digit computed.

## Slips

- The first antiparticle packet was not at rest. I started both branches from the spinor (1, 1), which is the
  particle's rest state; projected on the negative branch it leaves only its parts at non-zero momentum. The two
  falls then differed by 4 per cent at m = 0.2, independent of the slope and the duration and shrinking with the
  packet's width, which is how the slip was found. Each branch now starts from its own rest state, (1, 1) or (1, -1).
- A test line compared a published number with a literal and tested nothing of the package; removed.

**Limits.**
- One line of the net and one body: antihydrogen is an antiproton and a positron bound, and the bound state was not
  built. The claim for the atom rests on the fall not reading what falls (CRY-769 for the mass).
- The clock entering as H = sqrt(N) H0 sqrt(N) is the rule already used in gravity.walk_fall_speed_sq (a local phase
  of m N0/N a tick), written for a wave on places; it is the borrowed geodesic rule, not derived here.
- The walk's weight m/tan m differs from 1 by m^2/3, the same for both branches: a departure from the equivalence
  principle between bodies of different mass angle at the Planck scale, not between matter and antimatter.
- That the source's field is a count and so never negative (antimatter attracts as matter does) is argued, not run:
  the source side was not tested.
