# run2363: what pair force do the four lightest need? (the table turned into a target for the force)

## Searched first
registry: 'Wigner SU(4)', 'Tjon', 'threshold deuteron', 'inverse force nuclei': nothing. Builds on CRY-NEW-146 (run
2362: spins right, sizes short), CRY-NEW-145 (V.V' = 6 a.b - 3/2 + 18 t3 t3').

## Built
Nucleons on the raster with no region squeezing the whole: positions relative to nucleon 0 (the total momentum zero
sector, exact on the raster), relatives within a ball; one nucleon a holon; the walk's hop kappa (1 - Hop/12) for every
nucleon (nucleon 0's hop shifts all relatives); a pull g between two nucleons on neighbouring holons, nothing else.
Spin and isospin in Wigner's limit: in a spatially symmetric ground state each pair's spin-isospin is antisymmetric,
half triplet-even (S = 1, T = 0) and half singlet-even (S = 0, T = 1); so the deuteron feels g_t and every pair of
t, He-3, He-4 feels g_e = (g_t + g_s)/2. Universal curves f_A(x) = B_A / kappa against x = g/kappa.
Then the measured t/d = 3.81 and He-4/d = 12.72 (no charge; helium-3 left for the charge term) fix x_t and x_e, so
    g_s / g_t = 2 x_e / x_t - 1   (what the table needs),
to set against the day through the event of two: p-n linked in the triplet 24 w, a like pair sharing a place in the
singlet 18 w, so g_s/g_t = 0.75 at best (and lower where the five places frustrate).
A guide, not a result: a fit of two numbers to two measured ratios, to learn what the force must be.
Cost: d and t seconds; He-4 on 43 and 55 relative sites (79,507 and 166,375 states), about 15 pulls each, 2 to 5 min.

## Predictions
T1. The deuteron must sit just above its threshold: x_t within 10 per cent of the critical pull x_c.
T2. The table needs g_s/g_t near 0.8 to 1 (nearly SU(4)), above the day's 0.75.
T3. He-4/d = 12.72 is reachable with one pull for all pairs (g_s = g_t) near the deuteron's threshold.

## Results (out.txt, out_low.txt, out_solve.txt; 53 s in all)
Universal curves converge with the region (deuteron to 4 decimals from |r|^2 <= 50 to 162 above x = 0.8). Deuteron
threshold x_c = 0.706. The measured t/d = 3.81 and He-4/d = 12.72 need:
    x_t = 0.879 = 1.245 x_c (the triplet just above its threshold; B_d = 0.058 kappa),
    x_s = 2 x_e - x_t = 0.600 = 0.849 x_c (the singlet just BELOW its threshold: a pair that does not bind),
    g_s / g_t = 0.68.
T1 FAILED as worded (x_t is 25 per cent above threshold, not 10) but the shape holds: the deuteron is weak, B_d/kappa
0.058 against a pull of 0.879. T2 FAILED: the table needs g_s/g_t = 0.68, below the day's best 0.75, not above.
T3 not needed in that form: one pull for all pairs cannot give both ratios; two channels do, exactly as in nature
(a bound triplet deuteron, an unbound singlet pair).
The day through the event of two, by channel (units of the neighbour weight w):
    like pairs: singlet +6 w (disjoint) or +18 w (sharing a place); triplet the negative.
    p-n pairs:  triplet +24 w (linked), +12 w (a.b = 0), 0 (same slot); singlet the NEGATIVE: -24 w, -12 w.
## Reading
- What the table needs is nature's own pattern: triplet above threshold, singlet just below, g_s/g_t about 0.7.
  The day's like pairs give the singlet +18 w against the p-n triplet's +24 w: 0.75, close to 0.68.
- The break is in the p-n singlet: the day pushes there (-24 w) while it pulls for the like singlet (+18 w). In nature
  p-n in the singlet is the same state of isospin one as n-n and p-p, and pulls the same. The day has the isospin
  term only as 18 t3 t3' (its third component); it has no exchange of a proton for a neutron, the tau+ tau- part,
  which is carried by the W seesaw of run 2361. That exchange is the missing term.

Ported 13 Dec: the walk in relative coordinates lives in physics.matter.few_body (ball, hamiltonian, gain, threshold, light_nuclei; tests in tests/test_few_body.py).
